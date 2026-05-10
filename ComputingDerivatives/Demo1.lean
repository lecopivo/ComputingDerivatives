import Mathlib

variable (x₀ : ℝ)


example : HasDerivAt (fun x : ℝ => x*x + 3*x + 5) (2 * x₀ + 3) x₀ := by
  apply HasDerivAt.congr_deriv
  · fun_prop
  · simp; ring


set_option pp.proofs false in
#check (by fun_prop : HasFDerivAt (𝕜:=ℝ) (fun x : ℝ => x^2 + 3*x + 5) _ x₀)

example {t x : ℝ} (n : ℕ) :
    HasDerivAt (fun t ↦ x ^ n * Real.exp (t * x))
      ((x ^ n • ContinuousLinearMap.id ℝ ℝ) (Real.exp (t * x) * x)) t := by
  apply HasDerivAt.congr_deriv
  · fun_prop
  · rfl


example (h : x₀ > 0) : HasDerivAt (fun x : ℝ => Real.sin x / (x + 0.5*x*x))
    ((Real.cos x₀ * 1 * (x₀ + 0.5 * x₀ * x₀) -
      Real.sin x₀ * (1 + (0.5 * x₀ + 0.5 * x₀ * 1))) /
     (x₀ + 0.5 * x₀ * x₀) ^ 2) x₀ := by
  apply HasDerivAt.congr_deriv
  · fun_prop (disch:=positivity)
  · simp


noncomputable def S (a b c d : ℝ) : ℝ :=
    a / (a + b + d) + b / (a + b + c) +
    c / (b + c + d) + d / (a + c + d)

noncomputable def T (t : ℝ) : ℝ := S 1 (1 - t) t (t * (1 - t))

set_option pp.proofs false in
#check (by intros; unfold T S; fun_prop (disch:=nlinarith) :
        x₀ > 0 → x₀ < 1 → HasDerivAt T _ x₀)
