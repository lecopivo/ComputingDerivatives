import Mathlib

-- disable some simp theorems that compute derivatives
attribute [-simp] deriv_mul deriv_fun_mul deriv_div_const deriv_neg' deriv_add deriv_fun_add
  deriv_id' deriv_id'' deriv_const' deriv_add_const'


variable (n : ℕ) (t x₀ : ℝ)

-- set_option trace.Meta.Tactic.fun_prop true in
#conv simp [] => deriv (fun x : ℝ => x*x + 3*x + 5)
-- #conv simp [deriv_simproc] => deriv (fun x : ℝ => x*x + 3*x + 5)

example : deriv (fun x : ℝ => x*x + 3*x + 5) x₀ = 2 * x₀ + 3 := by
  simp [deriv_simproc]
  ring


#conv simp [] => fderiv ℝ (fun x ↦ x ^ n * Real.exp (t * x))
-- #conv simp [deriv_simproc] => fderiv ℝ (fun x ↦ x ^ n * Real.exp (t * x))


variable (hx₀ : x₀ > 0)

-- #conv simp (disch:=positivity) [deriv_simproc] => deriv (fun x : ℝ => Real.sin x / (x + 0.5*x*x)) x₀
#conv simp [deriv_simproc] => deriv (fun x : ℝ => Real.sin x / (x + 0.5*x*x))































set_option pp.deepTerms true


example : deriv (fun x : ℝ =>
    x * x * x * x * x * x * x * x * x * x * x *
    x * x * x * x * x * x * x * x * x * x * x *
    x * x * x * x * x * x * x * x * x * x * x) x
    =
    (((((((((((((((((((((((((((((((x+x)*x+x*x)*x+x*x*x)*x+x*x*x*x)*x+x*x*x*x*x)*x+x*x*x*x*x*x)*x+
    x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*
    x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*
    x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*
    x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*
    x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x)*x+x*x*x*x*x*x*x*x*x*x*x*x*x*x*
    x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x := by
  conv_lhs => simp only [deriv_simproc]
  simp only [one_mul, mul_one]
