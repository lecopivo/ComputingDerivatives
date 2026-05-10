import Mathlib

import ComputingDerivatives.AdjFDeriv

open Gradient RealInnerProductSpace

-- currently there are some issue with recent transparency changes
set_option backward.isDefEq.respectTransparency false

notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (y x₀ : ℝ³) (hx₀ : x₀ ≠ 0)

#simp [deriv_simproc] ∇ (fun x : ℝ³ => ‖x‖^2)
#simp [deriv_simproc] ∇ (fun x : ℝ³ => ⟪x,y⟫)
#conv simp (disch:=assumption) [deriv_simproc] => ∇ (fun x => ‖x‖) x₀


@[fun_prop]
theorem HasFDerivAt.hasAdjFDerivAt {f : ℝ → ℝ} {f' x} (hf : HasDerivAt f f' x) :
    HasAdjFDerivAt ℝ f (f' • ContinuousLinearMap.id ℝ ℝ) x where
  differentiableAt := hf.differentiableAt
  hasAdjoint_fderiv := by constructor; intros; simp [hf.deriv]; ring


variable (t : ℝ) (ht : t > 0)

#conv simp [deriv_simproc] => ∇ (fun x : ℝ => Real.exp x) t
#conv simp [deriv_simproc] => ∇ (fun x : ℝ => Real.sin x) t
#conv simp (disch:=positivity) [deriv_simproc] => ∇ (fun x : ℝ => Real.log x) t

#conv simp (disch:=sorry) [deriv_simproc] => ∇ (fun x : ℝ³ => ‖x‖⁻¹) x₀
