module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

variable {𝕜 : Type*} [RCLike 𝕜]
  {X} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {Z} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

variable (𝕜) in
@[fun_prop out ydy]
structure HasFwdFDerivAt (f : X → Y) (xdx : X × X) (ydy : Y × Y) where
  deriv : ∃ f',
    HasFDerivAt (𝕜:=𝕜) f f' xdx.1
    ∧
    ydy = (f xdx.1, f' xdx.2)


@[fun_prop]
theorem hasFwdFDerivAt_id (xdx) :
    HasFwdFDerivAt 𝕜 (fun x : X => x) xdx xdx where
  deriv := by
    use (ContinuousLinearMap.id 𝕜 X)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp


@[fun_prop]
theorem hasFwdFDerivAt_const (xdx : X × X) (y : Y) :
    HasFwdFDerivAt 𝕜 (fun _ : X => y) xdx (y, 0) where
  deriv := by
    use 0
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp


@[fun_prop]
theorem hasFwdFDerivAt_comp {xdx ydy zdz}
    {g : X → Y} (hg : HasFwdFDerivAt 𝕜 g xdx ydy)
    {f : Y → Z} (hf : HasFwdFDerivAt 𝕜 f ydy zdz) :
    HasFwdFDerivAt 𝕜 (fun x : X => f (g x)) xdx zdz where
  deriv := by
    have ⟨df, hf', hf''⟩ := hf
    have ⟨dg, hg', hg''⟩ := hg
    have hx : ydy.1 = g xdx.1 := by simp_all
    rw[hx] at hf'
    use (df.comp dg)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp_all


@[fun_prop]
theorem hasFwdFDerivAt_prod (xdx ydy zdz)
    (g : X → Y) (hg : HasFwdFDerivAt 𝕜 g xdx ydy)
    (f : X → Z) (hf : HasFwdFDerivAt 𝕜 f xdx zdz) :
    HasFwdFDerivAt 𝕜 (fun x : X => (g x, f x)) xdx
      (let (y,dy) := ydy
       let (z,dz) := zdz
       ((y,z), (dy,dz))) where
  deriv := by
    have ⟨df, hf', hf''⟩ := hf
    have ⟨dg, hg', hg''⟩ := hg
    have hx : ydy.1 = g xdx.1 := by simp_all
    use (dg.prod df)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp_all

@[fun_prop]
theorem hasFwdFDerivAt_fst (xydxy) :
    HasFwdFDerivAt 𝕜 (fun xy : X×Y => xy.1) xydxy
      (let ((x,_),(dx,_)) := xydxy
       (x, dx)) where
  deriv := by
    use (ContinuousLinearMap.fst 𝕜 X Y)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp_all

@[fun_prop]
theorem hasFwdFDerivAt_snd (xydxy) :
    HasFwdFDerivAt 𝕜 (fun xy : X×Y => xy.2) xydxy
      (let ((_,y),(_,dy)) := xydxy
       (y, dy)) where
  deriv := by
    use (ContinuousLinearMap.snd 𝕜 X Y)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp_all

@[fun_prop]
theorem hasFwdFDerivAt_mul (xydxy) :
    HasFwdFDerivAt 𝕜 (fun xy : 𝕜×𝕜 => xy.1 * xy.2) xydxy
      (let ((x,y),(dx,dy)) := xydxy
       let x := x; let y := y
       (x*y, x * dy + y * dx)) where
  deriv := by
    use xydxy.1.1 • (ContinuousLinearMap.snd 𝕜 𝕜 𝕜) +
        xydxy.1.2 • (ContinuousLinearMap.fst 𝕜 𝕜 𝕜)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp

@[fun_prop]
theorem hasFwdFDerivAt_add (xydxy) :
    HasFwdFDerivAt 𝕜 (fun xy : X×X => xy.1 + xy.2) xydxy
      (let ((x,y),(dx,dy)) := xydxy
       let x := x; let y := y
       (x+y, dx+dy)) where
  deriv := by
    use (ContinuousLinearMap.fst 𝕜 X X + ContinuousLinearMap.snd 𝕜 X X)
    constructor
    · apply HasFDerivAt.congr_fderiv
      · fun_prop
      · rfl
    · simp

variable (xdx : ℝ×ℝ) (x : ℝ)

set_option pp.proofs false

#check (by fun_prop : HasFwdFDerivAt ℝ (fun x : ℝ => x * x * x) xdx _)

#check (by fun_prop : HasFDerivAt (𝕜:=ℝ) (fun x : ℝ => x * x * x) ?f x)

def HasFwdFDerivAt.eq_fderiv {f : X → Y} {xdx ydy}
    (hf : HasFwdFDerivAt 𝕜 f xdx ydy) :
    fderiv 𝕜 f xdx.1 xdx.2 = ydy.2 := by
  have ⟨f'', hf', hf''⟩ := hf
  simp_all [hf'.fderiv]


noncomputable
abbrev HasFwdFDerivAt.mkFDeriv {f : X → Y} (f' : X → _) {x : X}
    (hf : ∀ dx, HasFwdFDerivAt 𝕜 f (x, dx) (f' dx)) : X →L[𝕜] Y :=
  ContinuousLinearMap.copy (fderiv 𝕜 f x) (fun x => (f' x).2) (by funext dx; rw[(hf dx).eq_fderiv])

theorem HasFwdFDerivAt.deriv_at {f : ℝ → ℝ} {f' : ℝ → _} {x : ℝ}
    (hf : ∀ dx, HasFwdFDerivAt ℝ f (x, dx) (f' dx)) :
  _root_.deriv f x = (f' 1).2 := sorry

theorem HasFwdFDerivAt.fderiv_at {f : X → Y} {f' : X → _} {x : X}
    (hf : ∀ dx, HasFwdFDerivAt 𝕜 f (x, dx) (f' dx)) :
  fderiv 𝕜 f x = mkFDeriv f' hf := by simp [ContinuousLinearMap.copy_eq]

simproc_decl fwdderiv_simproc (deriv _ _) :=
  Mathlib.Meta.FunProp.mkFunPropSimproc decl_name% ``HasFwdFDerivAt.deriv_at

simproc_decl fwdderiv_simproc' (fderiv _ _ _) :=
  Mathlib.Meta.FunProp.mkFunPropSimproc decl_name% ``HasFwdFDerivAt.fderiv_at

simproc_decl lift_lets_simproc (_) := fun e => do
  let e' ← Lean.Meta.liftLets e
  if e' != e then return .visit { expr := e' } else return .continue

attribute [-simp] deriv_mul deriv_fun_mul deriv_div_const deriv_neg' deriv_add deriv_fun_add
  deriv_id' deriv_id'' deriv_const'

#conv simp -zeta [deriv_simproc] =>
  deriv (fun x : ℝ => x * x * x * x * x * x * x * x * x) x

#conv simp -zeta [deriv_simproc] =>
  fderiv ℝ (fun x : ℝ => x * x * x * x * x * x * x * x * x) x

#conv simp -zeta [fwdderiv_simproc, lift_lets_simproc] =>
  deriv (fun x : ℝ => x * x * x * x * x * x * x * x * x) x

#conv simp -zeta [fwdderiv_simproc', lift_lets_simproc] =>
  fderiv ℝ (fun x : ℝ => x * x * x * x * x * x * x * x * x) x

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
  conv_lhs => simp [deriv_simproc]


example : deriv (fun x : ℝ =>
    x * x * x * x * x * x * x * x * x * x * x *
    x * x * x * x * x * x * x * x * x * x * x *
    x * x * x * x * x * x * x * x * x * x * x) x
    =
    have x_1 := x * x;
    have x_2 := x_1 * x;
    have x_3 := x_2 * x;
    have x_4 := x_3 * x;
    have x_5 := x_4 * x;
    have x_6 := x_5 * x;
    have x_7 := x_6 * x;
    have x_8 := x_7 * x;
    have x_9 := x_8 * x;
    have x_10 := x_9 * x;
    have x_11 := x_10 * x;
    have x_12 := x_11 * x;
    have x_13 := x_12 * x;
    have x_14 := x_13 * x;
    have x_15 := x_14 * x;
    have x_16 := x_15 * x;
    have x_17 := x_16 * x;
    have x_18 := x_17 * x;
    have x_19 := x_18 * x;
    have x_20 := x_19 * x;
    have x_21 := x_20 * x;
    have x_22 := x_21 * x;
    have x_23 := x_22 * x;
    have x_24 := x_23 * x;
    have x_25 := x_24 * x;
    have x_26 := x_25 * x;
    have x_27 := x_26 * x;
    have x_28 := x_27 * x;
    have x_29 := x_28 * x;
    have x_30 := x_29 * x;
    have x_31 := x_30 * x;
    x_31+x*(x_30+x*(x_29+x*(x_28+x*(x_27+x*(x_26+x*(x_25+x*(x_24+x*(x_23+x*(x_22+x*(x_21+x*(x_20+x*
    (x_19+x*(x_18+x*(x_17+x*(x_16+x*(x_15+x*(x_14+x*(x_13+x*(x_12+x*(x_11+x*(x_10+x*(x_9+x*(x_8+x*
    (x_7+x*(x_6+x*(x_5+x*(x_4+x*(x_3+x*(x_2+x*(x_1+x*(x+x))))))))))))))))))))))))))))))) := by
  conv_lhs => simp -zeta [fwdderiv_simproc, lift_lets_simproc]



#conv simp -zeta [fwdderiv_simproc, lift_lets_simproc] =>
  deriv (fun x : ℝ => x * x * x * x) x
