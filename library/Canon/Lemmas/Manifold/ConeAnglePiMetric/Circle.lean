/-
A metric of cone angle π along the unit circle of Euclidean 3-space, and its cylinder.
-/
import Canon.Manifold.ConeAnglePiMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A metric of cone angle `π` along the circle

With `F x = (x₀² + x₁² - 1) + i x₂`, whose zero set is the unit circle of the plane `x₂ = 0`, the
form `⟪·, ·⟫ + |dF|² / (4 |F|)` on `ℝ³` is a metric of cone angle `π` along the circle.  Its sum
with `dt²` is one along the cylinder over the circle.

## Main definitions and results

* `Manifold.circleConeForm`: the form on `ℝ³`.
* `Manifold.isConeAnglePiMetric_circle`: it has cone angle `π` along the circle.
* `Manifold.isConeAnglePiMetric_circleCylinder`: its cylinder has cone angle `π` along the
  cylinder over the circle.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The coordinate space along the circle. -/
abbrev Coord₁ : Type := EuclideanSpace ℝ (Fin 1) × ℂ

/-- The coordinate space along the cylinder over the circle. -/
abbrev Coord₂ : Type := EuclideanSpace ℝ (Fin 2) × ℂ

/-- Euclidean 3-space. -/
abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)


/-- The function `(x₀² + x₁² - 1) + i x₂` on `ℝ³`. -/
def circleEquation (x : Space₃) : ℂ :=
  Complex.equivRealProdCLM.symm (x 0 ^ 2 + x 1 ^ 2 - 1, x 2)

/-- The differential of `Manifold.circleEquation`. -/
def circleEquationDiff (x : Space₃) : Space₃ →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (((2 * x 0) • (EuclideanSpace.proj 0 : Space₃ →L[ℝ] ℝ) +
      (2 * x 1) • (EuclideanSpace.proj 1 : Space₃ →L[ℝ] ℝ)).prod (EuclideanSpace.proj 2))

/-- The inner product as a form. -/
def dotForm (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : F →L[ℝ] F →L[ℝ] ℝ :=
  innerSL ℝ

/-- The value of the form of the inner product. -/
theorem dotForm_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v w : F) :
    dotForm F v w = inner ℝ v w := rfl

/-- The form `⟪·, ·⟫ + |dF|² / (4 |F|)` on `ℝ³`, for the equation `F` of the circle. -/
def circleConeForm (x : Space₃) : Space₃ →L[ℝ] Space₃ →L[ℝ] ℝ :=
  dotForm Space₃ +
    (4 * ‖circleEquation x‖)⁻¹ •
      (dotForm ℂ).bilinearComp (circleEquationDiff x) (circleEquationDiff x)

/-- The unit circle of the plane `x₂ = 0`. -/
def planeCircle : Set Space₃ := {x | circleEquation x = 0}

/-- The differential is the derivative. -/
theorem hasFDerivAt_circleEquation (x : Space₃) :
    HasFDerivAt circleEquation (circleEquationDiff x) x := by
  have h : ∀ k : Fin 3, HasFDerivAt (fun y : Space₃ => y k)
      (EuclideanSpace.proj k : Space₃ →L[ℝ] ℝ) x :=
    fun k => (EuclideanSpace.proj k : Space₃ →L[ℝ] ℝ).hasFDerivAt
  have h1 := ((((h 0).pow 2).add ((h 1).pow 2)).sub_const 1).prodMk (h 2)
  refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp x h1).congr_fderiv ?_
  ext v
  all_goals simp [circleEquationDiff]

/-- The equation is smooth. -/
theorem contDiff_circleEquation : ContDiff ℝ ∞ circleEquation :=
  Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)

/-- The circle is closed. -/
theorem isClosed_planeCircle : IsClosed planeCircle :=
  isClosed_eq contDiff_circleEquation.continuous continuous_const

/-- The pullback of the inner product by a smooth family of linear maps is smooth. -/
theorem contDiffOn_innerPullback {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {A : X → G →L[ℝ] F} {s : Set X} (h : ContDiffOn ℝ ∞ A s) :
    ContDiffOn ℝ ∞ (fun y => (dotForm F).bilinearComp (A y) (A y)) s :=
  contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w =>
    (h.clm_apply (contDiffOn_const (c := v))).inner ℝ (h.clm_apply (contDiffOn_const (c := w)))

/-- The form is symmetric. -/
theorem circleConeForm_symm (x v w : Space₃) : circleConeForm x v w = circleConeForm x w v := by
  simp [circleConeForm, dotForm_apply, real_inner_comm]

/-- The form is positive. -/
theorem circleConeForm_pos (x : Space₃) {v : Space₃} (hv : v ≠ 0) : 0 < circleConeForm x v v := by
  have h : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have h' : 0 ≤ (4 * ‖circleEquation x‖)⁻¹ *
      inner ℝ (circleEquationDiff x v) (circleEquationDiff x v) :=
    mul_nonneg (by positivity) real_inner_self_nonneg
  simp only [circleConeForm, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, dotForm_apply]
  linarith

/-- Off the circle the form is smooth. -/
theorem contDiffOn_circleConeForm : ContDiffOn ℝ ∞ circleConeForm planeCircleᶜ := by
  have hd : ContDiff ℝ ∞ circleEquationDiff := by
    refine contDiff_clm_apply_iff.2 fun v => ?_
    show ContDiff ℝ ∞ fun y : Space₃ =>
      Complex.equivRealProdCLM.symm (2 * y 0 * v 0 + 2 * y 1 * v 1, v 2)
    exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
  have hn : ContDiffOn ℝ ∞ (fun y => (4 * ‖circleEquation y‖)⁻¹) planeCircleᶜ :=
    (contDiffOn_const.mul (contDiff_circleEquation.contDiffOn.norm ℝ fun x hx => hx)).inv
      fun x hx => mul_ne_zero four_ne_zero (norm_ne_zero_iff.2 hx)
  have : IsBoundedSMul ℝ (Space₃ →L[ℝ] Space₃ →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact contDiffOn_const.add (hn.smul (contDiffOn_innerPullback hd.contDiffOn))

/-! ### Charts along the circle -/

/-- Coordinates near the circle: the angle from `θ` and the value of the equation. -/
def circleChart (θ : ℝ) (q : Coord₁) : Space₃ :=
  !₂[√(1 + q.2.re) * Real.cos (θ + q.1 0), √(1 + q.2.re) * Real.sin (θ + q.1 0), q.2.im]

/-- The domain of the coordinates. -/
def circleChartDomain : Set Coord₁ := {q | |q.1 0| < Real.pi ∧ -1 < q.2.re}

/-- The coordinates of the chart: equation and angle. -/
theorem circleEquation_circleChart (θ : ℝ) {q : Coord₁} (hq : q ∈ circleChartDomain) :
    circleEquation (circleChart θ q) = q.2 := by
  have h : 0 ≤ 1 + q.2.re := by linarith [hq.2]
  apply Complex.ext
  · simp [circleEquation, circleChart, mul_pow, Real.sq_sqrt h, ← mul_add]
  · simp [circleEquation, circleChart]

/-- The domain is open. -/
theorem isOpen_circleChartDomain : IsOpen circleChartDomain :=
  (isOpen_lt (f := fun q : Coord₁ => |q.1 0|) (g := fun _ => Real.pi) (by fun_prop)
    continuous_const).inter
    (isOpen_lt (f := fun _ => (-1 : ℝ)) (g := fun q : Coord₁ => q.2.re) continuous_const
      (Complex.continuous_re.comp continuous_snd))

/-- The chart is smooth on its domain. -/
theorem contDiffOn_circleChart (θ : ℝ) : ContDiffOn ℝ ∞ (circleChart θ) circleChartDomain := by
  intro q hq
  have h : (1 + q.2.re) ≠ 0 := by linarith [hq.2]
  have hr : ContDiffAt ℝ ∞ (fun q : Coord₁ => √(1 + q.2.re)) q :=
    (contDiffAt_const.add (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt).sqrt h
  have ha : ContDiff ℝ ∞ (fun q : Coord₁ => θ + q.1 0) :=
    contDiff_const.add
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst)
  refine (contDiffAt_euclidean.2 fun k => ?_).contDiffWithinAt
  fin_cases k
  · simpa [circleChart] using hr.mul (Real.contDiff_cos.comp ha).contDiffAt
  · simpa [circleChart] using hr.mul (Real.contDiff_sin.comp ha).contDiffAt
  · have h2 : ContDiff ℝ ∞ fun q : Coord₁ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    simpa [circleChart] using h2.contDiffAt

/-- The angle and the equation are a left inverse of the differential of the chart. -/
theorem injective_fderiv_circleChart (θ : ℝ) {q : Coord₁} (hq : q ∈ circleChartDomain) :
    Function.Injective (fderiv ℝ (circleChart θ) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd := ((contDiffOn_circleChart θ).contDiffAt
    (isOpen_circleChartDomain.mem_nhds hq)).differentiableAt (by simp)
  have hr : 0 < √(1 + q.2.re) := Real.sqrt_pos.2 (by linarith [hq.2])
  have h2 : v.2 = 0 := by
    have e : (fun p => circleEquation (circleChart θ p)) =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [isOpen_circleChartDomain.mem_nhds hq] with p hp
      exact circleEquation_circleChart θ hp
    have h' := (((hasFDerivAt_circleEquation _).comp q hd.hasFDerivAt).congr_of_eventuallyEq
      e.symm).unique hasFDerivAt_snd
    have := congrArg (fun L : Coord₁ →L[ℝ] ℂ => L v) h'
    simpa [hv] using this.symm
  -- the angular component
  set A : Space₃ → ℝ := fun x => Real.cos (θ + q.1 0) * x 1 - Real.sin (θ + q.1 0) * x 0 with hA
  have hA' : HasFDerivAt A (Real.cos (θ + q.1 0) • (EuclideanSpace.proj 1 : Space₃ →L[ℝ] ℝ) -
      Real.sin (θ + q.1 0) • (EuclideanSpace.proj 0 : Space₃ →L[ℝ] ℝ)) (circleChart θ q) :=
    (Real.cos (θ + q.1 0) • (EuclideanSpace.proj 1 : Space₃ →L[ℝ] ℝ) -
      Real.sin (θ + q.1 0) • (EuclideanSpace.proj 0 : Space₃ →L[ℝ] ℝ)).hasFDerivAt
  have hr' : DifferentiableAt ℝ (fun p : Coord₁ => √(1 + p.2.re)) q :=
    ((Complex.reCLM.differentiableAt.comp q differentiableAt_snd).const_add 1).sqrt
      (by simp; linarith [hq.2])
  have hp : HasFDerivAt (fun p : Coord₁ => p.1 0 - q.1 0)
      ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ ℂ)) q :=
    ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ ℂ)).hasFDerivAt.sub_const _
  have h3 := hr'.hasFDerivAt.mul ((hp.sin))
  have e : (fun p => A (circleChart θ p)) = fun p : Coord₁ =>
      √(1 + p.2.re) * Real.sin (p.1 0 - q.1 0) := by
    funext p
    rw [show p.1 0 - q.1 0 = (θ + p.1 0) - (θ + q.1 0) by ring, Real.sin_sub]
    simp [A, circleChart]
    ring
  have h4 : HasFDerivAt (fun p => A (circleChart θ p)) _ q := hA'.comp q hd.hasFDerivAt
  rw [e] at h4
  have h5 := congrArg (fun L : Coord₁ →L[ℝ] ℝ => L v) (h4.unique h3)
  simp [hv, hr.ne'] at h5
  refine Prod.ext ?_ h2
  ext k
  rw [Subsingleton.elim k 0]
  simpa using h5

/-- The differential of the chart is bijective. -/
theorem bijective_fderiv_circleChart (θ : ℝ) {q : Coord₁} (hq : q ∈ circleChartDomain) :
    Function.Bijective (fderiv ℝ (circleChart θ) q) := by
  have h := injective_fderiv_circleChart θ hq
  exact ⟨h, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (circleChart θ) q).toLinearMap) (by simp [Complex.finrank_real_complex])).1 h)⟩

/-- The chart is injective on its domain. -/
theorem injOn_circleChart (θ : ℝ) : InjOn (circleChart θ) circleChartDomain := by
  intro p hp q hq e
  have h2 : p.2 = q.2 := by
    rw [← circleEquation_circleChart θ hp, e, circleEquation_circleChart θ hq]
  have hr : 0 < √(1 + q.2.re) := Real.sqrt_pos.2 (by linarith [hq.2])
  have e0 := congrArg (fun x : Space₃ => x 0) e
  have e1 := congrArg (fun x : Space₃ => x 1) e
  simp [circleChart, h2, hr.ne'] at e0 e1
  have e0' : Real.cos (p.1 0 - q.1 0) = 1 := by
    rw [show p.1 0 - q.1 0 = (θ + p.1 0) - (θ + q.1 0) by ring, Real.cos_sub, e0, e1, ← pow_two,
      ← pow_two, Real.cos_sq_add_sin_sq]
  have hp' := abs_lt.1 hp.1
  have hq' := abs_lt.1 hq.1
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 e0'
  refine Prod.ext ?_ h2
  ext k
  rw [Subsingleton.elim k 0]
  linarith

/-- The chart takes open subsets of its domain to open sets. -/
theorem isOpen_image_circleChart (θ : ℝ) : IsOpen (circleChart θ '' circleChartDomain) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have hs := ((contDiffOn_circleChart θ).contDiffAt
    (isOpen_circleChartDomain.mem_nhds hq)).hasStrictFDerivAt (by simp)
  rw [← hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (bijective_fderiv_circleChart θ hq).2)]
  exact image_mem_map (isOpen_circleChartDomain.mem_nhds hq)

/-- The branched double covering followed by the chart. -/
def circleBranched (θ : ℝ) (q : Coord₁) : Space₃ := circleChart θ (branchedSquare 1 q)

/-- The squaring map is smooth. -/
theorem contDiff_branchedSquare_one : ContDiff ℝ ∞ (branchedSquare 1) :=
  contDiff_fst.prodMk (contDiff_snd.pow 2)

/-- The pulled back form, continued over the branch locus. -/
def circleLift (θ : ℝ) (q : Coord₁) : Coord₁ →L[ℝ] Coord₁ →L[ℝ] ℝ :=
  (dotForm Space₃).bilinearComp (fderiv ℝ (circleBranched θ) q)
      (fderiv ℝ (circleBranched θ) q) +
    (dotForm ℂ).bilinearComp (ContinuousLinearMap.snd ℝ _ ℂ)
      (ContinuousLinearMap.snd ℝ _ ℂ)

/-- The derivative of the branched chart is that of the chart after the derivative of the square. -/
theorem fderiv_circleBranched (θ : ℝ) {q : Coord₁}
    (hq : q ∈ branchedSquare 1 ⁻¹' circleChartDomain) (v : Coord₁) :
    fderiv ℝ (circleBranched θ) q v =
      fderiv ℝ (circleChart θ) (branchedSquare 1 q) (v.1, 2 * q.2 * v.2) := by
  have hd := (((contDiffOn_circleChart θ).contDiffAt
    (isOpen_circleChartDomain.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (branchedSquare 1)
      ((ContinuousLinearMap.fst ℝ _ ℂ).prod (((2 : ℕ) • q.2 ^ 1) • ContinuousLinearMap.snd ℝ _ ℂ))
      q := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.pow 2)
  rw [show fderiv ℝ (circleBranched θ) q = _ from (hd.comp q hb).fderiv]
  simp

/-- The branched chart is smooth. -/
theorem contDiffOn_circleBranched (θ : ℝ) :
    ContDiffOn ℝ ∞ (circleBranched θ) (branchedSquare 1 ⁻¹' circleChartDomain) :=
  (contDiffOn_circleChart θ).comp contDiff_branchedSquare_one.contDiffOn (mapsTo_preimage _ _)

/-- The preimage of the domain is open. -/
theorem isOpen_preimage_circleChartDomain : IsOpen (branchedSquare 1 ⁻¹' circleChartDomain) :=
  isOpen_circleChartDomain.preimage contDiff_branchedSquare_one.continuous

/-- The lift is smooth. -/
theorem contDiffOn_circleLift (θ : ℝ) :
    ContDiffOn ℝ ∞ (circleLift θ) (branchedSquare 1 ⁻¹' circleChartDomain) :=
  (contDiffOn_innerPullback ((contDiffOn_circleBranched θ).fderiv_of_isOpen
    isOpen_preimage_circleChartDomain (by simp))).add contDiffOn_const

/-- The lift is a positive symmetric form, and it is the pullback of the metric off the branch
locus. -/
theorem circleLift_spec (θ : ℝ) {q : Coord₁} (hq : q ∈ branchedSquare 1 ⁻¹' circleChartDomain)
    (v w : Coord₁) :
    circleLift θ q v w = circleLift θ q w v ∧ (v ≠ 0 → 0 < circleLift θ q v v) ∧
      (q.2 ≠ 0 → circleLift θ q v w = circleConeForm (circleBranched θ q)
        (fderiv ℝ (circleBranched θ) q v) (fderiv ℝ (circleBranched θ) q w)) := by
  refine ⟨by simp [circleLift, dotForm_apply, real_inner_comm], fun hv => ?_, fun hq0 => ?_⟩
  · simp only [circleLift, add_apply, ContinuousLinearMap.bilinearComp_apply, dotForm_apply,
      ContinuousLinearMap.coe_snd']
    by_cases h2 : v.2 = 0
    · refine add_pos_of_pos_of_nonneg ?_ real_inner_self_nonneg
      rw [real_inner_self_eq_norm_sq]
      have h : fderiv ℝ (circleBranched θ) q v ≠ 0 := by
        rw [fderiv_circleBranched θ hq, h2, mul_zero]
        intro h0
        apply hv
        have := (injective_fderiv_circleChart θ hq) (h0.trans (map_zero _).symm)
        exact Prod.ext (congrArg Prod.fst this : v.1 = 0) h2
      positivity
    · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg
        (by rw [real_inner_self_eq_norm_sq]; positivity)
  · have e : ∀ a : Coord₁, circleEquationDiff (circleBranched θ q)
        (fderiv ℝ (circleBranched θ) q a) = 2 * q.2 * a.2 := by
      intro a
      rw [fderiv_circleBranched θ hq]
      have hd := (((contDiffOn_circleChart θ).contDiffAt
        (isOpen_circleChartDomain.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      have he : (fun p => circleEquation (circleChart θ p)) =ᶠ[𝓝 (branchedSquare 1 q)]
          Prod.snd := by
        filter_upwards [isOpen_circleChartDomain.mem_nhds hq] with p hp
        exact circleEquation_circleChart θ hp
      have h' := (((hasFDerivAt_circleEquation _).comp _ hd).congr_of_eventuallyEq
        he.symm).unique hasFDerivAt_snd
      exact congrArg (fun L : Coord₁ →L[ℝ] ℂ => L (a.1, 2 * q.2 * a.2)) h'
    have hn : ‖circleEquation (circleBranched θ q)‖ = ‖q.2‖ ^ 2 := by
      rw [circleBranched, circleEquation_circleChart θ hq]
      simp [branchedSquare]
    have h0 : (‖q.2‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hq0)
    simp only [circleLift, circleConeForm, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.bilinearComp_apply, dotForm_apply, ContinuousLinearMap.coe_snd', e, hn]
    have h1 : inner ℝ (2 * q.2 * v.2) (2 * q.2 * w.2) = 4 * ‖q.2‖ ^ 2 * inner ℝ v.2 w.2 := by
      rw [Complex.inner, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [h1, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero four_ne_zero h0), one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- A family of forms on `ℝ³` that is smooth on an open set is a smooth section there. -/
theorem contMDiffOn_euclideanForm {G : Space₃ → Space₃ →L[ℝ] Space₃ →L[ℝ] ℝ} {U : Set Space₃}
    (h : ContDiffOn ℝ ∞ G U) :
    ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Space₃ →L[ℝ] Space₃ →L[ℝ] ℝ)) ∞
      (fun p : Space₃ => TotalSpace.mk' (Space₃ →L[ℝ] Space₃ →L[ℝ] ℝ)
        (E := fun p : Space₃ => TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ) p (G p))
      U := by
  intro x₀ hx₀
  rw [contMDiffWithinAt_section]
  have : (fun x => (trivializationAt (Space₃ →L[ℝ] Space₃ →L[ℝ] ℝ)
      (fun p : Space₃ => TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ) x₀
        ⟨x, G x⟩).2) = G := by
    funext x
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [this]
  exact (h x₀ hx₀).contMDiffWithinAt

/-- A point of the circle has an angle. -/
theorem exists_circleChart_zero {p : Space₃} (hp : p ∈ planeCircle) : ∃ θ, circleChart θ 0 = p := by
  have h0 : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have := congrArg Complex.re hp
    simp [circleEquation] at this
    linarith
  have h2 : p 2 = 0 := by simpa [circleEquation] using congrArg Complex.im hp
  set z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    linarith
  refine ⟨z.arg, ?_⟩
  ext k
  fin_cases k
  · simp [circleChart, Complex.cos_arg (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)), hz, z]
  · simp [circleChart, Complex.sin_arg, hz, z]
  · simp [circleChart, h2]

/-- **The circle carries a metric of cone angle `π`.** -/
theorem isConeAnglePiMetric_circle :
    IsConeAnglePiMetric 1 (𝓡 3) planeCircle circleConeForm := by
  refine ⟨?_, fun x _ v w => circleConeForm_symm x v w,
    fun x _ v hv => circleConeForm_pos x hv, fun p hp => ?_⟩
  · rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]
    exact contMDiffOn_euclideanForm contDiffOn_circleConeForm
  · obtain ⟨θ, hθ⟩ := exists_circleChart_zero hp.2
    refine ⟨circleChartDomain, circleChart θ, circleLift θ, isOpen_circleChartDomain,
      ⟨by simp [Real.pi_pos], by simp⟩, hθ,
      by rw [ModelWithCorners.interior_eq_univ]; exact mapsTo_univ _ _,
      isOpen_image_circleChart θ, injOn_circleChart θ,
      (contDiffOn_circleChart θ).contMDiffOn, fun q hq => ?_, fun q hq => ?_,
      contDiffOn_circleLift θ,
      fun q hq => ⟨fun v w => (circleLift_spec θ hq v w).1,
        fun v => (circleLift_spec θ hq v v).2.1⟩,
      fun q hq hq0 v w => ?_⟩
    · rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_circleChart θ hq
    · rw [planeCircle, mem_ofPred_eq, circleEquation_circleChart θ hq]
    · rw [mfderiv_eq_fderiv]
      exact (circleLift_spec θ hq v w).2.2 hq0

/-! ### The cylinder -/

/-- The form `dt² + h` on `ℝ × ℝ³` of the form `h` of the circle. -/
def circleCylinderForm (x : ℝ × Space₃) : (ℝ × Space₃) →L[ℝ] (ℝ × Space₃) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ Space₃)
      (ContinuousLinearMap.fst ℝ ℝ Space₃) +
    (circleConeForm x.2).bilinearComp (ContinuousLinearMap.snd ℝ ℝ Space₃)
      (ContinuousLinearMap.snd ℝ ℝ Space₃)

/-- The value of the cylinder form. -/
theorem circleCylinderForm_apply (x v w : ℝ × Space₃) :
    circleCylinderForm x v w = v.1 * w.1 + circleConeForm x.2 v.2 w.2 := rfl

/-- The time of a point of the coordinate space of the cylinder. -/
def cylinderTime : Coord₂ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ _ ℂ)

/-- The coordinates of a point of the cylinder other than the time. -/
def cylinderSlice : Coord₂ →L[ℝ] Coord₁ :=
  (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ _ ℂ)).prod
    (ContinuousLinearMap.snd ℝ _ ℂ)

/-- The time and the other coordinates determine a point. -/
theorem eq_of_cylinderTime_of_cylinderSlice {p q : Coord₂} (h₀ : cylinderTime p = cylinderTime q)
    (h₁ : cylinderSlice p = cylinderSlice q) : p = q := by
  have h2 := congrArg Prod.snd h₁
  have h3 := congrArg (fun z : Coord₁ => z.1 0) h₁
  simp [cylinderTime, cylinderSlice] at h₀ h2 h3
  refine Prod.ext ?_ h2
  ext k
  fin_cases k <;> simp [h₀, h3]

/-- The slice commutes with the squaring map. -/
theorem cylinderSlice_branchedSquare (q : Coord₂) :
    cylinderSlice (branchedSquare 2 q) = branchedSquare 1 (cylinderSlice q) ∧
      cylinderTime (branchedSquare 2 q) = cylinderTime q := ⟨rfl, rfl⟩

/-- Coordinates near the cylinder over the circle. -/
def cylinderCoordinates (t θ : ℝ) (q : Coord₂) : ℝ × Space₃ :=
  (t + cylinderTime q, circleChart θ (cylinderSlice q))

/-- The domain of these coordinates. -/
def cylinderDomain : Set Coord₂ := cylinderSlice ⁻¹' circleChartDomain

/-- The coordinates are smooth for the product structure of the cylinder. -/
theorem contMDiffOn_cylinderCoordinates (t θ : ℝ) :
    ContMDiffOn 𝓘(ℝ, Coord₂) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderCoordinates t θ) cylinderDomain :=
  (contMDiffOn_iff_contDiffOn.2 (contDiff_const.add cylinderTime.contDiff).contDiffOn).prodMk
    (contMDiffOn_iff_contDiffOn.2 ((contDiffOn_circleChart θ).comp
      cylinderSlice.contDiff.contDiffOn fun _ h => h))

/-- The differential of a map into the cylinder by its two components. -/
theorem mfderiv_cylinder {f : Coord₂ → ℝ} {g : Coord₂ → Space₃} {q : Coord₂}
    (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (v : Coord₂) :
    mfderiv 𝓘(ℝ, Coord₂) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => (f p, g p)) q v =
      (fderiv ℝ f q v, fderiv ℝ g q v) := by
  rw [mfderiv_prodMk hf.mdifferentiableAt hg.mdifferentiableAt, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv]
  rfl

/-- The differential of the coordinates. -/
theorem mfderiv_cylinderCoordinates (t θ : ℝ) {q : Coord₂} (hq : q ∈ cylinderDomain) (v : Coord₂) :
    mfderiv 𝓘(ℝ, Coord₂) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderCoordinates t θ) q v =
      (cylinderTime v, fderiv ℝ (circleChart θ) (cylinderSlice q) (cylinderSlice v)) := by
  have hg := (((contDiffOn_circleChart θ).contDiffAt
    (isOpen_circleChartDomain.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q
    cylinderSlice.hasFDerivAt
  have hf := cylinderTime.hasFDerivAt (x := q).const_add t
  refine (mfderiv_cylinder (f := fun p => t + cylinderTime p)
    (g := circleChart θ ∘ cylinderSlice) hf.differentiableAt hg.differentiableAt v).trans ?_
  rw [hf.fderiv, hg.fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A family of forms on `ℝ × ℝ³` that is smooth on an open set is a smooth section there. -/
theorem contMDiffOn_cylinderSection {G : ℝ × Space₃ → (ℝ × Space₃) →L[ℝ] (ℝ × Space₃) →L[ℝ] ℝ}
    {U : Set (ℝ × Space₃)} (h : ContDiffOn ℝ ∞ G U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, (ℝ × Space₃) →L[ℝ] (ℝ × Space₃) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × Space₃ => TotalSpace.mk' ((ℝ × Space₃) →L[ℝ] (ℝ × Space₃) →L[ℝ] ℝ)
        (E := fun p : ℝ × Space₃ => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ) p (G p))
      U := by
  intro x₀ hx₀
  rw [contMDiffWithinAt_section]
  have : (fun x => (trivializationAt ((ℝ × Space₃) →L[ℝ] (ℝ × Space₃) →L[ℝ] ℝ)
      (fun p : ℝ × Space₃ => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ) x₀ ⟨x, G x⟩).2) = G := by
    funext x
    ext v w
    all_goals simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [this]
  have h' := h x₀ hx₀
  have h'' := h'.contMDiffWithinAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h''
  exact h''

/-- The cylinder form is smooth off the cylinder over the circle. -/
theorem contDiffOn_circleCylinderForm :
    ContDiffOn ℝ ∞ circleCylinderForm (univ ×ˢ planeCircle)ᶜ :=
  contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => by
    simp only [circleCylinderForm_apply]
    exact contDiffOn_const.add (((contDiffOn_circleConeForm.comp contDiff_snd.contDiffOn
      fun x (hx : x ∈ (univ ×ˢ planeCircle)ᶜ) h => hx ⟨mem_univ _, h⟩).clm_apply
        contDiffOn_const).clm_apply
        contDiffOn_const)

/-- **The cylinder over the circle carries a metric of cone angle `π`.** -/
theorem isConeAnglePiMetric_circleCylinder :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (univ ×ˢ planeCircle) circleCylinderForm := by
  refine ⟨?_, fun x _ => ?_, fun x _ => ?_, ?_⟩
  · rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]
    exact contMDiffOn_cylinderSection contDiffOn_circleCylinderForm
  · show ∀ v w : ℝ × Space₃, circleCylinderForm x v w = circleCylinderForm x w v
    intro v w
    rw [circleCylinderForm_apply, circleCylinderForm_apply, circleConeForm_symm, mul_comm]
  · show ∀ v : ℝ × Space₃, v ≠ 0 → 0 < circleCylinderForm x v v
    intro v hv
    rw [circleCylinderForm_apply]
    rcases eq_or_ne v.2 0 with h | h
    · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
      simp only [h, map_zero, add_zero]
      exact mul_self_pos.2 h1
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (circleConeForm_pos _ h)
  rintro ⟨t, p⟩ ⟨-, -, hp⟩
  obtain ⟨θ, hθ⟩ := exists_circleChart_zero hp
  have h0 : cylinderSlice (0 : Coord₂) = 0 := map_zero _
  have hsq : ∀ q ∈ branchedSquare 2 ⁻¹' cylinderDomain,
      cylinderSlice q ∈ branchedSquare 1 ⁻¹' circleChartDomain := fun q hq => hq
  set Q : Coord₂ → Coord₂ →L[ℝ] Coord₂ →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp cylinderTime cylinderTime +
      (circleLift θ (cylinderSlice q)).bilinearComp cylinderSlice cylinderSlice with hQ
  have hQ' : ∀ q v w, Q q v w = cylinderTime v * cylinderTime w +
      circleLift θ (cylinderSlice q) (cylinderSlice v) (cylinderSlice w) := fun _ _ _ => rfl
  refine ⟨cylinderDomain, cylinderCoordinates t θ, Q,
    isOpen_circleChartDomain.preimage cylinderSlice.continuous, ?_, ?_,
    by rw [ModelWithCorners.interior_eq_univ]; exact mapsTo_univ _ _, ?_, ?_,
    contMDiffOn_cylinderCoordinates t θ, ?_, ?_, ?_, ?_, ?_⟩
  · show cylinderSlice 0 ∈ circleChartDomain
    rw [h0]
    exact ⟨by simp [Real.pi_pos], by simp⟩
  · simp [cylinderCoordinates, h0, hθ]
  · have e : cylinderCoordinates t θ '' cylinderDomain =
        univ ×ˢ (circleChart θ '' circleChartDomain) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨mem_univ _, mem_image_of_mem _ hq⟩
      · rintro ⟨s, y⟩ ⟨-, z, hz, rfl⟩
        have hs : cylinderSlice (!₂[s - t, z.1 0], z.2) = z := by
          refine Prod.ext ?_ rfl
          ext k
          rw [Subsingleton.elim k 0]
          simp [cylinderSlice]
        refine ⟨(!₂[s - t, z.1 0], z.2), ?_, Prod.ext ?_ ?_⟩
        · rw [cylinderDomain, mem_preimage, hs]
          exact hz
        · simp [cylinderCoordinates, cylinderTime]
        · exact congrArg (circleChart θ) hs
    rw [e]
    exact isOpen_univ.prod (isOpen_image_circleChart θ)
  · intro a ha b hb e
    exact eq_of_cylinderTime_of_cylinderSlice
      (add_left_cancel (congrArg Prod.fst e)) (injOn_circleChart θ ha hb (congrArg Prod.snd e))
  · intro q hq
    have inj : Function.Injective
        (mfderiv 𝓘(ℝ, Coord₂) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderCoordinates t θ) q) := by
      intro a b e
      have e : ((cylinderTime a, fderiv ℝ (circleChart θ) (cylinderSlice q) (cylinderSlice a)) :
          ℝ × Space₃) = (cylinderTime b,
            fderiv ℝ (circleChart θ) (cylinderSlice q) (cylinderSlice b)) :=
        ((mfderiv_cylinderCoordinates t θ hq a).symm.trans e).trans
          (mfderiv_cylinderCoordinates t θ hq b)
      exact eq_of_cylinderTime_of_cylinderSlice (congrArg Prod.fst e)
        (injective_fderiv_circleChart θ hq (congrArg Prod.snd e))
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show Coord₂ →L[ℝ] ℝ × Space₃ from mfderiv 𝓘(ℝ, Coord₂) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (cylinderCoordinates t θ) q).toLinearMap) (by simp [Complex.finrank_real_complex])).1 inj⟩
  · intro q hq
    show (_ ∈ univ ∧ circleEquation (circleChart θ (cylinderSlice q)) = 0) ↔ q.2 = 0
    rw [circleEquation_circleChart θ hq]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  · exact contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => by
      simp only [hQ']
      exact contDiffOn_const.add ((((contDiffOn_circleLift θ).comp
        cylinderSlice.contDiff.contDiffOn hsq).clm_apply contDiffOn_const).clm_apply
          contDiffOn_const)
  · intro q hq
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · rw [hQ', hQ', mul_comm, (circleLift_spec θ (hsq q hq) _ _).1]
    · rw [hQ']
      rcases eq_or_ne (cylinderSlice v) 0 with h | h
      · have h1 : cylinderTime v ≠ 0 := fun h1 => hv (eq_of_cylinderTime_of_cylinderSlice
          (h1.trans (map_zero _).symm) (h.trans (map_zero _).symm))
        simp only [h, map_zero, add_zero]
        exact mul_self_pos.2 h1
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
          ((circleLift_spec θ (hsq q hq) _ (cylinderSlice v)).2.1 h)
  · intro q hq hq0 v w
    have hg : HasFDerivAt (fun p => circleBranched θ (cylinderSlice p))
        ((fderiv ℝ (circleBranched θ) (cylinderSlice q)).comp cylinderSlice) q :=
      (((contDiffOn_circleBranched θ).contDiffAt (isOpen_preimage_circleChartDomain.mem_nhds
        (hsq q hq))).differentiableAt (by simp)).hasFDerivAt.comp q cylinderSlice.hasFDerivAt
    have hf := cylinderTime.hasFDerivAt (x := q).const_add t
    have e : ∀ a, mfderiv 𝓘(ℝ, Coord₂) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun p => cylinderCoordinates t θ (branchedSquare 2 p)) q a =
          (cylinderTime a, fderiv ℝ (circleBranched θ) (cylinderSlice q) (cylinderSlice a)) := by
      intro a
      refine (mfderiv_cylinder (f := fun p => t + cylinderTime p)
        (g := fun p => circleBranched θ (cylinderSlice p)) hf.differentiableAt hg.differentiableAt
          a).trans ?_
      rw [hf.fderiv, hg.fderiv]
      rfl
    rw [e v, e w, hQ', (circleLift_spec θ (hsq q hq) _ _).2.2 hq0]
    rfl

end Manifold
