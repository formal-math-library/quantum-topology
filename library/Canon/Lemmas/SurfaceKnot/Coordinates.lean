/-
A family of surfaces read in a chart: derivatives, changes of chart, the normal.
-/
import Canon.Lemmas.SurfaceKnot.Genericity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# A family of surfaces in a chart

The family and its projection as functions of the time and the coordinates of a fixed chart.  The
tangent vectors, the differential of the projection and the normal at nearby points are compared
with the partial derivatives in the fixed chart; the normal changes by a positive factor.

## Main results

* `SurfaceKnot.Family.exists_normal_eq_smul`: the normal at a point near the centre of a chart is
  a positive multiple of the one computed in that chart.
* `SurfaceKnot.Family.isImmersedAt_iff`: the projection is an immersion where the normal is not
  zero.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

theorem cross₃_apply_zero (a b : E3) : cross₃ a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross₃, cross_apply]

theorem cross₃_apply_one (a b : E3) : cross₃ a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross₃, cross_apply]

theorem cross₃_apply_two (a b : E3) : cross₃ a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross₃, cross_apply]

/-- The cross product is orthogonal to its first factor. -/
theorem inner_cross₃_left (a b : E3) : ⟪cross₃ a b, a⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross₃_apply_zero, cross₃_apply_one,
    cross₃_apply_two]
  ring

/-- The cross product is orthogonal to its second factor. -/
theorem inner_cross₃_right (a b : E3) : ⟪cross₃ a b, b⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross₃_apply_zero, cross₃_apply_one,
    cross₃_apply_two]
  ring

/-- The cross product of two combinations of two vectors. -/
theorem cross₃_combination (a b : E3) (p q r s : ℝ) :
    cross₃ (p • a + q • b) (r • a + s • b) = (p * s - q * r) • cross₃ a b := by
  ext i; fin_cases i <;>
    simp [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two] <;> ring

/-- A vector of the plane in the standard basis. -/
theorem E2.eq_sum_single (w : E2) :
    w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- The determinant of an endomorphism of the plane in the standard basis. -/
theorem E2.det_eq (T : E2 →L[ℝ] E2) :
    T.det = T (EuclideanSpace.single 0 1) 0 * T (EuclideanSpace.single 1 1) 1 -
      T (EuclideanSpace.single 0 1) 1 * T (EuclideanSpace.single 1 1) 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- A linear map of the plane to three-space is injective exactly when the cross product of the
images of the basis is not zero. -/
theorem injective_iff_cross₃_ne_zero (D : E2 →L[ℝ] E3) :
    Function.Injective D ↔
      cross₃ (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1)) ≠ 0 := by
  set a := D (EuclideanSpace.single 0 1) with ha
  set b := D (EuclideanSpace.single 1 1) with hb
  have hD : ∀ w : E2, D w = w 0 • a + w 1 • b := fun w => by
    conv_lhs => rw [E2.eq_sum_single w]
    simp [ha, hb]
  constructor
  · intro h h0
    have key : ∀ p q : ℝ, p • a + q • b = 0 → p = 0 ∧ q = 0 := fun p q hpq => by
      have : D !₂[p, q] = D 0 := by rw [hD, map_zero]; simpa using hpq
      have := h this
      exact ⟨by simpa using congrArg (fun w : E2 => w 0) this,
        by simpa using congrArg (fun w : E2 => w 1) this⟩
    have e0 := congrArg (fun v : E3 => v 0) h0
    have e1 := congrArg (fun v : E3 => v 1) h0
    have e2 := congrArg (fun v : E3 => v 2) h0
    simp only [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two, PiLp.zero_apply] at e0 e1 e2
    have q0 := key (b 0) (-a 0) (by
      ext i; fin_cases i <;> simp <;> linarith)
    have q1 := key (b 1) (-a 1) (by
      ext i; fin_cases i <;> simp <;> linarith)
    have q2 := key (b 2) (-a 2) (by
      ext i; fin_cases i <;> simp <;> linarith)
    have : (1 : ℝ) = 0 := (key 1 0 (by
      ext i; fin_cases i <;> simp <;> linarith [q0.2, q1.2, q2.2])).1
    exact one_ne_zero this
  · intro h0
    refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
    rw [hD] at hw
    have h1 := cross₃_combination a b (w 0) (w 1) 0 1
    have h2 := cross₃_combination a b 1 0 (w 0) (w 1)
    rw [hw] at h1 h2
    have z : ∀ v : E3, cross₃ 0 v = 0 ∧ cross₃ v 0 = 0 := fun v => by
      constructor <;> ext i <;> fin_cases i <;>
        simp [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two]
    rw [(z _).1] at h1
    rw [(z _).2] at h2
    simp only [mul_one, mul_zero, sub_zero, one_mul, zero_mul] at h1 h2
    have e0 : w 0 = 0 := (smul_eq_zero.1 h1.symm).resolve_right h0
    have e1 : w 1 = 0 := (smul_eq_zero.1 h2.symm).resolve_right h0
    ext i; fin_cases i <;> simp [e0, e1]

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The family in the chart around `a`, as a function of the time and the coordinates. -/
def chartMap (a : M) (p : ℝ × E2) : E4 := e.toFun p.1 ((A.chart a).symm p.2)

/-- The projected family in the chart around `a`. -/
def chartShadow (a : M) (p : ℝ × E2) : E3 := proj (e.chartMap a p)

/-- The family is smooth near every point of a chart. -/
theorem contDiffAt_chartMap {a : M} {p : ℝ × E2} (hp : p.2 ∈ (A.chart a).target) :
    ContDiffAt ℝ ∞ (e.chartMap a) p :=
  (e.contDiffOn a).contDiffAt ((isOpen_univ.prod (A.chart a).open_target).mem_nhds ⟨mem_univ _, hp⟩)

/-- The projected family is smooth near every point of a chart. -/
theorem contDiffAt_chartShadow {a : M} {p : ℝ × E2} (hp : p.2 ∈ (A.chart a).target) :
    ContDiffAt ℝ ∞ (e.chartShadow a) p :=
  proj.contDiff.contDiffAt.comp p (e.contDiffAt_chartMap hp)

/-- The projected family in a chart is strictly differentiable. -/
theorem hasStrictFDerivAt_chartShadow {a : M} {p : ℝ × E2} (hp : p.2 ∈ (A.chart a).target) :
    HasStrictFDerivAt (e.chartShadow a) (fderiv ℝ (e.chartShadow a) p) p :=
  (e.contDiffAt_chartShadow hp).hasStrictFDerivAt (by simp)

/-- The derivative in the coordinates is the restriction of the total derivative. -/
theorem fderiv_chartShadow_snd {a : M} {t : ℝ} {x : E2} (hx : x ∈ (A.chart a).target) :
    fderiv ℝ (e.shadow t ∘ (A.chart a).symm) x =
      (fderiv ℝ (e.chartShadow a) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E2) :=
  HasFDerivAt.fderiv
    (((e.hasStrictFDerivAt_chartShadow (p := (t, x)) hx).hasFDerivAt).comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))

/-- The differential of the projection at a point from the chart around it. -/
theorem shadowDeriv_eq (t : ℝ) (a : M) :
    e.shadowDeriv t a =
      (fderiv ℝ (e.chartShadow a) (t, A.chart a a)).comp (ContinuousLinearMap.inr ℝ ℝ E2) :=
  e.fderiv_chartShadow_snd ((A.chart a).map_source (A.mem_source a))

/-- The velocity of a point from the chart around any point. -/
theorem shadowVelocity_eq {a b : M} (t : ℝ) (hb : b ∈ (A.chart a).source) :
    e.shadowVelocity t b = fderiv ℝ (e.chartShadow a) (t, A.chart a b) (1, 0) := by
  have h := ((e.hasStrictFDerivAt_chartShadow (p := (t, A.chart a b))
    ((A.chart a).map_source hb)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (A.chart a b)))
  refine HasDerivAt.deriv (h.congr_of_eventuallyEq (.of_forall fun s => ?_))
  simp [chartShadow, chartMap, shadow, (A.chart a).left_inv hb]

/-- The projected tangent vectors are the images of the basis under the differential. -/
theorem shadowTangent_eq (t : ℝ) (a : M) (i : Fin 2) :
    e.shadowTangent t a i = e.shadowDeriv t a (EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (e.toFun t ∘ (A.chart a).symm) (A.chart a a) :=
    ((e.contDiffAt_chartMap (p := (t, A.chart a a))
      ((A.chart a).map_source (A.mem_source a))).differentiableAt (by simp)).comp _
        ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)).differentiableAt
  rw [shadowTangent, shadowDeriv, Atlas.tangent,
    show e.shadow t ∘ (A.chart a).symm = proj ∘ (e.toFun t ∘ (A.chart a).symm) from rfl,
    fderiv_comp _ proj.differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

/-- The projection is an immersion exactly where the normal is not zero. -/
theorem isImmersedAt_iff (t : ℝ) (a : M) : e.IsImmersedAt t a ↔ e.normal t a ≠ 0 := by
  rw [IsImmersedAt, injective_iff_cross₃_ne_zero, normal, shadowTangent_eq, shadowTangent_eq]

/-- The normal is orthogonal to the projected tangent plane. -/
theorem inner_normal_shadowDeriv (t : ℝ) (a : M) (w : E2) :
    ⟪e.normal t a, e.shadowDeriv t a w⟫ = 0 := by
  rw [E2.eq_sum_single w, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, normal, shadowTangent_eq, shadowTangent_eq, inner_cross₃_left,
    inner_cross₃_right]
  simp

/-- The normal computed in the chart around another point. -/
def chartNormal (a : M) (p : ℝ × E2) : E3 :=
  cross₃ (fderiv ℝ (e.chartShadow a) p (0, EuclideanSpace.single 0 1))
    (fderiv ℝ (e.chartShadow a) p (0, EuclideanSpace.single 1 1))

/-- The differential at a point of a chart factors through that of the chart by a map of positive
determinant. -/
theorem exists_shadowDeriv_eq_comp {a b : M} (hb : b ∈ (A.chart a).source) (t : ℝ) :
    ∃ T : E2 →L[ℝ] E2, 0 < T.det ∧ e.shadowDeriv t b =
      ((fderiv ℝ (e.chartShadow a) (t, A.chart a b)).comp
        (ContinuousLinearMap.inr ℝ ℝ E2)).comp T := by
  set x₀ := A.chart b b with hx₀
  set φ := A.chart a ∘ (A.chart b).symm with hφ
  have hmem : x₀ ∈ (A.chart b).target ∩ (A.chart b).symm ⁻¹' (A.chart a).source :=
    ⟨(A.chart b).map_source (A.mem_source b),
      show (A.chart b).symm x₀ ∈ _ by rw [hx₀, (A.chart b).left_inv (A.mem_source b)]; exact hb⟩
  have hopen : IsOpen ((A.chart b).target ∩ (A.chart b).symm ⁻¹' (A.chart a).source) :=
    (A.chart b).isOpen_inter_preimage_symm (A.chart a).open_source
  have hφd : DifferentiableAt ℝ φ x₀ :=
    ((A.smooth_change b a).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hφ₀ : φ x₀ = A.chart a b := by
    simp [hφ, hx₀, (A.chart b).left_inv (A.mem_source b)]
  refine ⟨fderiv ℝ φ x₀, A.det_change_pos b a x₀ hmem, ?_⟩
  have heq : e.shadow t ∘ (A.chart b).symm =ᶠ[𝓝 x₀] (e.shadow t ∘ (A.chart a).symm) ∘ φ := by
    filter_upwards [hopen.mem_nhds hmem] with x hx
    show e.shadow t _ = e.shadow t ((A.chart a).symm (A.chart a _))
    rw [(A.chart a).left_inv hx.2]
  have hd : DifferentiableAt ℝ (e.shadow t ∘ (A.chart a).symm) (φ x₀) := by
    rw [hφ₀]
    exact (((e.hasStrictFDerivAt_chartShadow (p := (t, A.chart a b))
      ((A.chart a).map_source hb)).hasFDerivAt).comp (A.chart a b)
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).differentiableAt
  rw [shadowDeriv, heq.fderiv_eq, fderiv_comp x₀ hd hφd, hφ₀,
    e.fderiv_chartShadow_snd ((A.chart a).map_source hb)]

/-- The normal at a point of a chart is a positive multiple of the normal computed in it. -/
theorem exists_normal_eq_smul {a b : M} (hb : b ∈ (A.chart a).source) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ e.normal t b = c • e.chartNormal a (t, A.chart a b) := by
  obtain ⟨T, hT, h⟩ := e.exists_shadowDeriv_eq_comp hb t
  refine ⟨T.det, hT, ?_⟩
  rw [normal, shadowTangent_eq, shadowTangent_eq, h, chartNormal]
  set D := fderiv ℝ (e.chartShadow a) (t, A.chart a b)
  have key : ∀ w : E2, D (0, w) =
      w 0 • D (0, EuclideanSpace.single 0 1) + w 1 • D (0, EuclideanSpace.single 1 1) := fun w => by
    conv_lhs => rw [E2.eq_sum_single w]
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [key, key (T _), cross₃_combination, E2.det_eq]

/-- The normal computed in a fixed chart is continuous. -/
theorem continuousOn_chartNormal (a : M) :
    ContinuousOn (e.chartNormal a) (univ ×ˢ (A.chart a).target) := by
  have h : ContinuousOn (fderiv ℝ (e.chartShadow a)) (univ ×ˢ (A.chart a).target) :=
    fun p hp => ((e.contDiffAt_chartShadow hp.2).continuousAt_fderiv (by simp)).continuousWithinAt
  have hc : ∀ i, ContinuousOn (fun p => fderiv ℝ (e.chartShadow a) p
      (0, EuclideanSpace.single i (1 : ℝ))) (univ ×ˢ (A.chart a).target) :=
    fun i => h.clm_apply continuousOn_const
  unfold chartNormal cross₃
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn ?_
  simp only [cross_apply]
  refine continuousOn_pi.2 fun i => ?_
  have c : ∀ i j, ContinuousOn (fun p => fderiv ℝ (e.chartShadow a) p
      (0, EuclideanSpace.single i (1 : ℝ)) j) (univ ×ˢ (A.chart a).target) := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (hc i)
  fin_cases i <;> simp <;>
    exact ((c _ _).mul (c _ _)).sub ((c _ _).mul (c _ _))

end Family

end SurfaceKnot
