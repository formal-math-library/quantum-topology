/-
The flat edge of the image form: a universal form after a shear, and reflections of its axes.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatFormula
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ImageModel
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The flat edge of the image form

Without translation the flat edge of the image form is the pull-back of the universal form along
the motions of the normal vectors and the velocities of the images, once the relative positions
are sheared by the tangential part of the second derivative of the horizontal part.  The shear
keeps the heights.  An axis of unit length orthogonal to the normal gives a reflection fixing the
normal vectors, with determinant minus one.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.flatEdge_eq`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_axis_reflection`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Universal

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N}
  (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) (hA : A ∈ immersive) {u : Coord N}
  (hu : rangeProj A u ≠ 0)

include hg hε hA hu

/-- The universal form sees vertical velocities through their tangential coordinates only. -/
theorem universalEdge_congr {ξ ξ' : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord N}
    (h1 : ∀ i, (ξ i).1 = (ξ' i).1) (h2 : ∀ i, leftInv A (ξ i).2 = leftInv A (ξ' i).2) :
    universalEdge g A u ξ = universalEdge g A u ξ' := by
  rw [universalEdge_apply hg hε hA hu, universalEdge_apply hg hε hA hu]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  have hint := fun v => ((ContinuousAlternatingMap.apply ℝ
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord N) ℝ v).integral_comp_comm
      (integrable_universalIntegrand (A := A) hg hε (ρ • u))).symm
  refine (hint _).trans (Eq.trans ?_ (hint _).symm)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ContinuousAlternatingMap.apply_apply, universalIntegrand,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  simp [universalSlot_apply, h1, h2]

/-- The universal form is homogeneous of degree zero. -/
theorem universalEdge_smul {c : ℝ} (hc : 0 < c)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord N) :
    universalEdge g A (c • u) (fun i => ((ξ i).1, c • (ξ i).2)) = universalEdge g A u ξ := by
  have hcu : rangeProj A (c • u) ≠ 0 := by simpa [hc.ne'] using hu
  rw [universalEdge_apply hg hε hA hcu, universalEdge_apply hg hε hA hu]
  set F : ℝ → ℝ := fun ρ => universalThom g A (ρ • u)
    (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), u) fun i => ((ξ i).1, ρ • (ξ i).2))
  have key : ∀ ρ : ℝ, universalThom g A (ρ • c • u) (Fin.cons
      ((0 : Coord N →L[ℝ] Coord (n + 1)), c • u) fun i => ((ξ i).1, ρ • c • (ξ i).2)) =
      c * F (c * ρ) := fun ρ => by
    have h := (universalThom g A ((c * ρ) • u)).toMultilinearMap.cons_smul
      (fun i => ((ξ i).1, (c * ρ) • (ξ i).2)) c ((0 : Coord N →L[ℝ] Coord (n + 1)), u)
    simpa [F, smul_smul, mul_comm] using h
  simp only [key]
  rw [integral_const_mul, integral_comp_mul_left_Ioi F 0 hc, mul_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end Universal

section Image

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} {G : Coord (n + 1) → Coord N} {ν : Coord N}
  {ℓ : Coord (n + 1) →L[ℝ] ℝ} {U : Set (Coord (n + 1))} (hF : IsSeamChart G ν ℓ U)
  (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) (c : Coord (n + 1) → ℝ)

/-- The motion of the normal vectors of a field of differentials along a velocity. -/
def normalMotion (U : Set (Coord (n + 1))) (A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N)
    (w : Coord (n + 1)) : Coord (n + 1) →L[ℝ] Coord N →L[ℝ] Coord (n + 1) :=
  ContinuousLinearMap.compL ℝ (Coord N) (Coord N) (Coord (n + 1)) (leftInv (A w)) ∘L
    fderivWithin ℝ (fun z => rangeProj (A z)) U w

/-- The shear of a relative position along a velocity: the tangential part of the second
derivative of the horizontal part. -/
def seamShear (A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N) (G : Coord (n + 1) → Coord N)
    (w : Coord (n + 1)) : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] Coord (n + 1) :=
  ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Coord N) (Coord (n + 1)) (leftInv (A w)) ∘L
    fderiv ℝ (fderiv ℝ G) w

include hF in
/-- The normal is orthogonal to the second derivative of the horizontal part. -/
theorem IsSeamChart.inner_secondDeriv {w : Coord (n + 1)} (hw : w ∈ U) (d b : Coord (n + 1)) :
    ⟪ν, fderiv ℝ (fderiv ℝ G) w d b⟫ = 0 := by
  have hn : U ∈ 𝓝 w := hF.isOpen.mem_nhds hw
  have hG' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) w) w :=
    ((hF.contDiffOn_fderiv.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  set L : (Coord (n + 1) →L[ℝ] Coord N) →L[ℝ] ℝ :=
    (innerSL ℝ ν).comp (ContinuousLinearMap.apply ℝ (Coord N) b)
  have h1 : HasFDerivAt (fun x => ⟪ν, fderiv ℝ G x b⟫)
      (L.comp (fderiv ℝ (fderiv ℝ G) w)) w :=
    L.hasFDerivAt.comp w hG'
  have h2 : HasFDerivAt (fun x => ⟪ν, fderiv ℝ G x b⟫) (0 : Coord (n + 1) →L[ℝ] ℝ) w :=
    (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
      (eventually_of_mem hn fun x hx => hF.inner_fderiv hx b)
  exact DFunLike.congr_fun (h1.unique h2) d

include hF in
/-- The shear keeps heights, and its image is the tangential part of the second derivative. -/
theorem IsSeamChart.seamShear_apply {w : Coord (n + 1)} (hw : w ∈ U) (d b : Coord (n + 1)) :
    ℓ (seamShear (seamDeriv G ν ℓ) G w d b) = 0 ∧
      fderiv ℝ G w (seamShear (seamDeriv G ν ℓ) G w d b) =
        rangeProj (seamDeriv G ν ℓ w) (fderiv ℝ (fderiv ℝ G) w d b) := by
  set A₀ := seamDeriv G ν ℓ w
  set x := fderiv ℝ (fderiv ℝ G) w d b
  have hA := hF.immersive w hw
  have hs : seamShear (seamDeriv G ν ℓ) G w d b = leftInv A₀ x := rfl
  have hPν : rangeProj A₀ ν = ν := by simpa using hF.rangeProj_velocity hw 0 1
  have h0 : ℓ (seamShear (seamDeriv G ν ℓ) G w d b) = 0 := by
    rw [← hF.inner_seamDeriv hw, hs, ← rangeProj_apply]
    have := inner_sub_rangeProj hA x (leftInv A₀ ν)
    rw [← rangeProj_apply, hPν, inner_sub_left, sub_eq_zero] at this
    rw [real_inner_comm, ← this, real_inner_comm]
    exact hF.inner_secondDeriv hw d b
  refine ⟨h0, ?_⟩
  have h1 : A₀ (seamShear (seamDeriv G ν ℓ) G w d b) =
      fderiv ℝ G w (seamShear (seamDeriv G ν ℓ) G w d b) := by
    rw [show A₀ = fderiv ℝ G w + ℓ.smulRight ν from rfl, add_apply,
      ContinuousLinearMap.smulRight_apply, h0, zero_smul, add_zero]
  rw [← h1, hs, ← rangeProj_apply]

include hF hg hε in
/-- **The flat edge of the image form**: the universal form at the flat images, on the motions of
the normal vectors and the flat velocities of the sheared relative positions. -/
theorem IsSeamChart.flatEdge_eq {w : Coord (n + 1)} (hw : w ∈ U) {ya yb : Coord (n + 1)} {σ : ℝ}
    (hσ : 0 < σ) (v : Fin n → Coord (n + 1) × Coord (n + 1) × Coord (n + 1) × ℝ) :
    flatEdge (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G)) ℓ ν (fieldPolar g U c (seamDeriv G ν ℓ))
        w ya yb σ v =
      c w * universalEdge g (seamDeriv G ν ℓ w)
          (fderiv ℝ G w (ya - yb) + edgeHeight ℓ ya yb σ • ν)
          fun i => (normalMotion U (seamDeriv G ν ℓ) w (v i).1,
            fderiv ℝ G w (((v i).2.1 + seamShear (seamDeriv G ν ℓ) G w ya (v i).1) -
                ((v i).2.2.1 + seamShear (seamDeriv G ν ℓ) G w yb (v i).1)) +
            heightVelocity ℓ ya yb σ (v i) • ν) := by
  set m := edgeScale ℓ ya yb σ
  set u := fderiv ℝ G w (ya - yb) + edgeHeight ℓ ya yb σ • ν
  set A := seamDeriv G ν ℓ
  have hA : A w ∈ AngularForm.immersive := hF.immersive w hw
  have hm : 0 < m := lt_of_lt_of_le hσ ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨c₀, B, hc, -, hB⟩ := exists_edgeHeight_bounds (E := Coord (n + 1))
  obtain ⟨hlo, -, hmax⟩ := hB ℓ ya yb σ hσ
  have hu : rangeProj (A w) u ≠ 0 := by
    rw [hF.rangeProj_velocity hw]
    obtain ⟨c', hc', hlow⟩ := hF.exists_velocity_lower (isCompact_singleton (x := w))
      (singleton_subset_iff.2 hw)
    intro h0
    have := hlow w rfl (ya - yb) _ hlo
    rw [h0, norm_zero] at this
    linarith [mul_le_mul_of_nonneg_left hmax hc'.le, mul_pos hc' (mul_pos hc hm)]
  have hu' : rangeProj (A w) (m⁻¹ • u) ≠ 0 := by simpa [hm.ne'] using hu
  rw [flatEdge_apply, fieldPolar, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, polarLocal]
  congr 1
  refine (radialValue_thomValue_eq hg hε (δ := jetField U A 0 w) hA (by simp [jetField]) hu'
    _).trans ?_
  refine ((universalEdge_congr hg hε hA hu' (fun i => ?_) fun i => ?_).trans
    (universalEdge_smul hg hε hA hu (inv_pos.2 hm) fun i =>
      (normalMotion U A w (v i).1, fderiv ℝ G w
        (((v i).2.1 + seamShear A G w ya (v i).1) -
          ((v i).2.2.1 + seamShear A G w yb (v i).1)) + heightVelocity ℓ ya yb σ (v i) • ν)))
  · rfl
  · show leftInv (A w) (m⁻¹ • (fderiv ℝ (fderiv ℝ G) w (ya - yb) (v i).1 + fderiv ℝ G w
      ((v i).2.1 - (v i).2.2.1) + heightVelocity ℓ ya yb σ (v i) • ν)) = _
    have h1 : (v i).2.1 + seamShear A G w ya (v i).1 - ((v i).2.2.1 + seamShear A G w yb (v i).1) =
        (v i).2.1 - (v i).2.2.1 + seamShear A G w (ya - yb) (v i).1 := by
      simp only [map_sub, sub_apply]
      abel
    simp only [h1, map_smul, map_add]
    rw [(hF.seamShear_apply hw (ya - yb) (v i).1).2, leftInv_rangeProj hA]
    simp only [map_sub, sub_apply]
    module

end Image

section Axis

variable {m N : ℕ} {A : Coord (m + 1) →L[ℝ] Coord N}

/-- **The reflection of an axis** of unit length. -/
theorem exists_axis_reflection (hA : A ∈ immersive) {a : Coord (m + 1)} (ha : ‖A a‖ = 1) :
    ∃ (O : Coord N →L[ℝ] Coord N) (R : Coord (m + 1) →L[ℝ] Coord (m + 1)),
      (∀ v, O v = v - (2 * ⟪A a, v⟫) • A a) ∧ (∀ x, R x = x - (2 * ⟪A a, A x⟫) • a) ∧
      (∀ v, O (O v) = v) ∧ (∀ x, R (R x) = x) ∧
      (∀ v, leftInv A (O v) = R (leftInv A v)) ∧
      (∀ v, O (v - rangeProj A v) = v - rangeProj A v) ∧ (∀ v, ‖O v‖ = ‖v‖) ∧
      (∀ x, O (A x) = A (R x)) ∧ LinearMap.det R.toLinearMap = -1 := by
  have h1 : ⟪A a, A a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  set O : Coord N →L[ℝ] Coord N :=
    ContinuousLinearMap.id ℝ _ - ((2 : ℝ) • innerSL ℝ (A a)).smulRight (A a)
  set R : Coord (m + 1) →L[ℝ] Coord (m + 1) :=
    ContinuousLinearMap.id ℝ _ - (((2 : ℝ) • innerSL ℝ (A a)).comp A).smulRight a
  have hO : ∀ v, O v = v - (2 * ⟪A a, v⟫) • A a := fun v => by simp [O]
  have hR : ∀ x, R x = x - (2 * ⟪A a, A x⟫) • a := fun x => by simp [R]
  refine ⟨O, R, hO, hR, fun v => ?_, fun x => ?_, fun v => ?_, fun v => ?_, fun v => ?_,
    fun x => ?_, ?_⟩
  · simp only [hO, inner_sub_right, inner_smul_right, h1]
    module
  · simp only [hR, map_sub, map_smul, inner_sub_right, inner_smul_right, h1]
    module
  · have h2 : ⟪A a, A (leftInv A v)⟫ = ⟪A a, v⟫ := by
      have := inner_sub_rangeProj hA v a
      rw [inner_sub_left, sub_eq_zero, rangeProj_apply] at this
      rw [real_inner_comm, ← this, real_inner_comm]
    rw [hO, hR, map_sub, map_smul, leftInv_apply_self hA, h2]
  · rw [hO, real_inner_comm, inner_sub_rangeProj hA, mul_zero, zero_smul, sub_zero]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hO, norm_sub_sq_real, norm_smul, ha,
      inner_smul_right, real_inner_comm v, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  · rw [hO, hR, map_sub, map_smul]
  · have h3 : R.toLinearMap = LinearMap.transvection
        (-((2 : ℝ) • ((innerSL ℝ (A a)).comp A).toLinearMap)) a := by
      refine LinearMap.ext fun x => ?_
      simp [hR, LinearMap.transvection.apply, sub_eq_add_neg]
    rw [h3, LinearMap.transvection.det]
    simp [ha]
    norm_num

end Axis

end QuantisationTheory.BVBFV.ClusterLimit

end
