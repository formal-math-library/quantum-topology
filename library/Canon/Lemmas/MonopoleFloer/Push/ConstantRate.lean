/-
Equations over the cylinder with another rate in the direction normal to the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalPart

/-!
# Constant equations with another rate

The constant equation over the cylinder at a critical point in the boundary of the blow-up stays
invertible, if the direction normal to the boundary gets another rate which is not zero.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_line_add_normalTerm`: these equations are
  invertible.
-/

open scoped RealInnerProductSpace
open Module MonopoleFloer UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- **A gap stays** if a direction in which the equation is a scalar one gets another rate. -/
private theorem hasGap_add_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {B P : Completion S →L[ℝ] Completion S} (h : HasGap T 0 B) (hT : T.IsSymmetric)
    {φ : S} (hφ : ‖φ‖ = 1) {l m : ℝ} (hm : l + m ≠ 0)
    (hl : ∀ v : S, ⟪(φ : Completion S), B v⟫ = ⟪φ, T v⟫ + l * ⟪φ, v⟫)
    (hP : ∀ v : S, P v = ⟪φ, v⟫ • (φ : Completion S)) : HasGap T 0 (B + m • P) := by
  obtain ⟨Q, Q', hQ, hQ', h⟩ := h
  set R : End ℝ S := (innerₛₗ ℝ φ).smulRight φ
  have hR (v : S) : R v = ⟪φ, v⟫ • φ := rfl
  have h1 (v w : S) : ⟪Q v, w⟫ = ⟪v, Q' w⟫ := by
    rw [← Completion.inner_coe, ← hQ, ← Completion.inner_coe v, ← hQ',
      ContinuousLinearMap.adjoint_inner_right]
  have h2 : (-T + (Q' + m • R)) φ = (l + m) • φ := ext_inner_right ℝ fun v => by
    have h3 := hl v
    rw [hQ, Completion.inner_coe, real_inner_comm, h1, real_inner_comm] at h3
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, hR,
      real_inner_self_eq_norm_sq, hφ, inner_add_left, inner_add_left, h3, inner_neg_left, hT,
      one_pow, one_smul, real_inner_smul_left, real_inner_smul_left]
    ring
  refine hasGap_of_inner_eq (Q := Q + m • R) (Q' := Q' + m • R) (fun v => ?_) (fun v w => ?_)
    fun μ τ x y hμ hw => h μ τ x y hμ ?_
  · rw [add_apply, smul_apply, hQ, hP, LinearMap.add_apply, LinearMap.smul_apply, hR,
      Completion.coe_add, Completion.coe_smul, Completion.coe_smul]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, hR,
      hR, inner_add_left, inner_add_right, h1, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm v, mul_comm ⟪φ, w⟫]
  · obtain rfl := abs_nonpos_iff.1 hμ
    have h3 := hw φ
    rw [h2, Completion.coe_smul, inner_smul_right, inner_smul_right] at h3
    have h4 : ((l + m) ^ 2 + τ ^ 2) * ⟪x, (φ : Completion S)⟫ = 0 := by
      linear_combination (l + m) * h3.1 - τ * h3.2
    have h5 : ⟪x, (φ : Completion S)⟫ = 0 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    have h6 : ⟪y, (φ : Completion S)⟫ = 0 := by simpa [h5, hm] using h3.2
    refine fun v => ?_
    have h7 : (-T + (Q' + m • R)) v = (-T + Q') v + (m * ⟪φ, v⟫) • φ := by
      rw [mul_smul, ← hR, ← add_assoc]
      rfl
    have h8 := hw v
    rw [h7, Completion.coe_add, Completion.coe_smul, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, h5, h6, mul_zero, add_zero, add_zero] at h8
    exact h8


/-- The same on the other side of an isometry. -/
private theorem exists_hasGap {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] {U : S ≃ₗᵢ[ℝ] S'} {T : End ℝ S} {A : End ℝ S'}
    (hA : ∀ v, U (T v) = -A (U v)) {B : Completion S →L[ℝ] Completion S} (h : HasGap T 0 B)
    (hT : T.IsSymmetric) {φ : S'} (hφ : ‖φ‖ = 1) {l m : ℝ} (hm : l + m ≠ 0)
    (hl : ∀ v : S', ⟪(φ : Completion S'), A v + termCongr U B v⟫ = l * ⟪φ, v⟫)
    {P : Completion S' →L[ℝ] Completion S'} (hP : ∀ v : S', P v = ⟪φ, v⟫ • (φ : Completion S')) :
    ∃ B', HasGap T 0 B' ∧ termCongr U (B' - (0 : ℝ) • .id ℝ _) = termCongr U B + m • P := by
  obtain ⟨φ, rfl⟩ := U.surjective φ
  set P' := (innerSL ℝ (φ : Completion S)).smulRight (φ : Completion S)
  have h1 (v : S) : P' v = ⟪φ, v⟫ • (φ : Completion S) := by
    rw [← Completion.inner_coe]
    rfl
  refine ⟨_, hasGap_add_smul h hT ((U.norm_map φ).symm.trans hφ) hm (fun v => ?_) h1, ?_⟩
  · have h2 := hl (U v)
    have h3 : (A (U v) : Completion S') = completionCongr U (-(T v : Completion S)) := by
      rw [map_neg, completionCongr_coe, hA, Completion.coe_neg, neg_neg]
    rw [h3, ← completionCongr_coe, ← completionCongr_coe, termCongr_apply, ← map_add,
      LinearIsometryEquiv.inner_map_map, U.inner_map_map, inner_add_right, inner_neg_right,
      Completion.inner_coe] at h2
    linarith
  · rw [zero_smul, sub_zero, map_add, map_smul]
    refine congrArg (_ + m • ·) (eq_of_forall_coe (U.surjective.forall.2 fun v => ?_))
    rw [← completionCongr_coe, termCongr_apply, h1, map_smul, completionCongr_coe,
      completionCongr_coe, hP, U.inner_map_map]

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- **Constant equations with another rate** in the direction normal to the boundary are invertible
if the rate is not zero. -/
theorem isInvertible_line_add_normalTerm
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (x : D.Point)
    (h0 : x.1.radius = 0) {m : ℝ}
    (hm : rate D.isLocalFrameOn D.field D.perturbation x.1 + m ≠ 0) :
    (D.line (.const ℝ (D.pointTerm x.1 + m • D.normalTerm x.1))).IsInvertible := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero D.isTame
    hT x.2.1
  have h1 := hasGap_of_areSwitchedTerms D.contMDiff_field D.field_ne_zero D.isTame h (a := ⊤)
    (hD.1 x.1 x.2)
  obtain ⟨w, h2, h3, h4⟩ := exists_normal_point x h0
  rw [← (h.isPointTerm ⊤).eq (isPointTerm_pointTerm x)] at h4 ⊢
  obtain ⟨B', h5, h6⟩ := exists_hasGap sectionEquiv_freeOperator h1 hT.isSymmetric h2 hm h4 h3
  have h7 := h5.isInvertible_evolution_const D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol (fun v => by
      rw [sectionEquiv_freeOperator, LinearMap.neg_apply]) hT.toRegularOperator (δ := 0) abs_zero.le
  exact (isInvertible_line_iff _).2 (h6 ▸ h7)

end FurtherProofs.MonopoleKnot.SliceDatum
