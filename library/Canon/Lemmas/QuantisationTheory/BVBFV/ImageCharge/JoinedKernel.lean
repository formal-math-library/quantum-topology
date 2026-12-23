/-
The kernel of the joined representatives at pairs with a point on the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSides

/-!
# The joined kernel on the seam

At a pair with one point on the seam the kernel of the joined representatives with their values on
the seam is the differential of the propagator of the piece of the other point, on the projected
vectors, when that point is second in the first piece or first in the second; at all other pairs
with a point on the seam it is zero.  These are the rules of the values of the joined propagator.

## Main results

* `QuantisationTheory.BVBFV.IsSeamValued.leafKernel_seam_inl`, `leafKernel_seam_inr`,
  `leafKernel_inl_seam`, `leafKernel_inr_seam`, `leafKernel_seam_seam`.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n} {p : P.M → G.S}

/-- Products with a zero form vanish. -/
theorem crossValue_joinedDegree_zero (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (v : Fin (n + 1) → PointVector n × PointVector n) :
    (∀ b : PointVector n [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ,
      crossValue (0 : PointVector n [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ) b v = 0) ∧
    ∀ a : PointVector n [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ,
      crossValue a (0 : PointVector n [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ) v = 0 := by
  have he := exists_continuousLinearMap_crossValue
    (Nat.add_sub_cancel' (joinedDegree_le c₁ c₂ R)) v
  refine ⟨fun b => ?_, fun a => ?_⟩
  · obtain ⟨Λ, hΛ⟩ := he.2 b
    rw [hΛ, map_zero]
  · obtain ⟨Λ, hΛ⟩ := he.1 a
    rw [hΛ, map_zero]

/-- A form read through the inverse of a bijective map. -/
theorem apply_eq_of_comp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {A : E →L[ℝ] F}
    (hA : Bijective A) {q : ℕ} {a : F [⋀^Fin q]→L[ℝ] ℝ} {b : E [⋀^Fin q]→L[ℝ] ℝ}
    (h : a.compContinuousLinearMap A = b) : a = b.compContinuousLinearMap A.inverse := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  choose v hv using fun i => hA.2 (w i)
  rw [← funext hv, ← h]
  simp [comp_def, inverse_apply_of_bijective hA]

/-- The product of two forms on pairs of images of vectors. -/
theorem crossValue_prodMap {q r : ℕ} (a : PointVector n [⋀^Fin q]→L[ℝ] ℝ)
    (b : PointVector n [⋀^Fin r]→L[ℝ] ℝ) (A B : PointVector n →L[ℝ] PointVector n) {N : ℕ}
    (w : Fin N → PointVector n × PointVector n) :
    crossValue a b (fun i => (A (w i).1, B (w i).2)) =
      crossValue (a.compContinuousLinearMap A) (b.compContinuousLinearMap B) w := by
  rw [crossValue, crossValue,
    show (fun i => (A (w i).1, B (w i).2)) = A.prodMap B ∘ w from rfl, ← wedgeValue_map_comp]
  rfl

variable (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (hval : IsSeamValued G c₁ c₂ p chi chiDual)
  {x : P.M}
include hval

/-- The values of the representatives at a seam point. -/
theorem IsSeamValued.apply_seam (hx : x ∈ range G.seam) :
    (∀ R, (show PointVector n [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ from chi R x) =
      (show SeamVector n [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ from
        joinedFaceA G c₁ c₂ R (p x)).compContinuousLinearMap (footTangent G p x)) ∧
    ∀ R, (show PointVector n [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ from chiDual R x) =
      (show SeamVector n [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ from
        joinedFaceB G c₁ c₂ R (p x)).compContinuousLinearMap (footTangent G p x) := by
  obtain ⟨s, rfl⟩ := hx
  exact ⟨fun R => (hval.chi_seam R s).trans
      (ContinuousAlternatingMap.ext fun v => Manifold.pullback_apply _ _ _ _),
    fun R => (hval.chiDual_seam R s).trans
      (ContinuousAlternatingMap.ext fun v => Manifold.pullback_apply _ _ _ _)⟩

include hJ

/-- A seam point and a point of the first piece. -/
theorem IsSeamValued.leafKernel_seam_inl (hx : x ∈ range G.seam) {y : P₁.M}
    (hy : y ∉ range (seamPointFst G)) (hne : seamPointFst G (p x) ≠ y) :
    leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual
        (x, G.fold (Sum.inl y)) =
      (show (PointVector n × PointVector n) [⋀^Fin (n + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c₁.gaugeData.eta
          (seamPointFst G (p x), y)).compContinuousLinearMap
      (((seamTangentFst G (p x)).comp (footTangent G p x)).prodMap
        (foldTangentFst G y).inverse) := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (leafKernel_apply _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (c₁.extDeriv_propagator (seamPointFst G (p x), y) hne
    (fun i => (seamTangentFst G (p x) (footTangent G p x (w i).1),
      (foldTangentFst G y).inverse (w i).2))).symm
  rw [Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
    (Finset.sum_eq_zero fun r _ => ?_)).trans (add_zero _)
  · refine congrArg (_ * ·) ?_
    refine Eq.trans ?_ (crossValue_prodMap _ _
      ((seamTangentFst G (p x)).comp (footTangent G p x)) (foldTangentFst G y).inverse w).symm
    refine congrArg₂ (fun a b => crossValue a b w) (((hval.apply_seam hx).1 (Sum.inl r)).trans
      (ContinuousAlternatingMap.ext fun v => Manifold.pullback_apply _ _ _ _)) ?_
    exact apply_eq_of_comp_eq (bijective_foldTangentFst G y) (hJ.chiDual_fst r y hy)
  · refine mul_eq_zero_of_right _ ?_
    refine Eq.trans (congrArg (fun a => crossValue a _ w) ?_)
      ((crossValue_joinedDegree_zero (Sum.inr r) w).1 _)
    exact ((hval.apply_seam hx).1 (Sum.inr r)).trans
      (ContinuousAlternatingMap.ext fun v => rfl)

/-- A seam point and a point of the second piece. -/
theorem IsSeamValued.leafKernel_seam_inr (hx : x ∈ range G.seam) {y : P₂.M}
    (hy : y ∉ range (seamPointSnd G)) :
    leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual
      (x, G.fold (Sum.inr y)) = 0 := by
  refine ContinuousAlternatingMap.ext fun w => (leafKernel_apply _ _ _ _ _ _).trans ?_
  refine Finset.sum_eq_zero fun R _ => mul_eq_zero_of_right _ ?_
  rcases R with r | r
  · exact (congrArg (fun b => crossValue _ b w) (hJ.chiDual_opposite r y hy)).trans
      ((crossValue_joinedDegree_zero (Sum.inl r) w).2 _)
  · refine Eq.trans (congrArg (fun a => crossValue a _ w) ?_)
      ((crossValue_joinedDegree_zero (Sum.inr r) w).1 _)
    exact ((hval.apply_seam hx).1 (Sum.inr r)).trans
      (ContinuousAlternatingMap.ext fun v => rfl)

/-- A point of the first piece and a seam point. -/
theorem IsSeamValued.leafKernel_inl_seam {x : P₁.M} (hx : x ∉ range (seamPointFst G)) {y : P.M}
    (hy : y ∈ range G.seam) :
    leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual
      (G.fold (Sum.inl x), y) = 0 := by
  refine ContinuousAlternatingMap.ext fun w => (leafKernel_apply _ _ _ _ _ _).trans ?_
  refine Finset.sum_eq_zero fun R _ => mul_eq_zero_of_right _ ?_
  rcases R with r | r
  · refine Eq.trans (congrArg (fun b => crossValue _ b w) ?_)
      ((crossValue_joinedDegree_zero (Sum.inl r) w).2 _)
    exact ((hval.apply_seam hy).2 (Sum.inl r)).trans
      (ContinuousAlternatingMap.ext fun v => rfl)
  · exact (congrArg (fun a => crossValue a _ w) (hJ.chi_opposite r x hx)).trans
      ((crossValue_joinedDegree_zero (Sum.inr r) w).1 _)

/-- A point of the second piece and a seam point. -/
theorem IsSeamValued.leafKernel_inr_seam {x : P₂.M} (hx : x ∉ range (seamPointSnd G)) {y : P.M}
    (hy : y ∈ range G.seam) (hne : x ≠ seamPointSnd G (p y)) :
    leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual
        (G.fold (Sum.inr x), y) =
      (show (PointVector n × PointVector n) [⋀^Fin (n + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c₂.gaugeData.eta
          (x, seamPointSnd G (p y))).compContinuousLinearMap
      ((foldTangentSnd G x).inverse.prodMap
        ((seamTangentSnd G (p y)).comp (footTangent G p y))) := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (leafKernel_apply _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (c₂.extDeriv_propagator (x, seamPointSnd G (p y)) hne
    (fun i => ((foldTangentSnd G x).inverse (w i).1,
      seamTangentSnd G (p y) (footTangent G p y (w i).2)))).symm
  rw [Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun r _ => ?_)
    (Finset.sum_congr rfl fun r _ => ?_)).trans (zero_add _)
  · refine mul_eq_zero_of_right _ ?_
    refine Eq.trans (congrArg (fun b => crossValue _ b w) ?_)
      ((crossValue_joinedDegree_zero (Sum.inl r) w).2 _)
    exact ((hval.apply_seam hy).2 (Sum.inl r)).trans
      (ContinuousAlternatingMap.ext fun v => rfl)
  · refine congrArg (_ * ·) ?_
    refine Eq.trans ?_ (crossValue_prodMap _ _ (foldTangentSnd G x).inverse
      ((seamTangentSnd G (p y)).comp (footTangent G p y)) w).symm
    refine congrArg₂ (fun a b => crossValue a b w)
      (apply_eq_of_comp_eq (bijective_foldTangentSnd G x) (hJ.chi_snd r x hx)) ?_
    exact ((hval.apply_seam hy).2 (Sum.inr r)).trans
      (ContinuousAlternatingMap.ext fun v => Manifold.pullback_apply _ _ _ _)

omit hJ in
/-- Two seam points. -/
theorem IsSeamValued.leafKernel_seam_seam {y : P.M} (hx : x ∈ range G.seam)
    (hy : y ∈ range G.seam) :
    leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual (x, y) = 0 := by
  refine ContinuousAlternatingMap.ext fun w => (leafKernel_apply _ _ _ _ _ _).trans ?_
  refine Finset.sum_eq_zero fun R _ => mul_eq_zero_of_right _ ?_
  rcases R with r | r
  · refine Eq.trans (congrArg (fun b => crossValue _ b w) ?_)
      ((crossValue_joinedDegree_zero (Sum.inl r) w).2 _)
    exact ((hval.apply_seam hy).2 (Sum.inl r)).trans
      (ContinuousAlternatingMap.ext fun v => rfl)
  · refine Eq.trans (congrArg (fun a => crossValue a _ w) ?_)
      ((crossValue_joinedDegree_zero (Sum.inr r) w).1 _)
    exact ((hval.apply_seam hx).1 (Sum.inr r)).trans
      (ContinuousAlternatingMap.ext fun v => rfl)

end QuantisationTheory.BVBFV

end
