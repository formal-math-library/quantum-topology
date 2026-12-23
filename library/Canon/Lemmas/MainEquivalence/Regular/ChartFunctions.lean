import Canon.Lemmas.ClassicalLanglands.TorusTorsor.CurveCharts
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Canon.MainEquivalence.FramePoint

/-!
# Functions on the charts of a curve

The functions on the overlap of two charts of a curve have all rational functions as fractions, and
the charts are given by the places where the coordinate or its inverse is regular.

## Main results

* `SatakeTheory.MainEquivalence.isFunctionField_ofOverlap`
* `SatakeTheory.MainEquivalence.coord_mem_ring_iff`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory CurveField TensorProduct TopologicalSpace
open ClassicalLanglands ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- **Rational functions are the fractions of functions on the overlap.** -/
theorem isFunctionField_ofOverlap :
    TwoChartCurve.IsFunctionField (FunctionField.ofOverlap C) := by
  have := CurveBridge.isIntegral X.hom
  have := C.nonempty_inf
  let _ : Algebra Γ(X.left, C.U₀ ⊓ C.U₁) X.left.functionField :=
    (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom.toAlgebra
  have h : IsFractionRing Γ(X.left, C.U₀ ⊓ C.U₁) X.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.left (C.U₀ ⊓ C.U₁)
      (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
  refine ⟨(X.left.germToFunctionField_injective (C.U₀ ⊓ C.U₁)).comp
    (Algebra.TensorProduct.lid k C.toTwoChartCurve.A).injective, fun z ↦ ?_⟩
  obtain ⟨a, b, -, h'⟩ := IsFractionRing.div_surjective Γ(X.left, C.U₀ ⊓ C.U₁)
    (K := X.left.functionField) z
  have hi (a : Γ(X.left, C.U₀ ⊓ C.U₁)) : FunctionField.ofOverlap C ((1 : k) ⊗ₜ a) =
      X.left.germToFunctionField (C.U₀ ⊓ C.U₁) a :=
    congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
      (one_smul k (show C.toTwoChartCurve.A from a))
  exact ⟨1 ⊗ₜ a, 1 ⊗ₜ b, by rw [hi, hi]; exact h'.symm⟩

/-- The coordinate as a rational function. -/
theorem ofOverlap_coord [AlgebraicGeometry.IsIntegral X.left] [Nonempty C.U₀] :
    FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) =
      X.left.germToFunctionField C.U₀ C.t := by
  have := C.nonempty_inf
  refine (congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
    (one_smul k (_ : C.toTwoChartCurve.A))).trans ?_
  exact X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ C.t

/-- The inverse of the coordinate as a rational function. -/
theorem inv_ofOverlap_coord [AlgebraicGeometry.IsIntegral X.left] [Nonempty C.U₁] :
    (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ =
      X.left.germToFunctionField C.U₁ C.s := by
  have := C.nonempty_inf
  refine inv_eq_of_mul_eq_one_left ((congrArg (· * _) ?_).trans
    ((map_mul (FunctionField.ofOverlap C) ↑(C.toTwoChartCurve.coord k)⁻¹ _).symm.trans
      ((congrArg (FunctionField.ofOverlap C) (Units.inv_mul _)).trans (map_one _))))
  refine Eq.symm ((congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
    (one_smul k (_ : C.toTwoChartCurve.A))).trans ?_)
  exact X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ C.s

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

/-- A function on an open set is regular at the points of this set. -/
theorem germToFunctionField_mem_ring [AlgebraicGeometry.IsIntegral X.left] {U : X.left.Opens}
    [Nonempty U] (a : Γ(X.left, U)) (hx : ratPointImage x ∈ U) :
    (show FunctionField X from X.left.germToFunctionField U a) ∈ (FunctionField.place x).ring :=
  ⟨X.left.presheaf.germ U (ratPointImage x) hx a, TopCat.Presheaf.germ_stalkSpecializes_apply
    X.left.presheaf hx (genericPoint_specializes (ratPointImage x)) a⟩

/-- A function is invertible at a point if the inverse rational function is regular there. -/
theorem mem_basicOpen_of_inv_mem_ring [AlgebraicGeometry.IsIntegral X.left] {U : X.left.Opens}
    [Nonempty U] {a : Γ(X.left, U)} (hx : ratPointImage x ∈ U) {z : FunctionField X} (hz : z ≠ 0)
    (ha : z⁻¹ = X.left.germToFunctionField U a) (h : z ∈ (FunctionField.place x).ring) :
    ratPointImage x ∈ X.left.basicOpen a := by
  refine (mem_basicOpen_iff_ord X.hom a ⟨_, isClosed_singleton_ratPointImage x⟩ hx).2 ?_
  have h' := germToFunctionField_mem_ring a hx
  rw [← ha] at h' ⊢
  refine ⟨inv_ne_zero hz, le_antisymm ?_ ((mem_ring_iff _ (inv_ne_zero hz)).1 h')⟩
  exact (ord_inv (FunctionField.place x) z).trans_le (neg_nonpos.2 ((mem_ring_iff _ hz).1 h))

variable (x)

/-- **The charts** consist of the points where the coordinate or its inverse is regular. -/
theorem coord_mem_ring_iff :
    (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ (FunctionField.place x).ring ↔
      ratPointImage x ∈ C.U₀) ∧
    ((FunctionField.ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ ∈ (FunctionField.place x).ring ↔
      ratPointImage x ∈ C.U₁) := by
  have := CurveBridge.isIntegral X.hom
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  have h0 : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ≠ 0 :=
    ((C.toTwoChartCurve.coord k).isUnit.map (FunctionField.ofOverlap C)).ne_zero
  have hx := Opens.mem_sup.1 (C.sup_eq_top.ge (Opens.mem_top (ratPointImage x)))
  refine ⟨⟨fun h ↦ hx.elim id fun hx ↦ ?_, fun h ↦ ofOverlap_coord C ▸
    germToFunctionField_mem_ring C.t h⟩, fun h ↦ hx.elim (fun hx ↦ ?_) id, fun h ↦
      inv_ofOverlap_coord C ▸ germToFunctionField_mem_ring C.s h⟩
  · exact (C.basicOpen_s ▸ mem_basicOpen_of_inv_mem_ring hx h0 (inv_ofOverlap_coord C) h :
      ratPointImage x ∈ C.U₀ ⊓ C.U₁).1
  · exact (C.basicOpen_t ▸ mem_basicOpen_of_inv_mem_ring hx (inv_ne_zero h0)
      ((inv_inv _).trans (ofOverlap_coord C)) h : ratPointImage x ∈ C.U₀ ⊓ C.U₁).2

end SatakeTheory.MainEquivalence
