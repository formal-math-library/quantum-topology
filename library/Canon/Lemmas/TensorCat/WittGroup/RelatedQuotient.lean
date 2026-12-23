/-
The quotient of non-degenerate braided fusion categories by the Witt relation.
-/
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup

/-!
# The quotient by the Witt relation

The relation `C ⊠ D^rev ≅ Z(A)` on non-degenerate braided fusion categories is an equivalence
relation, compatible with Deligne products and coarser than braided equivalence.

* `TensorCat.NondegenerateBraidedFusionCat.equivalence_isWittRelated`;
* `TensorCat.NondegenerateBraidedFusionCat.IsProduct.isWittRelated`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C C' D D' P Q : NondegenerateBraidedFusionCat.{v, v} k}

/-- The Witt relation is an equivalence relation. -/
theorem equivalence_isWittRelated :
    Equivalence fun C D : NondegenerateBraidedFusionCat.{v, v} k =>
      IsWittRelated k C.Obj D.Obj where
  refl _ := wittClass_eq_iff_isWittRelated.1 rfl
  symm h := wittClass_eq_iff_isWittRelated.1 (wittClass_eq_iff_isWittRelated.2 h).symm
  trans h h' := wittClass_eq_iff_isWittRelated.1
    ((wittClass_eq_iff_isWittRelated.2 h).trans (wittClass_eq_iff_isWittRelated.2 h'))

/-- Braided equivalent categories are related. -/
theorem isWittRelated_of_isBraidedEquivalent (h : IsBraidedEquivalent k C.Obj D.Obj) :
    IsWittRelated k C.Obj D.Obj :=
  wittClass_eq_iff_isWittRelated.1 (wittClass_eq_of_isBraidedEquivalent h)

/-- Products of related categories are related. -/
theorem IsProduct.isWittRelated (h : IsProduct C D P) (h' : IsProduct C' D' Q)
    (hC : IsWittRelated k C.Obj C'.Obj) (hD : IsWittRelated k D.Obj D'.Obj) :
    IsWittRelated k P.Obj Q.Obj := by
  rw [← wittClass_eq_iff_isWittRelated] at hC hD ⊢
  rw [wittClass_eq_mul h, wittClass_eq_mul h', hC, hD]

/-- A Deligne product of two non-degenerate braided fusion categories is one. -/
theorem isFusion_and_hasTrivialMugerCenter_of_isDeligneProduct {P : Type u} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    {T : C.Obj × D.Obj ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    IsFusion k P ∧ HasTrivialMugerCenter P := by
  have hP : IsFusion k P := hT.isFusion
  refine ⟨hP, ?_⟩
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := exists_braided_pair_of_isDeligneProduct k hT hb
  exact (isDeligneProduct_of_FPdimCat_eq_mul k i j (hasTrivialMugerCenter_obj C)
    (hasTrivialMugerCenter_obj D) hij hd).2.2

end NondegenerateBraidedFusionCat

end TensorCat
