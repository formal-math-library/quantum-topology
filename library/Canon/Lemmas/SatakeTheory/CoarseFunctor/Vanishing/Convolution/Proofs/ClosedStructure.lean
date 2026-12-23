import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Internal homomorphisms in compactly generated categories

A monoidal triangulated category with compact generators is closed if tensor products are exact and
preserve coproducts.  Internal homomorphisms are then exact.  Those out of an object preserve
coproducts if the products of this object with the generators are compact.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.closedOfCompactGenerators`: internal homomorphisms exist.
* `SatakeTheory.CoarseFunctor.exists_isTriangulated_ihom`: they are exact.
* `SatakeTheory.CoarseFunctor.preservesCoproducts_ihom`: they preserve coproducts.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [∀ M : D, (tensorLeft M).CommShift ℤ] [∀ M : D, (tensorLeft M).IsTriangulated]

/-- **Internal homomorphisms are exact.** -/
theorem exists_isTriangulated_ihom [MonoidalClosed D] (A : D) :
    ∃ _ : (ihom A).CommShift ℤ, (ihom A).IsTriangulated := by
  let adj := ihom.adjunction A
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨inferInstance, adj.isTriangulated_rightAdjoint⟩

variable [HasCoproducts.{w} D] {ι : Type w} {G : ι → D}
  (hG : ∀ i, factorsFiniteSums.{w} D (G i))
  (hdet : ∀ Z : D, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)

include hG hdet

/-- **Internal homomorphisms exist** if there are compact generators. -/
@[reducible] def closedOfCompactGenerators [CategoryTheory.IsTriangulated D] [LocallySmall.{w} D]
    [∀ (M : D) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft M)] :
    MonoidalClosed D where
  closed M :=
    have := isLeftAdjoint_of_compact_generators (F := tensorLeft M) G hG hdet
    ⟨(tensorLeft M).rightAdjoint, Adjunction.ofIsLeftAdjoint _⟩

/-- Internal homomorphisms out of an object preserve coproducts if the products of this object with
the generators are compact. -/
theorem preservesCoproducts_ihom [MonoidalClosed D] (A : D)
    (hA : ∀ i, factorsFiniteSums.{w} D (A ⊗ G i)) (J : Type w) :
    PreservesColimitsOfShape (Discrete J) (ihom A) := by
  have : (ihom A).Additive := (ihom.adjunction A).right_adjoint_additive
  refine preservesCoproducts_of_compact.{w} (ihom.adjunction A) (fun p : ι × ℤ => (G p.1)⟦p.2⟧)
    (fun p n => ⟨⟨p.1, p.2 + n⟩, ⟨(shiftFunctorAdd _ p.2 n).app (G p.1)⟩⟩)
    (fun Z hZ => hdet Z fun i n => hZ ⟨i, n⟩)
    (fun p => ObjectProperty.le_shift _ p.2 _ (hG p.1)) (fun p => ?_) J
  exact (factorsFiniteSums.{w} D).prop_of_iso (((tensorLeft A).commShiftIso p.2).app (G p.1)).symm
    (ObjectProperty.le_shift _ p.2 _ (hA p.1))

end SatakeTheory.CoarseFunctor

end
