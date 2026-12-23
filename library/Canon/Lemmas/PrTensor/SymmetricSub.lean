/-
A proper sub-4-category of the Morita 4-category of braided tensor categories: the symmetric
ones.
-/
import Canon.Lemmas.PrTensor.ProductSymmetric
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.PrTensor.Presentation

/-!
# A proper sub-4-category

The symmetric braided tensor categories, with all cells between them, form a sub-4-category of
`BrTens`. The representations of the Klein four-group with the twisted braiding are not an object
of it, so neither their identity 1-morphism nor the identities of that belong to it.

## Main results

* `PrTensorLemmas.exists_subBrTens_not_klein`: a sub-4-category without the identity cells of
  `PrTensorLemmas.kleinBrTensCat`.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

/-- Some sub-4-category has neither the twisted representations of the Klein four-group as an
object nor any 1-, 2- or 3-morphism with them as source. -/
theorem exists_subBrTens_not_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ∃ S : SubBrTens k, ¬ S.obj (kleinBrTensCat k) ∧
      (∀ {B : BrTensCat k} (C : CentralAlg (kleinBrTensCat k) B), ¬ S.one C) ∧
      (∀ {B : BrTensCat k} {C D : CentralAlg (kleinBrTensCat k) B} (M : CenteredBimod C D),
        ¬ S.two M) ∧
      ∀ {B : BrTensCat k} {C D : CentralAlg (kleinBrTensCat k) B} {M N : CenteredBimod C D}
        (f : M ⟶ N), ¬ S.three f := by
  let P : BrTensCat k → Prop := fun X =>
    ∀ x y : X.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)
  have hp : ∀ {X Y Z : BrTensCat k}, BrTensCat.Product X Y Z → P X → P Y → P Z :=
    fun T hX hY => symmetric_of_product T hX hY
  have hn : ¬ P (kleinBrTensCat k) := fun h => kleinBraiding_not_symmetric k (h _ _)
  refine ⟨{ obj := P
            one := fun {A B} _ => P A ∧ P B
            two := fun {A B} _ _ _ => P A ∧ P B
            three := fun {A B} _ _ _ _ _ => P A ∧ P B
            obj_source := fun h => h.1
            obj_target := fun h => h.2
            one_source := fun h => h
            one_target := fun h => h
            two_source := fun h => h
            two_target := fun h => h
            obj_vect := fun (x y : ModuleCat.{u} k) => SymmetricCategory.symmetry x y
            obj_product := fun T hX hY => hp T hX hY
            one_regular := fun hX => ⟨hX, hX⟩
            one_composite := fun _ hC hD => ⟨hC.1, hD.2⟩
            one_product := fun {_ _ _ _ _ _ _ _ PX PY _} _ hC hC' =>
              ⟨hp PX hC.1 hC'.1, hp PY hC.2 hC'.2⟩
            two_regular := fun hC => hC
            two_composite := fun _ hM _ => hM
            two_hcomposite := fun _ hM hN => ⟨hM.1, hN.2⟩
            two_product := fun {_ _ _ _ _ _ _ _ _ _ _ _ PX PY _ _ _ _ _} _ hM hM' =>
              ⟨hp PX hM.1 hM'.1, hp PY hM.2 hM'.2⟩
            three_id := fun hM => hM
            three_comp := fun hf _ => hf
            three_induced := fun _ _ => fun _ hf _ => hf
            three_hinduced := fun _ _ => fun _ hf hg => ⟨hf.1, hg.2⟩
            three_product := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ PX PY _ _ _ _ _ _} _ _ =>
              fun _ hf hf' => ⟨hp PX hf.1 hf'.1, hp PY hf.2 hf'.2⟩ },
    hn, fun _ h => hn h.1, fun _ h => hn h.1, fun _ h => hn h.1⟩

end PrTensorLemmas
