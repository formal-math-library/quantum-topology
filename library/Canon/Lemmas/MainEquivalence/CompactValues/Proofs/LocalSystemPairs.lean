import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# Pairs of local systems

Pairs of local systems are local systems with values in a product.  The diagonal of the local
systems is the pair of a local system with itself.

## Main results

* `SatakeTheory.MainEquivalence.exists_localSystemsPair`: pairs of families of local systems.
* `SatakeTheory.MainEquivalence.diagonal_fst`: the diagonal.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- **Pairs of local systems** are local systems with values in the product. -/
theorem exists_localSystemsPair (X : Over (Spec (CommRingCat.of k))) {T Z Z' : Prestack k}
    (a : T ⟶ localSystems X Z) (b : T ⟶ localSystems X Z') :
    ∃ w : T ⟶ localSystems X (Prestack.prod Z Z'),
      w ≫ localSystemsMap X (Prestack.prod.fst Z Z') = a ∧
        w ≫ localSystemsMap X (Prestack.prod.snd Z Z') = b := by
  have h := LanglandsTheory.lift_localSystemsMap X (Prestack.prod.fst Z Z') (Prestack.prod.snd Z Z')
  rw [show Prestack.prod.lift (Prestack.prod.fst Z Z') (Prestack.prod.snd Z Z') = 𝟙 _ from
    Prestack.prod.hom_ext ((Prestack.prod.lift_fst _ _).trans (Category.id_comp _).symm)
      ((Prestack.prod.lift_snd _ _).trans (Category.id_comp _).symm), localSystemsMap_id,
    Category.id_comp] at h
  refine ⟨Prestack.prod.lift a b ≫ (localSystemsProdIso X Z Z').inv, ?_, ?_⟩
  · rw [Category.assoc, ← Prestack.prod.lift_fst (localSystemsMap X (Prestack.prod.fst Z Z'))
      (localSystemsMap X (Prestack.prod.snd Z Z')), h, Iso.inv_hom_id_assoc, Prestack.prod.lift_fst]
  · rw [Category.assoc, ← Prestack.prod.lift_snd (localSystemsMap X (Prestack.prod.fst Z Z'))
      (localSystemsMap X (Prestack.prod.snd Z Z')), h, Iso.inv_hom_id_assoc, Prestack.prod.lift_snd]

variable {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- The first local system of a pair on the diagonal. -/
theorem diagonal_fst : localSystemsMap X (Prestack.prod.lift (𝟙 Z) (𝟙 Z)) ≫
    localSystemsMap X (Prestack.prod.fst Z Z) = 𝟙 _ := by
  rw [← localSystemsMap_comp, Prestack.prod.lift_fst, localSystemsMap_id]

/-- The second local system of a pair on the diagonal. -/
theorem diagonal_snd : localSystemsMap X (Prestack.prod.lift (𝟙 Z) (𝟙 Z)) ≫
    localSystemsMap X (Prestack.prod.snd Z Z) = 𝟙 _ := by
  rw [← localSystemsMap_comp, Prestack.prod.lift_snd, localSystemsMap_id]

end SatakeTheory.MainEquivalence
