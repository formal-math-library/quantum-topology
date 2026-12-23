import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.PieceCovectors

/-!
# Crystals that live on a closed subscheme

Crystals on a scheme that live on a closed subscheme are the crystals on this subscheme, also if an
algebra acts on them.

## Main results

* `SatakeTheory.MainEquivalence.bijective_schemeInverse_map`: maps between them.
* `SatakeTheory.MainEquivalence.exists_iso_of_schemeInverse`: isomorphisms between them.
* `SatakeTheory.MainEquivalence.exists_closedExtension`: extension by zero.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsTheory SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {V C : Over (Spec (CommRingCat.of k))} (i : V ⟶ C)
  [IsClosedImmersion i.left] (hC : IsSeparatedFiniteType C) {A : Type u} [CommRing A] [Algebra k A]

include hC

/-- **Maps out of a crystal that lives on a closed subscheme** are seen there. -/
theorem bijective_schemeInverse_map {M : SchemeCrystals C}
    (hM : vanishesOff C (Set.range i.left) M) (N : SchemeCrystals C) :
    Function.Bijective ((schemeInverse i).map : (M ⟶ N) → _) :=
  (funext fun _ => Category.id_comp _ : (fun φ : M ⟶ N => 𝟙 _ ≫ (schemeInverse i).map φ) = _) ▸
    isUniversalArrowTo_id_schemeInverse i hC (𝟙 V.left) i.left (.of_vert_isIso_mono ⟨by simp⟩) M hM
      N

/-- **Isomorphisms of crystals that live on a closed subscheme** come from there, compatibly with
the actions of an algebra. -/
theorem exists_iso_of_schemeInverse {M N : SchemeCrystals C} {α : A →ₐ[k] End M} {β : A →ₐ[k] End N}
    (hM : vanishesOff C (Set.range i.left) M) (hN : vanishesOff C (Set.range i.left) N)
    (e : (schemeInverse i).obj M ≅ (schemeInverse i).obj N)
    (he : ∀ a, (schemeInverse i).map (α a) ≫ e.hom = e.hom ≫ (schemeInverse i).map (β a)) :
    ∃ e' : M ≅ N, ∀ a, α a ≫ e'.hom = e'.hom ≫ β a := by
  have hi (N') := bijective_schemeInverse_map i hC hM N'
  obtain ⟨f, hf⟩ := (hi N).2 e.hom
  obtain ⟨g, hg⟩ := (bijective_schemeInverse_map i hC hN M).2 e.inv
  refine ⟨⟨f, g, (hi M).1 (by simp [hf, hg]),
    (bijective_schemeInverse_map i hC hN N).1 (by simp [hf, hg])⟩, fun a => (hi N).1 ?_⟩
  exact ((schemeInverse i).map_comp _ _).trans ((hf ▸ he a).trans
    ((schemeInverse i).map_comp _ _).symm)

/-- **Extensions by zero** of crystals on a closed subscheme, with the action of an algebra. -/
theorem exists_closedExtension {M : SchemeCrystals V} (α : A →ₐ[k] End M) :
    ∃ (N : SchemeCrystals C) (β : A →ₐ[k] End N) (e : M ≅ (schemeInverse i).obj N),
      (∀ a, α a ≫ e.hom = e.hom ≫ (schemeInverse i).map (β a)) ∧
        vanishesOff C (Set.range i.left) N ∧ (schemeInverse i).IsUniversalArrowTo e.hom := by
  obtain ⟨N, η, hη⟩ := exists_schemeImage i hC M
  obtain ⟨β, hβ⟩ := hη.exists_algHom α
  have : IsIso η := isIso_schemeImage i hC hη
  have h := vanishesOff_schemeImage i hC hη isOpen_univ.isLocallyClosed (vanishesOff_univ M)
  exact ⟨N, β, asIso η, hβ, Set.image_univ ▸ h, hη⟩

end SatakeTheory.MainEquivalence

end
