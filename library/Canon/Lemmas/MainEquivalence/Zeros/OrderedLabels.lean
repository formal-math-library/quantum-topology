import Canon.Lemmas.MainEquivalence.Zeros.OrderedCovers

/-!
# Labels of the zeros of a section and the scheme of ordered zeros

Let the scheme of ordered zeros of a section over an affine scheme be that of an algebra. The zeros
of the section over another algebra have labels in exactly one way for each map of these algebras.

## Main result

* `MainEquivalence.SectionOfLine.IsOrderedZeros.existsUnique_affineMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry
open SatakeTheory.MainEquivalence

namespace MainEquivalence.SectionOfLine

variable {k : Type u} [CommRing k] {X T : Over (Spec (CommRingCat.of k))} {ι : Type*} [Fintype ι]
  {S A : CommAlgCat.{u} k} {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine L} {p : T ⟶ (algSpec (.of k)).obj (op S)} {y : ι → (T ⟶ X)}
  {a : Equiv.Perm ι → (T ⟶ T)}

/-- **Labels of the zeros** over an algebra are maps to the algebra of ordered zeros. -/
theorem IsOrderedZeros.existsUnique_affineMap (h : s.IsOrderedZeros p y a)
    (e : (algSpec (.of k)).obj (op A) ≅ T)
    {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (he : e.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op) {R : CommAlgCat.{u} k} {f : S ⟶ R}
    {x : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
    (hx : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros x) :
    ∃! g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory,
      affineMap (g.comp φ) = f ∧
        ∀ i, (algSpec (.of k)).map (affineMap g).op ≫ e.hom ≫ y i = x i := by
  have : (algSpec (.of k)).Faithful := algSpec.instFaithful
  obtain ⟨m, ⟨hm, hm'⟩, hu⟩ := h.existsUnique _ x hx
  have key (g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory) :
      (algSpec (.of k)).map (affineMap (g.comp φ)).op =
        ((algSpec (.of k)).map (affineMap g).op ≫ e.hom) ≫ p := by
    rw [affineMap_comp, op_comp, Functor.map_comp, Category.assoc, he]
  obtain ⟨g, hg⟩ := exists_algSpec_map_eq (m ≫ e.inv)
  refine ⟨g, ⟨Quiver.Hom.op_inj ((algSpec (.of k)).map_injective ?_), fun i => ?_⟩, ?_⟩
  · rw [key, hg, Category.assoc, Category.assoc, e.inv_hom_id_assoc, hm]
  · rw [hg, Category.assoc, e.inv_hom_id_assoc, hm']
  · rintro g' ⟨h₁, h₂⟩
    refine eq_of_algSpec_map_eq ?_
    rw [hg, ← hu ((algSpec (.of k)).map (affineMap g').op ≫ e.hom) ⟨by rw [← key, h₁], fun i => by
      rw [Category.assoc, h₂]⟩, Category.assoc, e.hom_inv_id, Category.comp_id]

end MainEquivalence.SectionOfLine

end
