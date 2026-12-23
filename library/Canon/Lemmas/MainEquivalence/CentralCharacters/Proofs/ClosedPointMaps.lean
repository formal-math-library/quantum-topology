import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints

/-!
# Maps between local systems over the ground field

## Main results

* `SatakeTheory.MainEquivalence.isIso_of_isClosedPoint`: they are isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **Maps between local systems over the ground field are isomorphisms.** -/
theorem isIso_of_isClosedPoint (hA : IsClosedPoint A) (hB : IsClosedPoint B) (m : A ⟶ B) :
    IsIso m := by
  let g := (LocalSystemPoint.toAlgebra X ((Spec (.of H)).asOver (Spec (.of k)))).map m
  have h : g.hom ∘ algebraMap k A.toBunPoint.algebra = algebraMap k B.toBunPoint.algebra :=
    funext fun a => g.hom.commutes a
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).2
    ((Function.Bijective.of_comp_iff _ hA).1 (h ▸ hB : Function.Bijective (g.hom ∘ _)))
  obtain ⟨χ, ⟨hχ, e⟩, -⟩ := LocalSystemPoint.existsUnique_factor m (𝟙 A) (inv g)
    ((IsIso.hom_inv_id g).trans (CategoryTheory.Functor.map_id _ _).symm)
  refine ⟨χ, e, (LocalSystemPoint.existsUnique_factor m m (𝟙 _) (Category.comp_id _)).unique
    ⟨?_, ?_⟩ ⟨CategoryTheory.Functor.map_id _ _, Category.comp_id _⟩⟩
  · rw [Functor.map_comp, hχ]
    exact IsIso.inv_hom_id g
  · rw [reassoc_of% e]

/-- Maps between local systems over the ground field can be reversed. -/
theorem nonempty_hom_symm (hA : IsClosedPoint A) (hB : IsClosedPoint B) (m : A ⟶ B) :
    Nonempty (B ⟶ A) :=
  have := isIso_of_isClosedPoint hA hB m
  ⟨inv m⟩

end SatakeTheory.MainEquivalence

end
