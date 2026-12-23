import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.DerivedGeometry.SmoothVarieties

/-!
# Subvarieties that are a product near a smaller one

A subvariety `C` of a smooth scheme is transversal to a smaller one `C'` when near each point of the
closure of `C'` the scheme is a product of an affine space and a smooth scheme `V` in which `C'`
lies, and `C` is the product of the affine space and `C'`.

## Main definition

* `MainEquivalence.IsTransversalPair`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] (Y : (smoothSeparatedFiniteType k).FullSubcategory)

/-- Near each point of the closure of `C'` there is a smooth map `f` to a closed subscheme of
codimension `a`, the identity on it, such that `C'` lies in this subscheme and `C` is the preimage
of `C'`. -/
def IsTransversalPair (C C' : Set Y.obj.left) (a : ℕ) : Prop :=
  ∀ z ∈ closure C', ∃ (U V : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y)
    (f : U ⟶ V) (s : V ⟶ U), IsOpenImmersion j.hom.left ∧ Smooth f.hom.left ∧
      IsClosedImmersion s.hom.left ∧ s ≫ f = 𝟙 V ∧ z ∈ Set.range j.hom.left ∧
      (∀ p : ℕ × ℕ, dimensionPairLocus s.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -a) ∧
      (∀ u, j.hom.left u ∈ C ↔ j.hom.left (s.hom.left (f.hom.left u)) ∈ C') ∧
      ∀ u, j.hom.left u ∈ C' → u ∈ Set.range s.hom.left

end MainEquivalence
