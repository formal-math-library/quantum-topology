import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Mathlib.RingTheory.Idempotents

/-!
# Points whose identifications under a morphism lift on clopen parts

Let `T` be a morphism of prestacks in groupoids and `c` a point of its source.  The identifications
of the image of `c` with images of points over reduced algebras may lift to morphisms out of `c` on
some clopen parts of the algebra, and nowhere on the others.  Chains of modifications of bundles for
a torus have this property for passage to the last bundle.

## Main definitions

* `SatakeTheory.Tori.HasClopenLifts T c`
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}

/-- Morphisms from the image of `c` to images of points over reduced algebras lift to morphisms out
of `c` on some parts of a finite decomposition into clopens, and nowhere on the others. -/
def HasClopenLifts (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (c : W.obj) : Prop :=
  ∀ (w : W.obj) (m : T.obj c ⟶ T.obj w), IsReduced (W.p.obj w) →
    ∃ (n : ℕ) (e : Fin n → W.p.obj w), CompleteOrthogonalIdempotents e ∧
      ∀ (i : Fin n) (b : W.obj) (φ : w ⟶ b), IsReduced (W.p.obj b) → (W.p.map φ).hom (e i) = 1 →
        (∃ g : c ⟶ b, T.map g = m ≫ T.map φ) ∨
          ∀ (b' : W.obj) (ψ : b ⟶ b'), IsReduced (W.p.obj b') → Nontrivial (W.p.obj b') →
            ∀ g : c ⟶ b', T.map g ≠ m ≫ T.map φ ≫ T.map ψ

end SatakeTheory.Tori
