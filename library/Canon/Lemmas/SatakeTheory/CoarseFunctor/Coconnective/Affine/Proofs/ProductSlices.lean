import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.HeckeAt

/-!
# Slices at constant points

A map of prestacks in groupoids to a product has slices at pairs of points.  When the second point
comes from one over the ground ring, they are the slices of the first component on the slice of the
second.  So the slices of the Hecke stack at constant points are those of all chains with roots.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.constantMap`: constant points come from the ground field.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (sliceTotal)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Constant points come from the ground field. -/
def constantMap {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    {x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)} {t : (pointsStack X ι).obj}
    (ht : ∀ i, t.2 i = groundTuple x t.1 i) : groundPoint x ⟶ t :=
  ⟨CommAlgCat.ofHom (Algebra.ofId k t.1), funext fun i => (ht i).symm⟩

variable {k : Type u} [CommRing k] {W A B : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ A.toBasedCategory) (T : W.toBasedCategory ⥤ᵇ B.toBasedCategory)
  {t : (A.prod B).obj} {x : B.obj} (u : x ⟶ t.snd)

variable (hx : ∀ R, Subsingleton (B.p.obj x ⟶ R))

end SatakeTheory.CoarseFunctor

end
