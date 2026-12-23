import Canon.Lemmas.MainEquivalence.Levels.RootLifting
import Canon.Lemmas.MainEquivalence.Levels.VersalGlueings
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Relative lifting for square roots over a bundle changed by a loop

If a bundle that a loop makes of a family with sections on the disc is versal relative to an algebra
of functions, so are the points of the gerbe of square roots over it.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.hasRelativeLifting_point`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  Opposite

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {C : DiscCover X} {P : OffPoint (hopfGroup k H) C} {A B : CommAlgCat.{u} k} {f : P.algebra ⟶ A}
  {g : C.meet.obj (op A) ⟶ hopfGroup k H}

/-- **Points over a bundle changed by a loop** are versal relative to an algebra of functions when
the bundle is. -/
theorem RegluedRoot.hasRelativeLifting_point (h2 : IsUnit (2 : k)) (c : RegluedRoot L P f g)
    {r : B ⟶ A} (h : ClassicalPrestack.HasRelativeLifting (W := bunStack X (hopfGroup k H))
      (w := c.glueing.toBun) r) :
    ClassicalPrestack.HasRelativeLifting (W := squareRootGerbe L) (w := c.point)
      (r ≫ c.hom.map) :=
  have : IsIso ((bunStack X (hopfGroup k H)).p.map c.hom) := c.isIso
  (h.of_hom c.hom).squareRootGerbe h2

end SatakeTheory.MainEquivalence

end
