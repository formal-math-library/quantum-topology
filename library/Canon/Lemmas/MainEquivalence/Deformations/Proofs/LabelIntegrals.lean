import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators

/-!
# The first of several points

Local systems with `m + 2` points of a curve lie over those with the last `m + 1` points, and over
those with the first one.  Maps over the first point give maps over all of them.

## Main definitions

* `SatakeTheory.MainEquivalence.firstLabel`, `SatakeTheory.MainEquivalence.laterLabels`
* `SatakeTheory.MainEquivalence.atFirstLabel`: maps over the first point, seen over all points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (m : ℕ)

/-- The first point. -/
abbrev firstLabel : localSystemsWithTuples X W (Labels.{u} (m + 1)) ⟶
    localSystemsWithTuples X W PUnit :=
  tupleChange X W fun _ => ⟨0⟩

/-- The other points. -/
abbrev laterLabels : localSystemsWithTuples X W (Labels.{u} (m + 1)) ⟶
    localSystemsWithTuples X W (Labels.{u} m) :=
  tupleChange X W fun i => ⟨i.down.succ⟩

variable {X W}

/-- A map over one point to the inverse image of a sheaf on local systems, over all points. -/
def atFirstLabel {A : sheafColours (localSystemsWithTuples X W PUnit)}
    {B : sheafColours (localSystems X W)}
    (f : A ⟶ (colourPullback (forgetTuple X W PUnit)).obj B) :
    (colourPullback (firstLabel X W m)).obj A ⟶
      (colourPullback (laterLabels X W m)).obj
        ((colourPullback (forgetTuple X W (Labels m))).obj B) :=
  (colourPullback (firstLabel X W m)).map f ≫
    eqToHom ((colourPullback_obj_comp (tupleChange_forgetTuple X W _) B).trans
      (colourPullback_obj_comp (tupleChange_forgetTuple X W _) B).symm)

end SatakeTheory.MainEquivalence
