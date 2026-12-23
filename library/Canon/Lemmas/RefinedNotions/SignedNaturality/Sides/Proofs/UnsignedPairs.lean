/-
The pairs of handlebodies of the sides of a based manifold, with the trivial class of signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SignedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.HighLoops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.PairSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.SimpleLoops.Proofs.SimpleLoops

/-!
# Pairs of the sides with trivial signs

A functor of steps read in a theory of bends of pairs of handlebodies gives a pair for every side.
With the trivial class of signs these pairs are natural for diffeomorphisms and for bends.  So every
theory of bends of pairs with signs has a functor of steps on the sides of the same manifold, and if
towers agree in the theory all loops of its steps are trivial.

## Main definitions

* `RefinedNotions.SignedNaturality.SignedPair.ofBodyPair`: a pair with the trivial class of signs.
* `RefinedNotions.SignedNaturality.unsignedPairs`: the pairs of the sides.

## Main results

* `RefinedNotions.SignedNaturality.SidePairs.isSimpleOff`: all loops of steps are trivial.
-/

open CategoryTheory Set Canon FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff

universe u v u' v'

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {F F' : BasedSurface}

namespace SignedPair

/-- A pair of handlebodies with the trivial class of signs. -/
def ofBodyPair (P : BodyPair F) : SignedPair F := ⟨P, signLabel P.lower P.upper 0, 0, rfl⟩

/-- Diffeomorphisms keep the trivial class. -/
theorem move_ofBodyPair (g : Diffeo F F') (P : BodyPair F) :
    (ofBodyPair P).move g = ofBodyPair (P.move g) :=
  SignedPair.ext rfl ((congrArg (fun κ => g.label (signLabel P.lower P.upper κ))
    (map_zero _).symm).trans (label_signLabel g _ _ 0))

/-- Bends keep the trivial class. -/
theorem bend_ofBodyPair (K : Cut F) (e : K.Dual) (P : BodyPair K.base) :
    (ofBodyPair P).bend K e = ofBodyPair (P.bend K e) :=
  SignedPair.ext rfl (cutLabel_signLabel_dual ⟨1, 1, rfl, rfl, fun _ _ => rfl⟩)

end SignedPair

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {D : Type u'} [Category.{v'} D]

/-- **The pairs of the sides**, with the trivial class of signs. -/
def unsignedPairs {M : ModelTheory bodyPairs C} (R : SideReading S M.toBendTheory)
    (N : ModelTheory signedPairs D) : SidePairs R N.toBendTheory where
  pair V := .ofBodyPair (R.pair V)
  lower_pair _ := rfl
  upper_pair _ := rfl
  move_pair d hd h g hg := (SignedPair.move_ofBodyPair g _).trans
    (congrArg SignedPair.ofBodyPair (R.move_pair d hd h g hg))
  exists_bend hψ hw := by
    obtain ⟨φ, hφ⟩ := S.exists_isBend hψ hw
    obtain ⟨K, e, h, hP, hK, he, hh, -⟩ := R.exists_bend hψ hw hφ
    exact ⟨K, e, h, ⟨hK, he, hh⟩, (congrArg (SignedPair.bend K e)
      (SignedPair.move_ofBodyPair h _)).trans ((SignedPair.bend_ofBodyPair K e _).trans
        (congrArg SignedPair.ofBodyPair hP))⟩

/-- **All loops of steps are trivial** when towers agree in the theory of the pairs. -/
theorem SidePairs.isSimpleOff {T : BendTheory C} {R : SideReading S T} {B : BendTheory D}
    (P : SidePairs R B) (hB : B.TowersAgree) (Q : BasedSide X → Prop) (K : Set X.carrier)
    (U : BasedSide X) : P.steps.IsSimpleOff Q K U :=
  isSimpleOff_of_parallels (isSimpleOffParallels P.reading hB P.isNatural) P.isLocal P.isNatural
    Q K U

end RefinedNotions.SignedNaturality
