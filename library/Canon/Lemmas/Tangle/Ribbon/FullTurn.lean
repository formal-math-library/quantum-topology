/-
The straight ribbon with one full turn is the twist of the category of framed tangles.
-/
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Tangle.FramedElementary
import Canon.Tangle.FramedRibbon

/-!
# The straight ribbon with one full turn

* `FramedTangleB.isClassOf_twist_iff_fullTwist`: the twist of the generating object of the category
  of framed tangles is the class of the straight ribbon with one full turn.
* `FramedTangleB.fixedEndIsotopic_fullTwist_iff_turns`: which framings of the straight strand are
  isotopic to this ribbon.
-/

namespace FramedTangleB

open TangleB

/-- The twist of the generating object of the category of framed tangles is the class of the
straight ribbon with one full turn. -/
theorem isClassOf_twist_fullTwist :
    FramedHom.IsClassOf (FT.twist.hom.app (FT.of [true])) fullTwist :=
  ⟨FramedHom.twist_hasEnds 1, FT.twistHom_singleton true⟩

/-- **The straight ribbon with one full turn is the twist of the category of framed tangles.** The
members with one arc of the twist of the generating object are the framed tangles that are isotopic
to `FramedTangleB.fullTwist`. -/
theorem isClassOf_twist_iff_fullTwist {T : FramedTangleB 1 0} :
    FramedHom.IsClassOf (FT.twist.hom.app (FT.of [true])) T ↔ fullTwist.FreeEndIsotopic T :=
  ⟨isClassOf_twist_fullTwist.freeEndIsotopic, isClassOf_twist_fullTwist.of_freeEndIsotopic⟩

/-- A framing of the straight strand directed downwards is isotopic to `FramedTangleB.fullTwist`
exactly when it makes one full turn, counted by the framing number. -/
theorem fixedEndIsotopic_fullTwist_iff_turns {T : FramedTangleB 1 0}
    (hT : T.toTangleB = TangleB.strands [true]) :
    T.FixedEndIsotopic fullTwist ↔ T.framingNumber 0 = 1 := by
  have h1 : fullTwist.framingNumber 0 = 1 := (FramedHom.framingNumber_twist 1).trans Int.cast_one
  refine ⟨fun h => ?_, fun h => fixedEndIsotopic_of_framingNumber_eq hT (fun j => j.elim0)
    fun i => by rw [Subsingleton.elim i 0, h, h1]⟩
  exact (isClassOf_twist_fullTwist.framingNumber_eq
    (isClassOf_twist_iff_fullTwist.2 h.symm.isotopic.freeEndIsotopic)).trans h1

end FramedTangleB
