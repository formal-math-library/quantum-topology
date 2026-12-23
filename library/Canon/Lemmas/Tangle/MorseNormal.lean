/-
Every framed tangle is isotopic to one whose diagram has a word.
-/
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.MorseFamily

/-!
# The normal form of a framed tangle whose diagram has a word

Every framed tangle is isotopic with free ends to a framed tangle that is vertical and in the
blackboard framing near the end points of its arcs and whose diagram reads as a word of cups,
caps and crossings (`FramedTangleB.exists_freeEndIsotopic_isMorseWord`).

The framed tangle is first made vertical, with the framing `(0, -1, 0)`, near the end points of
its arcs (`FramedTangleB.exists_fixedEndIsotopic_normal`).  The underlying tangle is then moved
into Morse position by an isotopy with fixed ends (`TangleB.exists_fixedEndIsotopic_isMorseAt`),
which lifts to the framing and keeps it near the end points
(`FramedTangleB.exists_fixedEndIsotopic_of_toTangle`).  A tangle in Morse position with vertical
ends has a word (`TangleB.IsMorseAt.exists_isMorseWord`).
-/

namespace FramedTangleB

variable {a c : ℕ}

/-- **Every framed tangle has a normal form with a word.**  Every framed tangle is isotopic with
free ends to one that is vertical and in the blackboard framing near its end points and whose
diagram has a word. -/
theorem exists_freeEndIsotopic_isMorseWord (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.FreeEndIsotopic T' ∧ T'.toTangleB.HasVerticalEnds ∧
      T'.HasBlackboardEnds ∧ ∃ W, T'.toTangleB.IsMorseWord W := by
  obtain ⟨T₁, h₁, hv₁, hb₁⟩ := T.exists_fixedEndIsotopic_normal
  obtain ⟨S, hS, hM, hvS⟩ := TangleB.exists_fixedEndIsotopic_isMorseAt T₁.toTangleB hv₁
  obtain ⟨S', rfl, h₂, hb₂⟩ := exists_fixedEndIsotopic_of_toTangle hS hv₁ hvS
  exact ⟨S', (h₁.trans h₂).isotopic.freeEndIsotopic, hvS, hb₂ hb₁,
    TangleB.IsMorseAt.exists_isMorseWord (G := fun _ => S'.toTangleB) (u := 0) hM hvS⟩

end FramedTangleB
