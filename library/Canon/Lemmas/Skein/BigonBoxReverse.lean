/-
Reversing components of a framed tangle in a box does not change its biangle value.
-/
import Canon.Lemmas.Skein.BigonBoxValue
import Canon.Lemmas.Tangle.Ribbon.WordReverse

/-!
# Reversal of components and the value of a framed tangle in a box

The biangle invariant of a class of framed tangles is read from the picture of a word of the
class, and the picture forgets the directions of the strands.  So the value
`Skein.Bigon.boxValue` of a framed tangle in a box does not change when components of the tangle
are run backwards.

The proof goes through a diagram.  A word of the class of the framed tangle is realised by a
framed tangle with the blackboard framing whose diagram reads the word; the two framed tangles
are isotopic with free ends, and the isotopy can be run with components reversed.  The diagram
of the realisation with components reversed has the same nodes at the same places, only the
directions of the strands change: it reads a word with the same picture.

## Main statements

* `Skein.Bigon.boxValue_reverse`: reversing components does not change the value.
-/

open Set Autonomous.WordCat

namespace Skein.Bigon

open TangleB Skein.Biangle

variable {R : Type*} [CommRing R]

/-- The value of a framed tangle in a box is the biangle invariant of every class of which the
framed tangle is a member. -/
theorem boxValue_eq_classEval_of_isClassOf (w : Rˣ) (b : Bool) {a c : ℕ} {B : FramedTangleB a c}
    {v v' : List Bool} {f : FramedHom v v'} (hf : f.IsClassOf B) (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = classEval FramedHom.stacking w b f s t := by
  obtain ⟨h, rfl⟩ := hf
  exact boxValue_eq_classEval w b B h s t

/-- **Reversing components does not change the value** of a framed tangle in a box.  A word of
the class of the framed tangle is realised by a diagram with the blackboard framing; the diagram
with components reversed reads a word with the same picture, and the biangle invariant is read
from the picture. -/
theorem boxValue_reverse (w : Rˣ) (b : Bool) {a c : ℕ} (B : FramedTangleB a c)
    (ρ : Fin a → Bool) (ρ' : Fin c → Bool) (s t : List ℤˣ) :
    boxValue (R := R) w b (B.reverse ρ ρ') s t = boxValue w b B s t := by
  -- a word of the class of `B`, and a diagram with the blackboard framing that reads it
  obtain ⟨W, hW, e⟩ := FramedHom.stacking.exists_wordClass_eq (FramedHom.mk B ⟨rfl, rfl⟩)
  obtain ⟨a', c', T, hbb, hv, hT, hM⟩ := exists_isMorseWord_of_isPath W hW
  have h1 : (FramedHom.stacking.wordClass W hW).IsClassOf T :=
    FramedHom.stacking.isClassOf_wordClass_of_botWord_eq W T hbb hv hM hW hT.1
  have h2 : (FramedHom.stacking.wordClass W hW).IsClassOf B :=
    e ▸ FramedHom.isClassOf_mk B ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h2.components h1
  -- the isotopy between them, run with components reversed
  obtain ⟨σ, σ', hiso⟩ := (h2.freeEndIsotopic h1).exists_reverse ρ ρ'
  -- the reversed diagram reads a word with the same picture
  obtain ⟨W', hM', epic⟩ := hM.exists_reverse σ σ'
  have h3 : (FramedHom.stacking.wordClass W' hM'.isPath).IsClassOf (B.reverse ρ ρ') :=
    (FramedHom.stacking.isClassOf_wordClass_of_isBlackboard (hbb.reverse σ σ')
      (hv.reverse σ σ') hM').of_freeEndIsotopic hiso.symm
  rw [boxValue_eq_classEval_of_isClassOf w b h3, boxValue_eq_classEval_of_isClassOf w b h2]
  exact classEval_eq_of_ofSlabs_eq FramedHom.stacking w b hM'.isPath hW
    ((hM.length_botWord_reverse σ σ').trans (congrArg List.length hT.1)) (epic b) s t

end Skein.Bigon
