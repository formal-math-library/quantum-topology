/-
The value of a framed tangle in a box is a function of its class.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# The value of a framed tangle in a box on classes

The value `Skein.Bigon.boxValue w b B s t` of a framed tangle `B` in a box is the biangle
invariant of the class of `B` up to isotopy with free ends.  So framed tangles which are isotopic
with free ends have the same value; in particular the two ends of a smooth family of framed
tangles have the same value, and so do two parametrisations of one framed tangle.

## Main results

* `Skein.Bigon.boxValue_eq_of_freeEndIsotopic`: the value is constant on the classes of isotopy
  with free ends.
* `Skein.Bigon.boxValue_eq_of_isSmoothFamily`: the value is the same at the times `0` and `1` of
  a smooth family of framed tangles.
* `Skein.Bigon.boxValue_eq_of_isReparam`: a change of parameters does not change the value.
-/

open TangleB

noncomputable section

namespace Skein

namespace Bigon

variable {R : Type*} [CommRing R]

/-- The value of a framed tangle in a box is the biangle invariant of its class from `v` to
`v'`, for any names `v` and `v'` of its words on the bottom and on the top line. -/
theorem boxValue_eq_classEval (w : Rˣ) (b : Bool) {a c : ℕ} (B : FramedTangleB a c)
    {v v' : List Bool} (h : B.HasEnds v v') (s t : List ℤˣ) :
    boxValue (R := R) w b B s t =
      Biangle.classEval FramedHom.stacking w b (FramedHom.mk B h) s t := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Framed tangles which are isotopic with free ends have the same value. -/
theorem boxValue_eq_of_freeEndIsotopic (w : Rˣ) (b : Bool) {a c : ℕ} {B B' : FramedTangleB a c}
    (h : B.FreeEndIsotopic B') (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = boxValue w b B' s t := by
  have hB' : B'.HasEnds B.botWord B.topWord := ⟨h.botWord_eq.symm, h.topWord_eq.symm⟩
  have hmk : FramedHom.mk B ⟨rfl, rfl⟩ = FramedHom.mk B' hB' :=
    Quot.sound ⟨a, c, B, B', rfl, rfl, h⟩
  rw [boxValue_eq_classEval w b B ⟨rfl, rfl⟩, boxValue_eq_classEval w b B' hB', hmk]

/-- The two ends of a smooth family of framed tangles have the same value. -/
theorem boxValue_eq_of_isSmoothFamily (w : Rˣ) (b : Bool) {a c : ℕ} {F : ℝ → FramedTangleB a c}
    (hF : FramedTangleB.IsSmoothFamily F) (s t : List ℤˣ) :
    boxValue (R := R) w b (F 0) s t = boxValue w b (F 1) s t :=
  boxValue_eq_of_freeEndIsotopic w b
    ⟨F 0, FramedTangleB.IsRescaling.refl _, F, hF, FramedTangleB.IsReparam.refl _,
      FramedTangleB.IsReparam.refl _⟩ s t

/-- A change of parameters does not change the value. -/
theorem boxValue_eq_of_isReparam (w : Rˣ) (b : Bool) {a c : ℕ} {B B' : FramedTangleB a c}
    (h : B.IsReparam B') (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = boxValue w b B' s t :=
  boxValue_eq_of_freeEndIsotopic w b h.fixedEndIsotopic.isotopic.freeEndIsotopic s t

end Bigon

end Skein
