/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.Word
import Canon.Lemmas.Surface.LoneBandModel

/-!
# The bands of the model of a surface with glued boundary circles

A surface of genus `g` with `a` folded circles, `b` tubes and `d` free circles
(`Surface.IsCircleGluing`) is modelled on the disc with bands
`Surface.BandModel.loneCarrier g (a + 2 * b + d)`: the folded circles are the small circles of
the first `a` lone bands, the two circles of a tube are the small circles of two consecutive
lone bands, and the free circles those of the last `d` lone bands.  This file fixes the
bookkeeping: the index type of the boundary circles and its bijection with the lone bands, the
bands of the model indexed accordingly, and the list of blocks of the relator.

This file contains the definitions only.

## Main definitions

* `Surface.GluingIndex a b d`: the index type of the boundary circles;
  `Surface.GluingIndex.equivFin`: the lone band of a boundary circle;
  `Surface.GluingIndex.partner`: the circle a circle is glued to.
* `Surface.BandModel.gluedBand g sg`: the bands of the model; the band of the second circle of
  a tube `i` with `sg i = true` is run through backwards.
* `Surface.gluingBlocks g a sg d`: the blocks of the relator.
* `Surface.gluingLetters g a sg d`: the letters that the large boundary circle of the model
  reads off the bands of the glued space, arc by arc, when every arc of
  `Surface.BandModel.outerChain` is cut into three.
-/

open Set

noncomputable section

namespace Surface

/-- The index type of the boundary circles of a surface with `a` folded circles, `b` tubes and
`d` free circles. -/
abbrev GluingIndex (a b d : ℕ) : Type := Fin a ⊕ (Fin b × Bool) ⊕ Fin d

namespace GluingIndex

variable {a b d : ℕ}

/-- The lone band of a boundary circle: the folded circles first, then the tubes, the two
circles of a tube next to each other, then the free circles. -/
def equivFin (a b d : ℕ) : GluingIndex a b d ≃ Fin (a + 2 * b + d) :=
  ((Equiv.sumCongr (Equiv.refl (Fin a))
      ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl (Fin b)) finTwoEquiv.symm).trans
        finProdFinEquiv) (Equiv.refl (Fin d))).trans finSumFinEquiv)).trans finSumFinEquiv).trans
    (finCongr (by ring))

/-- The lone band of the folded circle `i` is the band `i`. -/
theorem equivFin_fold (i : Fin a) : (equivFin a b d (Sum.inl i) : ℕ) = i := by
  simp [equivFin]

/-- The lone bands of the two circles of the tube `i` are the bands `a + 2 * i` and `a + 2 * i +
1`. -/
theorem equivFin_tube (i : Fin b) (s : Bool) :
    (equivFin a b d (Sum.inr (Sum.inl (i, s))) : ℕ) = a + 2 * i + (if s then 1 else 0) := by
  have h0 : finTwoEquiv.symm false = 0 := rfl
  have h1 : finTwoEquiv.symm true = 1 := rfl
  cases s
  · simp [equivFin, h0]
  · simp only [equivFin, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, h1, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd, finSumFinEquiv_apply_left,
      Fin.val_castAdd, finProdFinEquiv_apply_val, Fin.val_one, if_true]
    omega

/-- The lone band of the free circle `i` is the band `a + 2 * b + i`. -/
theorem equivFin_free (i : Fin d) :
    (equivFin a b d (Sum.inr (Sum.inr i)) : ℕ) = a + 2 * b + i := by
  simp [equivFin, add_assoc, mul_comm]

/-- The circle that a boundary circle is glued to: a folded circle to itself, the two circles of
a tube to each other.  A free circle is its own partner. -/
def partner : GluingIndex a b d → GluingIndex a b d
  | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl (p.1, !p.2))
  | κ => κ

/-- The folded circles and the circles of the tubes. -/
def glued : Set (GluingIndex a b d) := {κ | ∀ i, κ ≠ Sum.inr (Sum.inr i)}

/-- Whether the band of a boundary circle is run through backwards: this holds for the second
circle of the tubes `i` with `sg i = true`. -/
def isFlipped (sg : Fin b → Bool) : GluingIndex a b d → Bool
  | Sum.inr (Sum.inl p) => p.2 && sg p.1
  | _ => false

end GluingIndex

namespace BandModel

/-- The reflection `(s, t) ↦ (s, 1 - t)` of the unit square. -/
def flipSquare : C(unitInterval × unitInterval, unitInterval × unitInterval) :=
  ⟨fun p => (p.1, unitInterval.symm p.2), by fun_prop⟩

/-- The bands of the model of a surface of genus `g` with `a` folded circles, `b` tubes and `d`
free circles: the two bands of the `g` handles and the lone bands of the boundary circles, the
band of the second circle of a tube `i` with `sg i = true` being run through backwards. -/
def gluedBand (g : ℕ) {a b d : ℕ} (sg : Fin b → Bool) :
    (Fin g ⊕ Fin g) ⊕ GluingIndex a b d → C(unitInterval × unitInterval, ℂ × ℝ)
  | Sum.inl x => loneBand g (a + 2 * b + d) (Sum.inl x)
  | Sum.inr κ =>
    if κ.isFlipped sg then
      (loneBand g (a + 2 * b + d) (Sum.inr (GluingIndex.equivFin a b d κ))).comp flipSquare
    else loneBand g (a + 2 * b + d) (Sum.inr (GluingIndex.equivFin a b d κ))

end BandModel

/-- The blocks of the relator of a surface of genus `g` with `a` folded circles, `b` tubes and
`d` free circles, in the order in which the relator runs through them: a tube `i` has the block
`Surface.GluingBlock.tubeMinus` when `sg i = true` and `Surface.GluingBlock.tubePlus`
otherwise. -/
def gluingBlocks (g a : ℕ) {b : ℕ} (sg : Fin b → Bool) (d : ℕ) :
    List (GluingBlock ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)) :=
  (((List.finRange g).map fun j => GluingBlock.handle (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j)))
    ++ ((List.finRange a).map fun i => GluingBlock.fold (Sum.inr (Sum.inl i)))
    ++ ((List.finRange b).map fun i =>
      if sg i then GluingBlock.tubeMinus (Sum.inr (Sum.inr (Sum.inl (i, false))))
        (Sum.inr (Sum.inr (Sum.inl (i, true))))
      else GluingBlock.tubePlus (Sum.inr (Sum.inr (Sum.inl (i, false))))
        (Sum.inr (Sum.inr (Sum.inl (i, true)))))
    ++ ((List.finRange d).map fun i => GluingBlock.free (Sum.inr (Sum.inr (Sum.inr i))))).reverse

/-- The letters of the `24` thirds of the eight arcs of the large boundary circle in a handle:
the middle third of a side of a band crosses that band, the other arcs cross no band. -/
def handleLetters {g a b d : ℕ} (j : Fin g) :
    List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)) :=
  [1, FreeGroup.of (Sum.inl (Sum.inr j)), 1, 1, 1, 1,
    1, (FreeGroup.of (Sum.inl (Sum.inl j)))⁻¹, 1, 1, 1, 1,
    1, (FreeGroup.of (Sum.inl (Sum.inr j)))⁻¹, 1, 1, 1, 1,
    1, FreeGroup.of (Sum.inl (Sum.inl j)), 1, 1, 1, 1]

/-- The letters of the `12` thirds of the four arcs of the large boundary circle at the lone
band of a boundary circle: for a free circle the middle third of the outer side of the band
crosses the band; for a glued circle the first third crosses the band of the circle and the last
third the band of its partner, in the opposite order and backwards when the band is run through
backwards. -/
def loneLetters {g a b d : ℕ} (sg : Fin b → Bool) :
    GluingIndex a b d → List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d))
  | Sum.inr (Sum.inr i) =>
    [1, FreeGroup.of (Sum.inr (Sum.inr (Sum.inr i))), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | κ =>
    if κ.isFlipped sg then
      [(FreeGroup.of (Sum.inr κ.partner))⁻¹, 1, (FreeGroup.of (Sum.inr κ))⁻¹,
        1, 1, 1, 1, 1, 1, 1, 1, 1]
    else
      [FreeGroup.of (Sum.inr κ), 1, FreeGroup.of (Sum.inr κ.partner), 1, 1, 1, 1, 1, 1, 1, 1, 1]

/- The equation lemmas of `Surface.GluingIndex.isFlipped` and `Surface.loneLetters` are made
here, once, for the files that unfold these definitions. -/
attribute [local simp] GluingIndex.isFlipped loneLetters

/-- The letters that the large boundary circle of the model reads off the bands of the glued
space: one letter for each third of each arc of `Surface.BandModel.outerChain`. -/
def gluingLetters (g a : ℕ) {b : ℕ} (sg : Fin b → Bool) (d : ℕ) :
    List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)) :=
  ((List.finRange g).flatMap handleLetters) ++
    (List.finRange (a + 2 * b + d)).flatMap fun k =>
      loneLetters sg ((GluingIndex.equivFin a b d).symm k)

end Surface
