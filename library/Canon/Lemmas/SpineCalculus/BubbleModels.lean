/-
Small models for the bubble move.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Small models for the bubble move

* `twoTetrahedra`: two tetrahedra glued side to side by given maps, the model of a 3-sphere.
* `fourTetrahedra`: four tetrahedra glued as after a bubble at the last face of `twoTetrahedra`,
  by given maps.
* `oldTetrahedra`: the first two of the four tetrahedra as those of `twoTetrahedra`.
* `bubbledRotated`: `rotatedTetrahedron` with a bubble at a face both sides of which it holds.
-/

noncomputable section

open Equiv TuraevViro

namespace SpineCalculus.BubbleModels

/-- Two tetrahedra, the side `a` of one glued to the side `a` of the other by `P a`, without
ideal vertices. -/
abbrev twoTetrahedra (P : Fin 4 → Perm (Fin 4)) (hP : ∀ a, P a a = a) :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) P fun _ _ => False) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := P
  perm_apex := hP
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The faces of four tetrahedra with a bubble: three between the first two, two between them and
the last two at the side `3`, three between the last two. -/
@[reducible] def fourSide : Fin 8 × Bool ≃ Fin 4 × Fin 4 where
  toFun p := if p.2 then ![(1, 0), (1, 1), (1, 2), (2, 3), (3, 3), (3, 0), (3, 1), (3, 2)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 0), (2, 1), (2, 2)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(0, true), (1, true), (2, true), (4, false)],
    ![(5, false), (6, false), (7, false), (3, true)],
    ![(5, true), (6, true), (7, true), (4, true)]] : Fin 4 → Fin 4 → Fin 8 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Four tetrahedra glued along `fourSide` by the maps `P`, the vertices `I` ideal. -/
abbrev fourTetrahedra (P : Fin 8 → Perm (Fin 4))
    (hP : ∀ f, P f (fourSide (f, false)).2 = (fourSide (f, true)).2) (I : Fin 4 → Fin 4 → Prop)
    (hI : ∀ f b, b ≠ (fourSide (f, false)).2 →
      (I (fourSide (f, true)).1 (P f b) ↔ I (fourSide (f, false)).1 b)) :
    GluedTetrahedra (GluedSpace fourSide P I) where
  Tet := Fin 4
  Face := Fin 8
  side := fourSide
  perm := P
  perm_apex := hP
  ideal := I
  ideal_perm := hI
  homeo := Homeomorph.refl _

/-- The first two of the four tetrahedra. -/
abbrev oldTetrahedra : Bool ≃ {t : Fin 4 // t ∉ Set.range ![2, 3]} where
  toFun t := if t then ⟨1, by rintro ⟨i, hi⟩; revert hi i; decide⟩
    else ⟨0, by rintro ⟨i, hi⟩; revert hi i; decide⟩
  invFun t := decide (t.1 = (1 : Fin 4))
  left_inv t := by cases t <;> rfl
  right_inv t := by
    obtain ⟨t, ht⟩ := t
    apply Subtype.ext
    match t, ht with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, ht => exact absurd ⟨0, rfl⟩ ht
    | 3, ht => exact absurd ⟨1, rfl⟩ ht

/-- The double of a tetrahedron. -/
abbrev doubleSphere : GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1)
    fun _ _ => False) :=
  twoTetrahedra (fun _ => 1) fun _ => rfl

/-- The double of a tetrahedron with a bubble at its last face. -/
abbrev bubbledSphere : GluedTetrahedra (GluedSpace fourSide (fun _ => 1) fun _ _ => False) :=
  fourTetrahedra (fun _ => 1) (by decide) (fun _ _ => False) fun _ _ _ => Iff.rfl

/-- The double with a bubble whose centre is ideal, the old vertices not. -/
abbrev idealCentre : GluedTetrahedra (GluedSpace fourSide (fun _ => 1)
    fun t a => 2 ≤ t ∧ a = 3) :=
  fourTetrahedra (fun _ => 1) (by decide) (fun t a => 2 ≤ t ∧ a = 3) (by decide)

/-- The double with a bubble whose old vertices are ideal, the centre not. -/
abbrev idealOld : GluedTetrahedra (GluedSpace fourSide (fun _ => 1)
    fun t a => ¬(2 ≤ t ∧ a = 3)) :=
  fourTetrahedra (fun _ => 1) (by decide) (fun t a => ¬(2 ≤ t ∧ a = 3)) (by decide)

/-- The gluing map with `0` and `1` exchanged on the last face. -/
@[reducible] def twistedPerm (a : Fin 4) : Perm (Fin 4) :=
  if a = 3 then swap 0 1 else 1

/-- Two tetrahedra with one face glued with a twist. -/
abbrev twistedSphere : GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) twistedPerm
    fun _ _ => False) :=
  twoTetrahedra twistedPerm (by decide)

/-- The maps after a bubble at the twisted face. -/
@[reducible] def twistedBubblePerm : Fin 8 → Perm (Fin 4) :=
  ![1, 1, 1, 1, swap 0 1, 1, 1, 1]

/-- The twisted pair with a bubble at the twisted face. -/
abbrev bubbledTwisted : GluedTetrahedra (GluedSpace fourSide twistedBubblePerm
    fun _ _ => False) :=
  fourTetrahedra twistedBubblePerm (by decide) (fun _ _ => False) fun _ _ _ => Iff.rfl

/-- The maps of a false bubble in which one inner side sends the centre to a corner of the face. -/
@[reducible] def leakingPerm : Fin 8 → Perm (Fin 4) :=
  ![1, 1, 1, 1, 1, 1, 1, swap 0 3]

/-- Four tetrahedra as after a bubble, but with the centre glued to a corner of the face. -/
abbrev leakingBubble : GluedTetrahedra (GluedSpace fourSide leakingPerm fun _ _ => False) :=
  fourTetrahedra leakingPerm (by decide) (fun _ _ => False) fun _ _ _ => Iff.rfl

/-- The maps of a false bubble in which an old face is glued anew. -/
@[reducible] def regluedPerm : Fin 8 → Perm (Fin 4) :=
  ![swap 1 2, 1, 1, 1, 1, 1, 1, 1]

/-- Four tetrahedra as after a bubble, but with an old face glued by another map. -/
abbrev regluedBubble : GluedTetrahedra (GluedSpace fourSide regluedPerm fun _ _ => False) :=
  fourTetrahedra regluedPerm (by decide) (fun _ _ => False) fun _ _ _ => Iff.rfl

/-- The faces of three tetrahedra with a bubble between the sides `0` and `1` of the first. -/
@[reducible] def rotatedBubbleSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(1, 0), (2, 1), (0, 3), (2, 2), (2, 3), (2, 0)] p.1
    else ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (2, true)],
    ![(0, true), (3, false), (4, false), (5, false)],
    ![(5, true), (1, true), (3, true), (4, true)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- The maps after the bubble: the rotation, but for the two sides of the old tetrahedron at the
bubble. -/
@[reducible] def rotatedBubblePerm : Fin 6 → Perm (Fin 4) :=
  ![1, 1, Equiv.addRight 1, Equiv.addRight 1, Equiv.addRight 1, Equiv.addRight 1]

/-- The rotated tetrahedron with a bubble at the face whose two sides it holds. -/
abbrev bubbledRotated : GluedTetrahedra (GluedSpace rotatedBubbleSide rotatedBubblePerm
    fun _ _ => False) where
  Tet := Fin 3
  Face := Fin 6
  side := rotatedBubbleSide
  perm := rotatedBubblePerm
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The first of the three tetrahedra. -/
abbrev rotatedOld : Unit ≃ {t : Fin 3 // t ∉ Set.range ![1, 2]} where
  toFun _ := ⟨0, by rintro ⟨i, hi⟩; revert hi i; decide⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv t := by
    obtain ⟨t, ht⟩ := t
    apply Subtype.ext
    match t, ht with
    | 0, _ => rfl
    | 1, ht => exact absurd ⟨0, rfl⟩ ht
    | 2, ht => exact absurd ⟨1, rfl⟩ ht

/-- The double of a tetrahedron with all vertices ideal. -/
abbrev idealDouble : GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1)
    fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end SpineCalculus.BubbleModels

end
