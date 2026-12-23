/-
A patterned complex cut open along glued regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue
import Mathlib.Data.Set.Card

/-!
# Ungluing along sheets

A set of glued regions, closed under the gluing and with a side chosen on it, is a surface in the
complex. Ungluing turns these regions into lakes and marks the edges where they meet old lakes.
The surface is a proper one when its edges are not pinched: the two sheets at an edge are mirrored
by the gluing, its inner edges are unmarked, and at a vertex one side of it is one run of corners.
Mirroring carries face values of walks in one copy to the other.

## Main definitions

* `PatternedComplex.Sheets`, `PatternedComplex.Sheets.unglue`, `PatternedComplex.Sheets.IsProper`.
* `PatternedComplex.Sheets.mirror`: face cochains mirrored to the other copy.
* `PatternedComplex.Sheets.openMate`, `PatternedComplex.Sheets.openTurn`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- Regions that may be unglued, with a side, forming a surface in the complex. -/
structure Sheets (C : PatternedComplex) where
  /-- The darts of the regions of the surface. -/
  carrier : Finset (Fin C.size)
  /-- The surface consists of whole glued regions and is closed under the gluing. -/
  isUngluable : C.IsUngluable carrier
  /-- The side of the surface on which the cell of the dart lies. -/
  side : Fin C.size → Bool
  /-- A region has one side. -/
  side_next : ∀ d ∈ carrier, side (C.next d) = side d
  /-- The gluing changes the side. -/
  side_glue : ∀ d ∈ carrier, side (C.glue d) = !side d

namespace Sheets

variable {C : PatternedComplex} (S : C.Sheets)

/-- Whether the dart is of a region of the surface. -/
def mem (d : Fin C.size) : Bool :=
  decide (d ∈ S.carrier)

/-- The surface is made of glued regions. -/
theorem kind_of_mem (d : Fin C.size) (h : S.mem d = true) : C.kind d = .glued :=
  S.isUngluable.kind d (of_decide_eq_true h)

/-- The surface consists of whole regions. -/
theorem mem_next (d : Fin C.size) : S.mem (C.next d) = S.mem d :=
  decide_eq_decide.2 (S.isUngluable.next_mem_iff d)

/-- The surface is closed under the gluing. -/
theorem mem_glue (d : Fin C.size) : S.mem (C.glue d) = S.mem d :=
  decide_eq_decide.2 (S.isUngluable.glue_mem_iff d)

/-- The complex cut open along the surface, with its boundary in old lakes marked. It is written
out so that its darts are visibly those of the complex. -/
noncomputable abbrev unglue : PatternedComplex where
  size := C.size
  rot := C.rot
  flip := C.flip
  kind := C.unglueKind S.carrier
  glue := S.isUngluable.keptGlue
  mark := (C.unglue S.isUngluable).mark
  rot_rot_rot := (C.unglue S.isUngluable).rot_rot_rot
  rot_ne := (C.unglue S.isUngluable).rot_ne
  flip_flip := (C.unglue S.isUngluable).flip_flip
  flip_ne := (C.unglue S.isUngluable).flip_ne
  kind_next := (C.unglue S.isUngluable).kind_next
  glue_glue := (C.unglue S.isUngluable).glue_glue
  glue_ne_iff := (C.unglue S.isUngluable).glue_ne_iff
  kind_glue := (C.unglue S.isUngluable).kind_glue
  next_glue_next := (C.unglue S.isUngluable).next_glue_next
  glue_not_sameCycle := (C.unglue S.isUngluable).glue_not_sameCycle
  mark_flip := (C.unglue S.isUngluable).mark_flip
  mark_glue := (C.unglue S.isUngluable).mark_glue
  kind_ne_cap_of_mark := (C.unglue S.isUngluable).kind_ne_cap_of_mark

/-- The other dart in the boundary of the open complex at the same edge. -/
noncomputable def openMate : Perm (Fin C.size) :=
  S.unglue.boundaryMate

/-- The next corner round a vertex of the open complex. -/
noncomputable def openTurn : Perm (Fin C.size) :=
  S.unglue.turn

/-- Turning in the open complex. -/
theorem openTurn_apply (d : Fin C.size) : S.openTurn d = C.next (S.openMate d) :=
  rfl

/-- The corners of a mirrored region: the tail of the next dart of the glued one. -/
def mirrorDart (d : Fin C.size) : Fin C.size :=
  C.next (C.glue d)

/-- Mirroring keeps the next but one step back. -/
theorem mirrorDart_next {d : Fin C.size} (h : S.mem d = true) :
    mirrorDart (C := C) (C.next d) = C.glue d :=
  C.next_glue_next d (S.kind_of_mem d h)

/-- Turning leads onto the surface exactly when the edge does. -/
theorem mem_openTurn (d : Fin C.size) : S.mem (S.openTurn d) = S.mem (S.openMate d) := by
  rw [openTurn_apply, S.mem_next]

/-- The other dart of the other dart. -/
theorem openMate_openMate (d : Fin C.size) : S.openMate (S.openMate d) = d :=
  boundaryMate_boundaryMate (C := S.unglue) d

/-- The two darts at an edge of the open complex are marked alike. -/
theorem mark_openMate (d : Fin C.size) : S.unglue.mark (S.openMate d) = S.unglue.mark d :=
  mark_boundaryMate (C := S.unglue) d

/-- The surface lies in lakes of the open complex. -/
theorem kind_of_mem_unglue {d : Fin C.size} (h : S.mem d = true) :
    S.unglue.kind d = .lake :=
  kind_unglue_of_mem _ (of_decide_eq_true h)

/-- The surface has no gluing in the open complex. -/
theorem kind_unglue_ne_glued {d : Fin C.size} (h : S.mem d = true) :
    S.unglue.kind d ≠ .glued := by
  rw [S.kind_of_mem_unglue h]
  exact RegionKind.noConfusion

/-- Off the surface the kinds are kept. -/
theorem kind_of_not_mem {d : Fin C.size} (h : S.mem d = false) :
    S.unglue.kind d = C.kind d :=
  kind_unglue_of_not_mem _ (of_decide_eq_false h)

/-- Off the surface the gluing is kept. -/
theorem glue_of_not_mem {d : Fin C.size} (h : S.mem d = false) :
    S.unglue.glue d = C.glue d :=
  (glue_unglue S.isUngluable d).trans (if_neg (of_decide_eq_false h))

/-- The surface is proper: the gluing mirrors the edges of the open complex along it, its inner
edges are unmarked and on one side, its other edges lead to lakes, and at every vertex it makes
one run of corners. -/
structure IsProper : Prop where
  /-- The gluing carries inner edges to inner edges. -/
  mate_glue : ∀ d, S.mem d = true → S.mem (S.openMate d) = true →
    S.openMate (C.glue d) = C.glue (S.openMate d)
  /-- The other edges of the surface lead to lakes. -/
  kind_mate : ∀ d, S.mem d = true → S.mem (S.openMate d) = false →
    C.kind (S.openMate d) = .lake
  /-- An inner edge is on one side. -/
  side_mate : ∀ d, S.mem d = true → S.mem (S.openMate d) = true →
    S.side (S.openMate d) = S.side d
  /-- Inner edges are unmarked. -/
  mark_inner : ∀ d, S.mem d = true → S.mem (S.openMate d) = true → S.unglue.mark d = false
  /-- The boundary of the surface crosses the marks and does not run along them. -/
  mark_rim : ∀ d, S.mem d = true → S.mem (S.openMate d) = false → C.mark d = false
  /-- At a vertex the corners on the surface follow one another. -/
  one_run : ∀ d e, S.mem d = true → S.mem e = true → S.openTurn.SameCycle d e →
    Relation.EqvGen (fun x y => S.mem x = true ∧ S.mem y = true ∧ y = S.openTurn x) d e
  /-- The lakes on both sides of a vertex of the boundary of the surface have equally many marked
  corners. -/
  rim_mark : ∀ d, S.mem d = true → S.mem (S.openMate d) = false →
    {z | S.openTurn.SameCycle d z ∧ C.mark z = true}.ncard =
      {z | S.openTurn.SameCycle (mirrorDart d) z ∧ C.mark z = true}.ncard

variable {S}

/-- Mirroring the gluing keeps the inner edges. -/
theorem IsProper.mem_openMate_glue (hS : S.IsProper) (d : Fin C.size) (hd : S.mem d = true) :
    S.mem (S.openMate (C.glue d)) = S.mem (S.openMate d) := by
  cases he : S.mem (S.openMate d)
  · cases hg : S.mem (S.openMate (C.glue d))
    · rfl
    · have := hS.mate_glue (C.glue d) ((S.mem_glue d).trans hd) hg
      rw [C.glue_glue] at this
      rw [this, S.mem_glue, hg] at he
      exact he
  · rw [hS.mate_glue d hd he, S.mem_glue, he]

/-- The boundary of the surface is marked in the open complex. -/
theorem IsProper.mark_open (hS : S.IsProper) {d : Fin C.size} (hd : S.mem d = true)
    (he : S.mem (S.openMate d) = false) : S.unglue.mark d = true := by
  exact (mark_unglue _ d).2 <| Or.inr ⟨d, S.openMate d, Setoid.refl' _ d,
    circleSetoid_boundaryMate (C := S.unglue) d, of_decide_eq_true hd, of_decide_eq_false he,
    hS.kind_mate d hd he⟩

/-- Away from the surface the marks are kept. -/
theorem mark_unglue_of_not_mem {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (hd : S.mem d = false) (he : S.mem (S.openMate d) = false) :
    S.unglue.mark d = C.mark d := by
  have hDd : S.unglue.kind d ≠ .glued := by rwa [S.kind_of_not_mem hd]
  rw [Bool.eq_iff_iff]
  refine (mark_unglue _ d).trans ⟨?_, Or.inl⟩
  rintro (h | ⟨x, y, hdx, -, hx, -, -⟩)
  · exact h
  · have hmx : S.mem x = true := decide_eq_true hx
    rcases eq_or_eq_boundaryMate (C := S.unglue) hDd (S.kind_unglue_ne_glued hmx) hdx with h | h
    · rw [h, hd] at hmx
      exact absurd hmx Bool.false_ne_true
    · rw [show x = S.openMate d from h, he] at hmx
      exact absurd hmx Bool.false_ne_true

variable {H : Type*} [Group H]

/-- The potentials mirrored to the other copy of the surface. -/
noncomputable def mirrorCorner (S : C.Sheets) (q : Fin C.size → H) (d : Fin C.size) : H :=
  if S.mem d then q (mirrorDart d) else 1

/-- A mirrored inner edge has the value of the glued one. -/
theorem crossing_mirrorCorner (hS : S.IsProper) (c : S.unglue.FaceCochain H) {d : Fin C.size}
    (hd : S.mem d = true) (he : S.mem (S.openMate d) = true) :
    S.unglue.crossing (S.mirrorCorner c.corner) d = S.unglue.crossing c.corner (C.glue d) := by
  have hgd : S.mem (C.glue d) = true := (S.mem_glue d).trans hd
  have key := c.crossing_mate (C.glue d) (S.kind_unglue_ne_glued hgd)
    (hS.mark_inner _ hgd ((hS.mem_openMate_glue d hd).trans he))
  rw [eq_inv_of_mul_eq_one_right key]
  change S.mirrorCorner c.corner d * (S.mirrorCorner c.corner (S.openTurn d))⁻¹ =
    (c.corner (S.openMate (C.glue d)) * (c.corner (S.openTurn (S.openMate (C.glue d))))⁻¹)⁻¹
  have ht : S.mem (S.openTurn d) = true := (S.mem_openTurn d).trans he
  simp only [mirrorCorner, hd, ht, ↓reduceIte]
  rw [S.openTurn_apply d, S.mirrorDart_next he, ← hS.mate_glue d hd he,
    S.openTurn_apply (S.openMate (C.glue d)), S.openMate_openMate]
  simp [mirrorDart]

/-- The potentials of a face cochain mirrored to the other copy of the surface. -/
noncomputable def mirror (hS : S.IsProper) (c : S.unglue.FaceCochain H) :
    S.unglue.FaceCochain H where
  corner := S.mirrorCorner c.corner
  crossing_mate := by
    intro (d : Fin C.size) hd hm
    change S.unglue.crossing (S.mirrorCorner c.corner) (S.openMate d) *
      S.unglue.crossing (S.mirrorCorner c.corner) d = 1
    have hee := S.openMate_openMate d
    cases hdm : S.mem d <;> cases hem : S.mem (S.openMate d)
    · have h₁ : S.mem (S.openTurn d) = false := (S.mem_openTurn d).trans hem
      have h₂ : S.mem (S.openTurn (S.openMate d)) = false := by rw [S.mem_openTurn, hee, hdm]
      change S.mirrorCorner c.corner (S.openMate d) *
        (S.mirrorCorner c.corner (S.openTurn (S.openMate d)))⁻¹ *
        (S.mirrorCorner c.corner d * (S.mirrorCorner c.corner (S.openTurn d))⁻¹) = 1
      simp [mirrorCorner, hdm, hem, h₁, h₂]
    · have := hS.mark_open hem (by rw [hee, hdm])
      rw [S.mark_openMate, hm] at this
      exact absurd this Bool.false_ne_true
    · have := hS.mark_open hdm hem
      rw [hm] at this
      exact absurd this Bool.false_ne_true
    · have hg := c.crossing_mate (C.glue d) (S.kind_unglue_ne_glued ((S.mem_glue d).trans hdm))
        (hS.mark_inner _ ((S.mem_glue d).trans hdm) ((hS.mem_openMate_glue d hdm).trans hem))
      rw [crossing_mirrorCorner hS c hdm hem,
        crossing_mirrorCorner hS c hem (by rw [hee, hdm]), ← hS.mate_glue d hdm hem]
      exact hg

end Sheets

end NormalSurfaces.Knottedness.PatternedComplex
