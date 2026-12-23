/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.CornerArc
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The segments cut by nested normal arcs

Numbers of nested normal arcs at the corners of the faces cut each edge into segments.  With
`2 * m + 1` steps along every edge, at least as many as crossings, the crossings are put
symmetrically: as near to both ends as possible, an odd one in the middle.  So no edge needs a
direction.

## Main definitions

* `NormalSurfaces.segment`: the number of the segment of a place.
* `NormalSurfaces.IsArcSystem`: numbers of arcs that agree along edges and across glued faces.
* `NormalSurfaces.IsSideColouring`: colours of the corners with the parity of the crossings.
* `NormalSurfaces.faceLevel`: the segment of a point counted from a corner.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

/-- The number of the segment of the place `i` of `2 * m + 2` on an edge with `w` crossings. -/
def segment (m w i : ℕ) : ℕ :=
  if i ≤ m then min i (w / 2) else w - min (2 * m + 1 - i) (w / 2)

/-- The segments counted from the other end. -/
theorem segment_add_segment {m w i : ℕ} (hi : i ≤ 2 * m + 1) :
    segment m w i + segment m w (2 * m + 1 - i) = w := by
  unfold segment
  split_ifs <;> omega

/-- The first place is in the first segment. -/
@[simp]
theorem segment_zero (m w : ℕ) : segment m w 0 = 0 := by
  simp [segment]

/-- The last place is in the last segment. -/
@[simp]
theorem segment_last (m w : ℕ) : segment m w (2 * m + 1) = w := by
  unfold segment
  split_ifs <;> omega

/-- The segments increase along an edge. -/
theorem segment_mono {m w : ℕ} {i j : ℕ} (h : i ≤ j) : segment m w i ≤ segment m w j := by
  unfold segment
  split_ifs <;> omega

/-- Neighbouring places are in the same or in successive segments. -/
theorem segment_succ {m w i : ℕ} (hw : w ≤ 2 * m + 1) :
    segment m w (i + 1) ≤ segment m w i + 1 := by
  unfold segment
  split_ifs <;> omega

/-- Every segment has a place. -/
theorem exists_segment_eq {m w s : ℕ} (hw : w ≤ 2 * m + 1) (hs : s ≤ w) :
    ∃ i ≤ 2 * m + 1, segment m w i = s := by
  by_cases h : s ≤ w / 2
  · exact ⟨s, by omega, by unfold segment; split_ifs <;> omega⟩
  · exact ⟨2 * m + 1 - (w - s), by omega, by unfold segment; split_ifs <;> omega⟩

/-- Read from the two ends of an edge, the colour of a segment is one. -/
theorem colour_eq_one_iff : ∀ {x y u v w : ZMod 2}, u + v = w → x + y = w →
    (x + u = 1 ↔ y + v = 1) := by
  decide

variable {τ : Type}

/-- Numbers of arcs at the corners of the faces: none at the opposite corner, as many ends on an
edge in one face as in the other, the same in glued faces, and no more than the steps. -/
structure IsArcSystem (g : TetrahedralGluing τ) (m : ℕ) (A : τ × Fin 4 → Fin 4 → ℕ) : Prop where
  /-- No arc at the opposite corner. -/
  self_eq : ∀ f, A f f.2 = 0
  /-- Two faces at an edge have equally many ends there. -/
  balanced : ∀ t a c b d, b ≠ d → a ≠ b → a ≠ d → c ≠ b → c ≠ d →
    A (t, a) b + A (t, a) d = A (t, c) b + A (t, c) d
  /-- Glued faces have the same arcs. -/
  map_eq : ∀ f b, A (g.partner f) (g.vertexMap f b) = A f b
  /-- There is room for the crossings. -/
  le_steps : ∀ t a b d, b ≠ d → a ≠ b → a ≠ d → A (t, a) b + A (t, a) d ≤ 2 * m + 1

/-- Colours of the corners which differ along an edge as the number of crossings is odd. -/
structure IsSideColouring (g : TetrahedralGluing τ) (A : τ × Fin 4 → Fin 4 → ℕ)
    (σ : τ → Fin 4 → ZMod 2) : Prop where
  /-- Glued corners have one colour. -/
  map_eq : ∀ f b, b ≠ f.2 → σ (g.partner f).1 (g.vertexMap f b) = σ f.1 b
  /-- The parity along an edge. -/
  parity : ∀ t a b d, b ≠ d → a ≠ b → a ≠ d →
    σ t b + σ t d = (A (t, a) b : ZMod 2) + A (t, a) d

/-- The other colouring is one too. -/
theorem IsSideColouring.add_one {g : TetrahedralGluing τ} {A : τ × Fin 4 → Fin 4 → ℕ}
    {σ : τ → Fin 4 → ZMod 2} (h : IsSideColouring g A σ) :
    IsSideColouring g A fun t b => σ t b + 1 :=
  ⟨fun f b hb => congrArg (· + 1) (h.map_eq f b hb), fun t a b d hbd hab had => by
    have e := h.parity t a b d hbd hab had
    have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    linear_combination e + h2⟩

/-- The segment of a point, counted from the corner `b` in the face `f`. -/
def faceLevel {m : ℕ} (A : τ × Fin 4 → Fin 4 → ℕ) (f : τ × Fin 4) (b : Fin 4)
    (p : Point (2 * m)) : ℕ :=
  segment m (A f b + ∑ d, if d ≠ b ∧ 0 < p.1 d then A f d else 0) (2 * m + 1 - p.1 b)

variable {g : TetrahedralGluing τ} {m : ℕ} {A : τ × Fin 4 → Fin 4 → ℕ}

/-- The segment at a corner is the first. -/
theorem faceLevel_of_eq {f : τ × Fin 4} {b : Fin 4} {p : Point (2 * m)}
    (h : p.1 b = 2 * m + 1) : faceLevel A f b p = 0 := by
  simp [faceLevel, h]

/-- The segment of a point of the edge `b d`. -/
theorem faceLevel_of_edge {f : τ × Fin 4} {b d : Fin 4} {p : Point (2 * m)} (hbd : d ≠ b)
    (hp : ∀ c, c ≠ b → c ≠ d → p.1 c = 0) :
    faceLevel A f b p = segment m (A f b + A f d) (2 * m + 1 - p.1 b) := by
  rcases Nat.eq_zero_or_pos (p.1 d) with hd | hd
  · have hb : p.1 b = 2 * m + 1 := by
      have h := p.2.1
      rw [Finset.sum_eq_add b d hbd.symm (fun c _ hc => hp c hc.1 hc.2) (by simp) (by simp)] at h
      omega
    simp [faceLevel, hb]
  · rw [faceLevel, Finset.sum_eq_single d (fun c _ hc => if_neg fun h => by
      rw [hp c h.1 hc] at h
      exact absurd h.2 (lt_irrefl 0)) (by simp), if_pos ⟨hbd, hd⟩]

/-- The two segments of a point of an edge. -/
theorem faceLevel_add_faceLevel {f : τ × Fin 4} {b d : Fin 4} {p : Point (2 * m)} (hbd : d ≠ b)
    (hp : ∀ c, c ≠ b → c ≠ d → p.1 c = 0) :
    faceLevel A f b p + faceLevel A f d p = A f b + A f d := by
  rw [faceLevel_of_edge hbd hp,
    faceLevel_of_edge (b := d) (d := b) hbd.symm fun c h h' => hp c h' h, Nat.add_comm (A f d)]
  have h := p.2.1
  rw [Finset.sum_eq_add b d hbd.symm (fun c _ hc => hp c hc.1 hc.2) (by simp) (by simp)] at h
  conv_lhs => arg 2; rw [show 2 * m + 1 - p.1 d = 2 * m + 1 - (2 * m + 1 - p.1 b) by omega]
  exact segment_add_segment (Nat.sub_le _ _)

/-- The segment does not depend on the face at the point. -/
theorem IsArcSystem.faceLevel_eq (hA : IsArcSystem g m A) {t : τ} {a c b : Fin 4}
    {p : Point (2 * m)} (ha : p.OnFace a) (hc : p.OnFace c) (hb : 0 < p.1 b) :
    faceLevel A (t, a) b p = faceLevel A (t, c) b p := by
  rcases p.eq_corner_or_exists_other hb with ⟨h, -⟩ | ⟨d, hdb, hd, -, hp⟩
  · rw [faceLevel_of_eq h, faceLevel_of_eq h]
  · have ne : ∀ {x y : Fin 4}, p.OnFace x → 0 < p.1 y → x ≠ y := fun {x y} hx hy e =>
      hy.ne' (e ▸ hx)
    rw [faceLevel_of_edge hdb hp, faceLevel_of_edge hdb hp,
      hA.balanced t a c b d hdb.symm (ne ha hb) (ne ha hd) (ne hc hb) (ne hc hd)]

/-- Across a glued face the segments are the same. -/
theorem IsArcSystem.faceLevel_map (hA : IsArcSystem g m A) (f : τ × Fin 4) (b : Fin 4)
    (p : Point (2 * m)) :
    faceLevel A (g.partner f) (g.vertexMap f b) (p.map (g.vertexMap f)) = faceLevel A f b p := by
  have h : ∀ d, ((g.vertexMap f d ≠ g.vertexMap f b ∧ 0 < (p.map (g.vertexMap f)).1
      (g.vertexMap f d)) ↔ (d ≠ b ∧ 0 < p.1 d)) := fun d => by
    rw [Point.map_apply, (g.vertexMap f).injective.ne_iff]
  unfold faceLevel
  rw [hA.map_eq, Point.map_apply, ← Equiv.sum_comp (g.vertexMap f)]
  simp only [h, hA.map_eq]

end NormalSurfaces
