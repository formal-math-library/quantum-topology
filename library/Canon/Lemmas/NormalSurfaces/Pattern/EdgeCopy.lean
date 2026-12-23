/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.ForkSame
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches

/-!
# Copies of an edge

The gluing carries an edge of a tetrahedron as a whole, with its direction, to every tetrahedron
that holds a copy of one of its inner points.  Without a reversed edge a copy is determined by one
inner point, so no two inner points of an edge are glued.

* `NormalSurfaces.IsEdgeCopy`: a bijection of the corners carries an edge to a copy of it.
* `NormalSurfaces.exists_isEdgeCopy`: every copy of an inner point comes from one.
* `NormalSurfaces.IsEdgeCopy.eq_of_map`: one inner point determines the copy.
* `NormalSurfaces.IsEdgeCopy.isGap`: the copy of a gap is the same gap.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- `σ` carries the edge from `a` to `b` of the tetrahedron `t` to a glued edge of `s`, direction
kept, and each of its points of order `N` to a glued point. -/
def IsEdgeCopy (g : TetrahedralGluing τ) (N : ℕ) (t : τ) (a b : Fin 4) (s : τ)
    (σ : Equiv.Perm (Fin 4)) : Prop :=
  g.endPair (s, σ a, σ b) = g.endPair (t, a, b) ∧
    ∀ w : Point N, w.OnEdge a b → w.map σ ∈ pointClass g (t, w) s

variable {t s : τ} {a b c : Fin 4} {σ π : Equiv.Perm (Fin 4)} {z w : Point N}

/-- An edge is a copy of itself. -/
theorem isEdgeCopy_one : IsEdgeCopy g N t a b t 1 :=
  ⟨rfl, fun w _ => mem_pointClass_self (t, w)⟩

namespace IsEdgeCopy

variable (h : IsEdgeCopy g N t a b s σ)
include h

/-- A face at a copy carries it to the next tetrahedron. -/
theorem glue (ha : c ≠ σ a) (hb : c ≠ σ b) :
    IsEdgeCopy g N t a b (g.partner (s, c)).1 (g.vertexMap (s, c) * σ) := by
  refine ⟨(g.endPair_map ha hb).trans h.1, fun w hw => ?_⟩
  exact (isGlueInvariant_pointClass (g := g) (t, w) (s, c) _ ((hw.map σ).onFace ha hb)).1 (h.2 w hw)

/-- A copy may be read backwards. -/
theorem symm : IsEdgeCopy g N t b a s σ :=
  ⟨by simpa using congrArg g.reverse h.1, fun w hw => h.2 w hw.symm⟩

/-- **One inner point determines the copy**: it fixes both ends. -/
theorem eq_of_map (hrev : g.HasNoReversedEdge) (h' : IsEdgeCopy g N t a b s π) (hab : a ≠ b)
    (ha : z.1 a ≠ 0) (hb : z.1 b ≠ 0) (hz : (z.map π).OnEdge (σ a) (σ b)) :
    π a = σ a ∧ π b = σ b := by
  have key : ∀ {e : Fin 4}, z.1 e ≠ 0 → π e = σ a ∨ π e = σ b := fun {e} he => by
    by_contra hn
    rw [not_or] at hn
    exact he (by simpa using hz _ hn.1 hn.2)
  have hne : π a ≠ π b := π.injective.ne hab
  rcases key ha with e | e <;> rcases key hb with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · exact ⟨e, e'⟩
  · have h'' := h'.1
    rw [e, e'] at h''
    exact absurd (h.1.trans h''.symm) (hrev s (σ a) (σ b) (σ.injective.ne hab))
  · exact absurd (e.trans e'.symm) hne

end IsEdgeCopy

/-- Bijections that agree at the ends of an edge agree on its points. -/
theorem Point.OnEdge.map_eq_map (hw : w.OnEdge a b) (hab : a ≠ b) (ha : π a = σ a)
    (hb : π b = σ b) : w.map π = w.map σ := by
  have h₁ : (w.map π).OnEdge (σ a) (σ b) := ha ▸ hb ▸ hw.map π
  refine Point.eq_of_edge (σ.injective.ne hab) h₁ (hw.map σ) ?_
  have e : (w.map π).1 (π b) = w.1 b := Point.map_apply π w b
  rw [hb] at e
  rw [e, Point.map_apply]

/-- **Every copy of an inner point comes from a copy of its edge.** -/
theorem exists_isEdgeCopy (ha : z.1 a ≠ 0) (hb : z.1 b ≠ 0)
    (hw : w ∈ pointClass g (t, z) s) : ∃ σ, IsEdgeCopy g N t a b s σ ∧ w = z.map σ := by
  let V : τ × Point N → Prop := fun u => ∃ σ, IsEdgeCopy g N t a b u.1 σ ∧ u.2 = z.map σ
  have step : ∀ u v, PointGlued g u v → V u → V v := by
    rintro u v ⟨c, hc, rfl⟩ ⟨σ, hσ, e⟩
    have hzc : z.1 (σ.symm c) = 0 := by
      have hc' : u.2.1 c = 0 := hc
      rwa [e] at hc'
    exact ⟨_, hσ.glue (fun e' => ha (by rw [e'] at hzc; simpa using hzc))
      (fun e' => hb (by rw [e'] at hzc; simpa using hzc)), by rw [e]; rfl⟩
  have iff : ∀ u v, EqvGen (PointGlued g) u v → (V u ↔ V v) := by
    intro u v huv
    induction huv with
    | rel u v h => exact ⟨step u v h, step v u (pointGlued_symm h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact (iff (t, z) (s, w) hw).1 ⟨1, isEdgeCopy_one, rfl⟩

/-- **No two inner points of an edge are glued**, and none to an end of the edge. -/
theorem eq_of_mem_pointClass_of_onEdge (hrev : g.HasNoReversedEdge) (hab : a ≠ b)
    (hz : z.OnEdge a b) (hw : w.OnEdge a b) (ha : z.1 a ≠ 0) (hb : z.1 b ≠ 0)
    (h : w ∈ pointClass g (t, z) t) : w = z := by
  obtain ⟨σ, hσ, rfl⟩ := exists_isEdgeCopy ha hb h
  obtain ⟨e, e'⟩ := (isEdgeCopy_one (g := g) (N := N)).eq_of_map hrev hσ hab ha hb hw
  exact (hz.map_eq_map hab e e').trans (Point.map_one z)

namespace IsEdgeCopy

variable {Q : State g N} {p r : Point N} (h : IsEdgeCopy g N t a b s σ)
include h

/-- **The copy of a gap is a gap with the same points.** -/
theorem isGap (hab : a ≠ b) (hg : Q.IsGap t p r) (hp : p.OnEdge a b) (hr : r.OnEdge a b)
    (hlt : p.1 b < r.1 b) :
    Q.IsGap s (p.map σ) (r.map σ) ∧
      gapPoints g s (p.map σ) (r.map σ) = gapPoints g t p r := by
  have hbtw : ∀ {w : Point N}, Point.StrictBetween p w r ↔
      w.OnEdge a b ∧ p.1 b < w.1 b ∧ w.1 b < r.1 b := fun {w} =>
    Point.strictBetween_iff_of_lt hab (fun c ha hb => ⟨hp c ha hb, hr c ha hb⟩) hlt
  obtain ⟨z, hz⟩ := hg.exists_between
  have hg' : Q.IsGap s (p.map σ) (r.map σ) := by
    refine ⟨(Q.mem_iff_of_mem_pointClass (h.2 p hp)).2 hg.left_mem,
      (Q.mem_iff_of_mem_pointClass (h.2 r hr)).2 hg.right_mem, ⟨_, hz.map σ⟩, fun q hq => ?_⟩
    obtain ⟨hq0, -, -⟩ := (Point.strictBetween_iff_of_lt (σ.injective.ne hab)
      (fun c ha hb => ⟨hp.map σ c ha hb, hr.map σ c ha hb⟩) (by simpa using hlt)).1 hq
    obtain ⟨w, hw, rfl⟩ := Point.OnEdge.comap (show q.OnEdge (σ a) (σ b) from hq0)
    have hq' := hq.map σ⁻¹
    simp only [Point.map_inv_map] at hq'
    exact fun e => hg.notMem_of_between w hq' ((Q.mem_iff_of_mem_pointClass (h.2 w hw)).1 e)
  refine ⟨hg', (hg'.gapPoints_eq_or_disjoint hg).resolve_right fun hdis => ?_⟩
  exact Set.disjoint_left.1 (hdis s)
    (Set.mem_iUnion₂.2 ⟨z.map σ, hz.map σ, mem_pointClass_self (s, z.map σ)⟩)
    (Set.mem_iUnion₂.2 ⟨z, hz, h.2 z (hbtw.1 hz).1⟩)

end IsEdgeCopy

end NormalSurfaces
