/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.Steps

/-!
# The gaps at the corners

In a state that leaves corner zones every edge at an uncoloured corner begins with a gap, which
ends before the other corner.  A region of the other side in a face, and a component of the other
side on the boundary of a tetrahedron, consists of the points in the gaps at one corner.

## Main definitions

* `NormalSurfaces.State.gapEnd`: how far the gap at a corner reaches along an edge.

## Main results

* `NormalSurfaces.State.InCornerGap.le_gapEnd`: the gap reaches no further than its end.
* `NormalSurfaces.State.HasCornerZones.dual_rel_corner_iff`: the regions.
* `NormalSurfaces.State.HasCornerZones.dual_conn_corner_iff`: the components.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- A point off the opposite face of `a` is on an edge at `a`. -/
theorem exists_edge_at {a : Fin 4} {p : Point N} (h : 0 < p.1 a) :
    ∃ b, b ≠ a ∧ ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := by
  obtain ⟨x, y, h0⟩ := p.2.2
  have key : ∀ x y a : Fin 4, a = x ∨ a = y →
      ∃ b, b ≠ a ∧ ∀ c, c ≠ a → c ≠ b → c ≠ x ∧ c ≠ y := by
    decide
  obtain ⟨b, hb, hb'⟩ := key x y a (by by_contra! hne; exact h.ne' (h0 a hne.1 hne.2))
  exact ⟨b, hb, fun c hc hc' => h0 c (hb' c hc hc').1 (hb' c hc hc').2⟩

/-- The points of an edge between a corner and a point of it are the points up to it. -/
theorem between_corner_iff {a b : Fin 4} {p q : Point N} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hp : 0 < p.1 a) :
    Between (corner N a) q p ↔ (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧ q.1 b ≤ p.1 b := by
  have hsum := weight_add hab h0
  constructor
  · rintro ⟨x, y, hxy, hz, h1, h2⟩
    have hax : a = x ∨ a = y := by
      by_contra! hne
      exact hp.ne' (hz a hne.1 hne.2).2.2
    have hqsum := weight_add hxy fun c h h' => (hz c h h').2.1
    have hpsum := weight_add hxy fun c h h' => (hz c h h').2.2
    by_cases hpb : p.1 b = 0
    · -- at the corner itself
      have hq0 : q.1 a = N + 1 := by
        rcases hax with rfl | rfl
        · have : p.1 y = 0 := by omega
          omega
        · simp only [corner, Pi.single_eq_same] at h1
          have := q.le_succ a
          omega
      have hqc : ∀ c, c ≠ a → q.1 c = 0 := fun c hc => by
        rcases hax with rfl | rfl
        · by_cases hcy : c = y
          · subst hcy; omega
          · exact (hz c hc hcy).2.1
        · by_cases hcx : c = x
          · subst hcx; omega
          · exact (hz c hcx hc).2.1
      exact ⟨fun c hc _ => hqc c hc, (hqc b hab.symm).le.trans (Nat.zero_le _)⟩
    · have hby : b = x ∨ b = y := by
        by_contra! hne
        exact hpb (hz b hne.1 hne.2).2.2
      rcases hax with rfl | rfl <;> rcases hby with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨fun c h h' => (hz c h h').2.1, h2⟩
      · simp only [corner, Pi.single_eq_same] at h1
        omega
      · exact absurd rfl hab
  · rintro ⟨hq, hle⟩
    exact ⟨a, b, hab, fun c hca hcb => ⟨by simp [corner, hca], hq c hca hcb, h0 c hca hcb⟩,
      by simp [corner, hab.symm], hle⟩

/-- The corner is between itself and every point of an edge at it. -/
theorem between_corner_self {a : Fin 4} {p : Point N} (hp : 0 < p.1 a) :
    Between (corner N a) (corner N a) p := by
  obtain ⟨b, hb, h0⟩ := exists_edge_at hp
  exact (between_corner_iff hb.symm h0 hp).2
    ⟨fun c hc _ => by simp [corner, hc], by simp [corner, hb]⟩

end Point

namespace State

variable {Q : State g N}

open scoped Classical in
/-- The last number `m` up to which all points of the edge from `a` to `b` are uncoloured. -/
noncomputable def gapEnd (Q : State g N) (t : τ) (a b : Fin 4) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ q : Point N, (∀ c, c ≠ a → c ≠ b → q.1 c = 0) → q.1 b ≤ m → q ∉ Q.pts t) (N + 1)

/-- The corner of a gap is uncoloured. -/
theorem InCornerGap.corner_notMem {t : τ} {a : Fin 4} {p : Point N} (h : Q.InCornerGap t a p) :
    Point.corner N a ∉ Q.pts t :=
  h.2 _ (Point.between_corner_self h.1)

/-- An uncoloured corner is in its own gap. -/
theorem inCornerGap_corner {t : τ} {a : Fin 4} (h : Point.corner N a ∉ Q.pts t) :
    Q.InCornerGap t a (Point.corner N a) := by
  refine ⟨by simp [Point.corner], fun q hq => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, a ≠ b := (by decide : ∀ a : Fin 4, ∃ b, a ≠ b) a
  obtain ⟨hz, hle⟩ := (Point.between_corner_iff hb (fun c hc _ => by simp [Point.corner, hc])
    (by simp [Point.corner])).1 hq
  rw [show q = Point.corner N a from Point.eq_of_edge hb hz
    (fun c hc _ => by simp [Point.corner, hc]) (by simp [Point.corner, hb.symm] at hle ⊢; omega)]
  exact h

/-- Up to the end of a gap all points are uncoloured. -/
theorem notMem_of_le_gapEnd {t : τ} {a b : Fin 4} (hab : a ≠ b)
    (ha : Point.corner N a ∉ Q.pts t) {q : Point N} (hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0)
    (hle : q.1 b ≤ Q.gapEnd t a b) : q ∉ Q.pts t := by
  classical
  refine Nat.findGreatest_spec
    (P := fun m => ∀ q : Point N, (∀ c, c ≠ a → c ≠ b → q.1 c = 0) → q.1 b ≤ m → q ∉ Q.pts t)
    (Nat.zero_le (N + 1)) (fun q hq hle => ?_) q hq hle
  rwa [show q = Point.corner N a from Point.eq_of_edge hab hq
    (fun c hc _ => by simp [Point.corner, hc]) (by simp [Point.corner, hab.symm]; omega)]

/-- The point after a gap that ends inside the edge is coloured. -/
theorem exists_mem_after_gap {t : τ} {a b : Fin 4} (hab : a ≠ b)
    (ha : Point.corner N a ∉ Q.pts t) (hlt : Q.gapEnd t a b < N + 1) :
    ∃ q : Point N, (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧ q.1 b = Q.gapEnd t a b + 1 ∧
      q ∈ Q.pts t := by
  classical
  obtain ⟨q, hq, hqb⟩ := Point.exists_of_weight (N := N) hab (Nat.succ_le_of_lt hlt)
  refine ⟨q, hq, hqb, by_contra fun hqn => ?_⟩
  refine Nat.findGreatest_is_greatest
    (P := fun m => ∀ q : Point N, (∀ c, c ≠ a → c ≠ b → q.1 c = 0) → q.1 b ≤ m → q ∉ Q.pts t)
    (Nat.lt_succ_self (Q.gapEnd t a b)) (Nat.succ_le_of_lt hlt) fun r hr hle => ?_
  rcases Nat.lt_or_ge (r.1 b) (Q.gapEnd t a b + 1) with h | h
  · exact notMem_of_le_gapEnd hab ha hr (by omega)
  · rwa [show r = q from Point.eq_of_edge hab hr hq (by omega)]

/-- Points of a gap reach no further than its end. -/
theorem InCornerGap.le_gapEnd {t : τ} {a b : Fin 4} {p : Point N} (h : Q.InCornerGap t a p)
    (hab : a ≠ b) (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) : p.1 b ≤ Q.gapEnd t a b := by
  classical
  exact Nat.le_findGreatest (p.le_succ b) fun q hq hle =>
    h.2 q ((Point.between_corner_iff hab h0 h.1).2 ⟨hq, hle⟩)

/-- In the gap, neighbours of a face lie in one region: the gap joins its points to the corner. -/
theorem dual_rel_corner_of_le {t : τ} {a b f : Fin 4} (hab : a ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    {p : Point N} (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0)
    (hp : ∀ q : Point N, (∀ c, c ≠ a → c ≠ b → q.1 c = 0) → q.1 b ≤ p.1 b → q ∉ Q.pts t) :
    Q.dual.rel (t, f) (Point.corner N a) p := by
  suffices ∀ m (p : Point N), (∀ c, c ≠ a → c ≠ b → p.1 c = 0) → p.1 b = m →
      (∀ q : Point N, (∀ c, c ≠ a → c ≠ b → q.1 c = 0) → q.1 b ≤ m → q ∉ Q.pts t) →
        Q.dual.rel (t, f) (Point.corner N a) p from this _ p h0 rfl hp
  intro m
  induction m with
  | zero =>
    intro p h0 hb hn
    rw [show p = Point.corner N a from Point.eq_of_edge hab h0
      (fun c hc _ => by simp [Point.corner, hc]) (by simp [Point.corner, hab.symm]; omega)]
    exact Q.dual.rel_refl (t, f) _ (by simp [Point.OnFace, Point.corner, hfa])
      (hn _ (fun c hc _ => by simp [Point.corner, hc]) (by simp [Point.corner, hab.symm]))
  | succ m ih =>
    intro p h0 hb hn
    obtain ⟨r, hr, hrb⟩ := Point.exists_of_weight (N := N) hab
      (show m ≤ N + 1 by have := p.le_succ b; omega)
    obtain ⟨s, hadj, hs, hsb⟩ := Point.exists_adj_of_lt hab hr (by have := p.le_succ b; omega)
    rw [show p = s from Point.eq_of_edge hab h0 hs (by omega)]
    exact Q.dual.rel_trans _ _ r _ (ih r hr hrb fun q hq hle => hn q hq (by omega))
      (Q.dual.rel_adj (t, f) r s (hr f hfa hfb) (hs f hfa hfb) hadj (hn r hr (by omega))
        (hn s hs (by omega)))

/-- A gap joins its points to the corner in each face that holds them. -/
theorem InCornerGap.dual_rel_corner {t : τ} {a f : Fin 4} {p : Point N}
    (h : Q.InCornerGap t a p) (hp : p.OnFace f) (hfa : f ≠ a) :
    Q.dual.rel (t, f) (Point.corner N a) p := by
  obtain ⟨b, hb, h0⟩ := Point.exists_edge_at h.1
  by_cases hfb : f = b
  · -- only the corner of that edge is in the face
    subst hfb
    rw [show p = Point.corner N a from Point.eq_of_edge hb.symm h0
      (fun c hc _ => by simp [Point.corner, hc]) (by simp [Point.corner, hfa]; exact hp)]
    exact Q.dual.rel_refl (t, f) _ (by simp [Point.OnFace, Point.corner, hfa]) h.corner_notMem
  · exact dual_rel_corner_of_le hb.symm hfa hfb h0 fun q hq hle =>
      notMem_of_le_gapEnd hb.symm h.corner_notMem hq
        (hle.trans (h.le_gapEnd hb.symm h0))

variable (hz : Q.HasCornerZones)
include hz

/-- Uncoloured corners of one region are equal. -/
theorem HasCornerZones.eq_of_dual_rel_corners {f : τ × Fin 4} {a b : Fin 4}
    (h : Q.dual.rel f (Point.corner N a) (Point.corner N b)) : a = b := by
  obtain ⟨e, he, he'⟩ := hz.2 f _ _ h
  have key : ∀ {c}, 0 < (Point.corner N c).1 e → e = c := fun {c} hc => by
    by_contra hne
    simp [Point.corner, hne] at hc
  exact (key he.1).symm.trans (key he'.1)

/-- A gap ends before the other corner. -/
theorem HasCornerZones.gapEnd_lt {t : τ} {a b : Fin 4} (hab : a ≠ b)
    (ha : Point.corner N a ∉ Q.pts t) : Q.gapEnd t a b < N + 1 := by
  by_contra hge
  obtain ⟨f, hfa, hfb⟩ := (by decide : ∀ a b : Fin 4, ∃ f, f ≠ a ∧ f ≠ b) a b
  exact hab (hz.eq_of_dual_rel_corners (dual_rel_corner_of_le (t := t) hab hfa hfb
    (p := Point.corner N b) (fun c _ hc => by simp [Point.corner, hc]) fun q hq _ =>
      notMem_of_le_gapEnd hab ha hq ((q.le_succ b).trans (by omega))))

/-- A point is in one gap only. -/
theorem HasCornerZones.inCornerGap_unique {t : τ} {a b : Fin 4} {p : Point N}
    (ha : Q.InCornerGap t a p) (hb : Q.InCornerGap t b p) : a = b := by
  by_contra hab
  obtain ⟨x, y, h0⟩ := p.2.2
  obtain ⟨f, hfx, hfy⟩ := (by decide : ∀ x y : Fin 4, ∃ f, f ≠ x ∧ f ≠ y) x y
  have hf : p.OnFace f := h0 f hfx hfy
  have hne : ∀ {c}, 0 < p.1 c → f ≠ c := fun {c} hc e => hc.ne' (e ▸ hf)
  exact hab (hz.eq_of_dual_rel_corners (Q.dual.rel_trans (t, f) _ p _
    (ha.dual_rel_corner hf (hne ha.1))
    (Q.dual.rel_symm _ _ _ (hb.dual_rel_corner hf (hne hb.1)))))

/-- A region of the other side stays in one gap. -/
theorem HasCornerZones.inCornerGap_of_dual_rel {f : τ × Fin 4} {a : Fin 4} {p q : Point N}
    (h : Q.dual.rel f p q) (hp : Q.InCornerGap f.1 a p) : Q.InCornerGap f.1 a q := by
  obtain ⟨e, he, he'⟩ := hz.2 f p q h
  exact hz.inCornerGap_unique hp he ▸ he'

/-- **The region of an uncoloured corner in a face is its gap there.** -/
theorem HasCornerZones.dual_rel_corner_iff {t : τ} {a f : Fin 4}
    (ha : Point.corner N a ∉ Q.pts t) (hfa : f ≠ a) {p : Point N} :
    Q.dual.rel (t, f) (Point.corner N a) p ↔ p.OnFace f ∧ Q.InCornerGap t a p :=
  ⟨fun h => ⟨(Q.dual.rel_mem' h).2.1,
    hz.inCornerGap_of_dual_rel (f := (t, f)) h (inCornerGap_corner ha)⟩,
    fun h => h.2.dual_rel_corner h.1 hfa⟩

/-- **The component of an uncoloured corner is its gap.** -/
theorem HasCornerZones.dual_conn_corner_iff {t : τ} {a : Fin 4}
    (ha : Point.corner N a ∉ Q.pts t) {p : Point N} :
    Q.dual.Conn t (Point.corner N a) p ↔ Q.InCornerGap t a p := by
  constructor
  · intro h
    have key : ∀ x y, Relation.EqvGen (fun x y => ∃ f, Q.dual.rel (t, f) x y) x y →
        (Q.InCornerGap t a x ↔ Q.InCornerGap t a y) := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨f, hf⟩ := h
        exact ⟨hz.inCornerGap_of_dual_rel (f := (t, f)) hf,
          hz.inCornerGap_of_dual_rel (f := (t, f)) (Q.dual.rel_symm _ _ _ hf)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ h.2.2).1 (inCornerGap_corner ha)
  · intro h
    obtain ⟨b, hb, h0⟩ := Point.exists_edge_at h.1
    obtain ⟨f, hfa, hfb⟩ := (by decide : ∀ a b : Fin 4, ∃ f, f ≠ a ∧ f ≠ b) a b
    exact Q.dual.conn_of_rel (h.dual_rel_corner (h0 f hfa hfb) hfa)

end State

end NormalSurfaces
