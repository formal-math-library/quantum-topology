/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Moves
import Canon.Lemmas.NormalSurfaces.Shrink.Steps
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair

/-!
# The component that a vanishing step colours

A component of the other side that lies on gaps of edges runs along one edge of the gluing: in
every tetrahedron it consists of the points with weights from `i` to `j` on the pairs of corners
of one class, and the next point at either end is coloured.

## Main definitions

* `NormalSurfaces.Point.edgeSpan`: the points of an edge between two weights.
* `NormalSurfaces.State.IsSpan`: a set of points is a component on such intervals.

## Main results

* `NormalSurfaces.State.IsVanishing.exists_span`: a vanishing step colours one.

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- The points of the edge from `a` to `b` with weights from `i` to `j` at `b`. -/
def edgeSpan (N : ℕ) (a b : Fin 4) (i j : ℕ) : Set (Point N) :=
  {p | (∀ c, c ≠ a → c ≠ b → p.1 c = 0) ∧ i ≤ p.1 b ∧ p.1 b ≤ j}

/-- Relabellings carry spans along. -/
theorem map_mem_edgeSpan {σ : Equiv.Perm (Fin 4)} {a b : Fin 4} {i j : ℕ} {p : Point N} :
    p.map σ ∈ edgeSpan N (σ a) (σ b) i j ↔ p ∈ edgeSpan N a b i j := by
  simp only [edgeSpan, mem_ofPred_eq, map_apply]
  refine and_congr_left fun _ => ?_
  rw [← σ.forall_congr_right]
  simp only [σ.injective.ne_iff, map_apply]

/-- The corners of the edge of an inner point are determined by it. -/
theorem eq_or_swap_of_inner {p : Point N} (hp : ∀ c, p.1 c ≠ N + 1) {a b a' b' : Fin 4}
    (hab : a ≠ b) (h : ∀ c, c ≠ a → c ≠ b → p.1 c = 0)
    (h' : ∀ c, c ≠ a' → c ≠ b' → p.1 c = 0) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  have hsum := weight_add hab h
  have ha : a = a' ∨ a = b' := by
    by_contra e
    push Not at e
    have := h' a e.1 e.2
    exact hp b (by omega)
  have hb : b = a' ∨ b = b' := by
    by_contra e
    push Not at e
    have := h' b e.1 e.2
    exact hp a (by omega)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd rfl hab]

/-- A span avoiding the corners consists of inner points. -/
theorem inner_of_mem_edgeSpan {p : Point N} {a b : Fin 4} (hab : a ≠ b) {i j : ℕ} (hi : 1 ≤ i)
    (hj : j ≤ N) (hp : p ∈ edgeSpan N a b i j) (c : Fin 4) : p.1 c ≠ N + 1 := by
  obtain ⟨h0, h1, h2⟩ := hp
  have := weight_add hab h0
  rcases eq_or_ne c a with rfl | hca
  · omega
  rcases eq_or_ne c b with rfl | hcb
  · omega
  · rw [h0 c hca hcb]
    omega

end Point

namespace State

/-- The set `P` is a component of the other side that consists, on each pair of corners of the
class `e`, of the points with weights from `i` to `j`. -/
structure IsSpan (Q : State g N) (P : τ → Set (Point N)) (e : g.EndPair) (i j : ℕ) : Prop where
  /-- The pairs of the class have two different corners. -/
  ne : ∀ t a b, g.endPair (t, a, b) = e → a ≠ b
  /-- The interval does not start at a corner. -/
  one_le : 1 ≤ i
  /-- The interval is not empty. -/
  le : i ≤ j
  /-- The interval does not end at a corner. -/
  le_order : j ≤ N
  /-- The points are not coloured. -/
  notMem : ∀ t p, p ∈ P t → p ∉ Q.pts t
  /-- Each point lies on a pair of the class. -/
  exists_mem : ∀ t p, p ∈ P t → ∃ a b, g.endPair (t, a, b) = e ∧ p ∈ Point.edgeSpan N a b i j
  /-- The intervals belong to the set. -/
  subset : ∀ t a b, g.endPair (t, a, b) = e → Point.edgeSpan N a b i j ⊆ P t
  /-- The points next to the intervals are coloured. -/
  mem_pts : ∀ t a b (p : Point N), g.endPair (t, a, b) = e →
    (∀ c, c ≠ a → c ≠ b → p.1 c = 0) → p.1 b + 1 = i ∨ p.1 b = j + 1 → p ∈ Q.pts t
  /-- An interval is a component on the boundary of its tetrahedron. -/
  conn : ∀ t a b (p q : Point N), g.endPair (t, a, b) = e → p ∈ Point.edgeSpan N a b i j →
    Q.dual.Conn t p q → q ∈ Point.edgeSpan N a b i j

/-- Along the pair of corners the points with weights from `i` to `j` are uncoloured ones linked
to `x`, and the next point at either end is coloured. -/
def LinkedSpan (Q : State g N) (x : τ × Point N) (i j : ℕ) (y : τ × Fin 4 × Fin 4) : Prop :=
  ∀ p : Point N, (∀ c, c ≠ y.2.1 → c ≠ y.2.2 → p.1 c = 0) →
    (i ≤ p.1 y.2.2 → p.1 y.2.2 ≤ j → Q.dual.Linked x (y.1, p) ∧ p ∉ Q.pts y.1) ∧
      (p.1 y.2.2 + 1 = i ∨ p.1 y.2.2 = j + 1 → p ∈ Q.pts y.1)

/-- A linked span is one on every copy of its edge. -/
theorem LinkedSpan.of_endPair_eq {Q : State g N} {x : τ × Point N} {i j : ℕ}
    {y₀ y : τ × Fin 4 × Fin 4} (h : Q.LinkedSpan x i j y₀) (hy : g.endPair y = g.endPair y₀) :
    Q.LinkedSpan x i j y := by
  refine (congrArg (Quot.lift (Q.LinkedSpan x i j) fun y z hyz => propext ?_) hy).to_iff.2 h
  clear hy h y₀
  obtain ⟨t, a, b⟩ := y
  obtain ⟨c, hca, hcb, rfl⟩ := hyz
  dsimp only at hca hcb
  set σ := g.vertexMap (t, c)
  have hglue : ∀ p : Point N, p.OnFace c → PointGlued g (t, p) ((g.partner (t, c)).1, p.map σ) :=
    fun p hp => ⟨c, hp, rfl⟩
  have hzero : ∀ p : Point N, (∀ d, d ≠ σ a → d ≠ σ b → (p.map σ).1 d = 0) ↔
      ∀ d, d ≠ a → d ≠ b → p.1 d = 0 := fun p => by
    rw [← σ.forall_congr_right]
    simp only [σ.injective.ne_iff, Point.map_apply]
  constructor
  · intro h p' hp'
    obtain ⟨p, rfl⟩ := (Point.map_injective (N := N) σ).bijective_of_finite.2 p'
    have hpc : p.OnFace c := (hzero p).1 hp' c hca hcb
    obtain ⟨h1, h2⟩ := h p ((hzero p).1 hp')
    simp only [Point.map_apply]
    refine ⟨fun e1 e2 => ?_, fun e => (Q.mem_map (t, c) p hpc).1 (h2 e)⟩
    obtain ⟨hl, hX⟩ := h1 e1 e2
    exact ⟨.trans _ _ _ hl (.rel _ _ (.inr (hglue p hpc))),
      fun e => hX ((Q.mem_map (t, c) p hpc).2 e)⟩
  · intro h p hp
    have hpc : p.OnFace c := hp c hca hcb
    have := h (p.map σ) ((hzero p).2 hp)
    simp only [Point.map_apply] at this
    refine ⟨fun e1 e2 => ?_, fun e => (Q.mem_map (t, c) p hpc).2 (this.2 e)⟩
    obtain ⟨hl, hX⟩ := this.1 e1 e2
    exact ⟨.trans _ _ _ hl (.symm _ _ (.rel _ _ (.inr (hglue p hpc)))),
      fun e => hX ((Q.mem_map (t, c) p hpc).1 e)⟩

variable {Q : State g N} {x₀ : τ × Point N}

/-- Where a component of the other side lies on gaps of edges, connected points have their edge
in common and what is between them joins them. -/
theorem conn_edge_of_between (hinner : ∀ t p, Q.dual.Linked x₀ (t, p) → ∀ a, p.1 a ≠ N + 1)
    (hbetween : ∀ t p q, Q.dual.Linked x₀ (t, p) → Q.dual.Conn t p q →
      ∃ u v, (u = p ∧ v = q ∨ u = q ∧ v = p) ∧ Point.Between u u v ∧
        ∀ w, Point.Between u w v → Q.dual.Conn t u w)
    {t : τ} {p q : Point N} {a b : Fin 4} (hl : Q.dual.Linked x₀ (t, p))
    (hc : Q.dual.Conn t p q) (hab : a ≠ b) (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) :
    (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧ ∀ w : Point N, (∀ c, c ≠ a → c ≠ b → w.1 c = 0) →
      (p.1 b ≤ w.1 b ∧ w.1 b ≤ q.1 b ∨ q.1 b ≤ w.1 b ∧ w.1 b ≤ p.1 b) → Q.dual.Conn t p w := by
  obtain ⟨u, v, huv, ⟨a', b', hab', h0', -⟩, hint⟩ := hbetween t p q hl hc
  have hp' : ∀ c, c ≠ a' → c ≠ b' → p.1 c = 0 ∧ q.1 c = 0 := fun c h1 h2 => by
    obtain ⟨hu, -, hv⟩ := h0' c h1 h2
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  have hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := by
    rcases Point.eq_or_swap_of_inner (hinner t p hl) hab h0 fun c h1 h2 => (hp' c h1 h2).1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [fun c h1 h2 => (hp' c h1 h2).2, fun c h1 h2 => (hp' c h2 h1).2]
  refine ⟨hq, fun w hw hwb => ?_⟩
  have := Point.weight_add hab h0
  have := Point.weight_add hab hq
  have := Point.weight_add hab hw
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hwb with hwb | hwb
  · exact hint w ⟨a, b, hab, fun c h1 h2 => ⟨h0 c h1 h2, hw c h1 h2, hq c h1 h2⟩, hwb⟩
  · exact hint w ⟨b, a, hab.symm, fun c h1 h2 => ⟨h0 c h2 h1, hw c h2 h1, hq c h2 h1⟩,
      by omega, by omega⟩
  · exact hc.trans (hint w ⟨b, a, hab.symm,
      fun c h1 h2 => ⟨hq c h2 h1, hw c h2 h1, h0 c h2 h1⟩, by omega, by omega⟩)
  · exact hc.trans (hint w ⟨a, b, hab, fun c h1 h2 => ⟨hq c h1 h2, hw c h1 h2, h0 c h1 h2⟩, hwb⟩)

/-- A component on gaps of edges meets the edge of each of its points in a linked span. -/
theorem exists_linkedSpan {t₀ : τ} {p₀ : Point N} (hp₀ : p₀ ∉ Q.pts t₀)
    (hinner : ∀ t p, Q.dual.Linked (t₀, p₀) (t, p) → ∀ a, p.1 a ≠ N + 1)
    (hbetween : ∀ t p q, Q.dual.Linked (t₀, p₀) (t, p) → Q.dual.Conn t p q →
      ∃ u v, (u = p ∧ v = q ∨ u = q ∧ v = p) ∧ Point.Between u u v ∧
        ∀ w, Point.Between u w v → Q.dual.Conn t u w) :
    ∃ a b i j, a ≠ b ∧ 1 ≤ i ∧ j ≤ N ∧ p₀ ∈ Point.edgeSpan N a b i j ∧
      Q.LinkedSpan (t₀, p₀) i j (t₀, a, b) := by
  have hl₀ : Q.dual.Linked (t₀, p₀) (t₀, p₀) := .refl _
  have hlink : ∀ {q : Point N}, Q.dual.Conn t₀ p₀ q → Q.dual.Linked (t₀, p₀) (t₀, q) :=
    fun hc => .rel _ _ (.inl ⟨rfl, hc⟩)
  obtain ⟨a₀, b₀, hab₀, hz₀⟩ : ∃ a b, a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → p₀.1 c = 0 := by
    obtain ⟨a, b, h⟩ := p₀.2.2
    have key : ∀ a b : Fin 4, ∃ a' b', a' ≠ b' ∧ ∀ c, c ≠ a' → c ≠ b' → c ≠ a ∧ c ≠ b := by decide
    obtain ⟨a', b', hab, hsub⟩ := key a b
    exact ⟨a', b', hab, fun c h1 h2 => h c (hsub c h1 h2).1 (hsub c h1 h2).2⟩
  obtain ⟨qi, hqi, hmin⟩ := exists_min_image {q | Q.dual.Conn t₀ p₀ q} (fun q => q.1 b₀)
    (toFinite _) ⟨p₀, Q.dual.conn_refl hp₀⟩
  obtain ⟨qj, hqj, hmax⟩ := exists_max_image {q | Q.dual.Conn t₀ p₀ q} (fun q => q.1 b₀)
    (toFinite _) ⟨p₀, Q.dual.conn_refl hp₀⟩
  obtain ⟨hi0, hqi'⟩ := conn_edge_of_between hinner hbetween hl₀ hqi hab₀ hz₀
  obtain ⟨hj0, hqj'⟩ := conn_edge_of_between hinner hbetween hl₀ hqj hab₀ hz₀
  set i := qi.1 b₀
  set j := qj.1 b₀
  have hi1 : 1 ≤ i := by
    have := Point.weight_add hab₀ hi0
    by_contra e
    exact hinner t₀ qi (hlink hqi) a₀ (by omega)
  have hjN : j ≤ N := by
    have := qj.le_succ b₀
    by_contra e
    exact hinner t₀ qj (hlink hqj) b₀ (by omega)
  refine ⟨a₀, b₀, i, j, hab₀, hi1, hjN, ⟨hz₀, hmin p₀ (Q.dual.conn_refl hp₀),
    hmax p₀ (Q.dual.conn_refl hp₀)⟩, fun p hp => ?_⟩
  dsimp only at hp ⊢
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
  · have hc : Q.dual.Conn t₀ p₀ p := by
      rcases le_total (p.1 b₀) (p₀.1 b₀) with e | e
      exacts [hqi' p hp (.inr ⟨h1, e⟩), hqj' p hp (.inl ⟨e, h2⟩)]
    exact ⟨hlink hc, hc.2.1⟩
  · by_contra hX
    rcases h1 with h1 | h1
    · have := hmin p (hqi.trans (Q.dual.conn_of_adj
        (Point.adj_of_weight hab₀ hp hi0 h1.symm).symm hqi.2.1 hX))
      omega
    · have := hmax p (hqj.trans (Q.dual.conn_of_adj
        (Point.adj_of_weight hab₀ hj0 hp h1) hqj.2.1 hX))
      omega

/-- **A vanishing step colours a component that runs along one edge.** -/
theorem IsVanishing.exists_span {Q Q' : State g N} (h : Q.IsVanishing Q') :
    ∃ (P : τ → Set (Point N)) (hP : IsGlueInvariant g P) (e : g.EndPair) (i j : ℕ),
      Q.IsSpan P e i j ∧ Q' = Q.fill P hP := by
  obtain ⟨⟨t₀, p₀⟩, hp₀, hinner, hbetween, P, hP, hmemP, rfl⟩ := h
  set Lk : τ × Point N → Prop := fun u => Q.dual.Linked (t₀, p₀) u
  have hl₀ : Lk (t₀, p₀) := .refl _
  obtain ⟨a₀, b₀, i, j, hab₀, hi1, hjN, hp₀s, hgood₀⟩ := exists_linkedSpan hp₀ hinner hbetween
  have hgood : ∀ x, g.endPair x = g.endPair (t₀, a₀, b₀) → Q.LinkedSpan (t₀, p₀) i j x :=
    fun _ hx => hgood₀.of_endPair_eq hx
  have hne : ∀ t a b, g.endPair (t, a, b) = g.endPair (t₀, a₀, b₀) → a ≠ b := fun t a b e h =>
    hab₀ ((g.isVertexPair_iff_of_eq e).1 h)
  -- it is the whole component
  set S : τ × Point N → Prop := fun u => ∃ a b, g.endPair (u.1, a, b) = g.endPair (t₀, a₀, b₀) ∧
    u.2 ∈ Point.edgeSpan N a b i j
  have hS : ∀ {t a b} {p : Point N}, g.endPair (t, a, b) = g.endPair (t₀, a₀, b₀) →
      p ∈ Point.edgeSpan N a b i j → Lk (t, p) ∧ p ∉ Q.pts t := fun he hp =>
    (hgood _ he _ hp.1).1 hp.2.1 hp.2.2
  have hconn : ∀ {t a b} {p q : Point N}, g.endPair (t, a, b) = g.endPair (t₀, a₀, b₀) →
      p ∈ Point.edgeSpan N a b i j → Q.dual.Conn t p q → q ∈ Point.edgeSpan N a b i j := by
    intro t a b p q he hp hc
    have hab := hne t a b he
    obtain ⟨hq, hw⟩ := conn_edge_of_between hinner hbetween (hS he hp).1 hc hab hp.1
    obtain ⟨hp1, hp2⟩ := hp.2
    refine ⟨hq, ?_, ?_⟩
    · by_contra e
      obtain ⟨w, hw0, hwb⟩ := Point.exists_of_weight (N := N) hab (k := i - 1) (by omega)
      exact (hw w hw0 (.inr ⟨by omega, by omega⟩)).2.1
        ((hgood _ he w hw0).2 (.inl (show w.1 b + 1 = i by omega)))
    · by_contra e
      obtain ⟨w, hw0, hwb⟩ := Point.exists_of_weight (N := N) hab (k := j + 1) (by omega)
      exact (hw w hw0 (.inl ⟨by omega, by omega⟩)).2.1
        ((hgood _ he w hw0).2 (.inr hwb))
  have hglued : ∀ {u w}, S u → PointGlued g u w → S w := by
    rintro ⟨t, p⟩ w ⟨a, b, he, hp⟩ ⟨c, hc, rfl⟩
    dsimp only at he hp
    have hab := hne t a b he
    have hin := Point.inner_of_mem_edgeSpan hab hi1 hjN hp
    have := Point.weight_add hab hp.1
    have hca : c ≠ a := fun e => hin b (by
      subst e
      change p.1 c = 0 at hc
      omega)
    have hcb : c ≠ b := fun e => hin a (by
      subst e
      change p.1 c = 0 at hc
      omega)
    exact ⟨_, _, (g.endPair_map hca hcb).trans he, Point.map_mem_edgeSpan.2 hp⟩
  have hstep : ∀ u w, (u.1 = w.1 ∧ Q.dual.Conn u.1 u.2 w.2 ∨ PointGlued g u w) → (S u ↔ S w) := by
    rintro ⟨t, p⟩ ⟨t', q⟩ (⟨h1, hc⟩ | hg)
    · obtain rfl : t = t' := h1
      exact ⟨fun ⟨a, b, he, hp⟩ => ⟨a, b, he, hconn he hp hc⟩,
        fun ⟨a, b, he, hp⟩ => ⟨a, b, he, hconn he hp hc.symm⟩⟩
    · refine ⟨fun h => hglued h hg, fun h => hglued h ?_⟩
      obtain ⟨c, hc, e⟩ := hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨(g.partner (t, c)).2, g.vertexMap_self (t, c) ▸ Point.onFace_map_iff.2 hc, ?_⟩
      rw [Prod.mk.eta, g.partner_partner, g.vertexMap_partner, Point.map_inv_map]
  have hall : ∀ u, Lk u → S u := by
    have h₀ : S (t₀, p₀) := ⟨a₀, b₀, rfl, hp₀s⟩
    have : ∀ u w, Q.dual.Linked u w → (S u ↔ S w) := fun u w hl => by
      induction hl with
      | rel u w e => exact hstep u w e
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun u hu => (this _ u hu).1 h₀
  refine ⟨P, hP, g.endPair (t₀, a₀, b₀), i, j,
    ⟨hne, hi1, hp₀s.2.1.trans hp₀s.2.2, hjN,
      fun t p hp => ((hmemP t p).1 hp).2, fun t p hp => hall (t, p) ((hmemP t p).1 hp).1,
      fun t a b he p hp => (hmemP t p).2 (hS he hp), fun t a b p he h0 hb => (hgood _ he p h0).2 hb,
      fun t a b p q he hp hc => hconn he hp hc⟩, rfl⟩

namespace IsSpan

variable {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair} {i j : ℕ} (h : Q.IsSpan P e i j)
include h

/-- A point of the component takes its component along. -/
theorem mem_of_conn {t : τ} {p q : Point N} (hp : p ∈ P t) (hc : Q.dual.Conn t p q) : q ∈ P t := by
  obtain ⟨a, b, he, hp'⟩ := h.exists_mem t p hp
  exact h.subset t a b he (h.conn t a b p q he hp' hc)

/-- In the two faces at its edge an interval is one region of the other side. -/
theorem dual_rel_iff {t : τ} {a b c : Fin 4} (he : g.endPair (t, a, b) = e) (hca : c ≠ a)
    (hcb : c ≠ b) {p q : Point N} (hp : p ∈ Point.edgeSpan N a b i j) :
    Q.dual.rel (t, c) p q ↔ q ∈ Point.edgeSpan N a b i j := by
  refine ⟨fun hr => h.conn t a b p q he hp (Q.dual.conn_of_rel hr), fun hq => ?_⟩
  have hab := h.ne t a b he
  have hX : ∀ r ∈ Point.edgeSpan N a b i j, r.OnFace c ∧ r ∈ Q.dual.pts t := fun r hr =>
    ⟨hr.1 c hca hcb, h.notMem t r (h.subset t a b he hr)⟩
  suffices key : ∀ n, ∀ u ∈ Point.edgeSpan N a b i j, ∀ v ∈ Point.edgeSpan N a b i j,
      v.1 b = u.1 b + n → Q.dual.rel (t, c) u v by
    rcases le_total (p.1 b) (q.1 b) with e | e
    · exact key (q.1 b - p.1 b) p hp q hq (by omega)
    · exact Q.dual.rel_symm _ _ _ (key (p.1 b - q.1 b) q hq p hp (by omega))
  intro n
  induction n with
  | zero =>
    intro u hu v hv e
    rw [Point.eq_of_edge hab hv.1 hu.1 e]
    exact Q.dual.rel_refl _ _ (hX u hu).1 (hX u hu).2
  | succ n ih =>
    intro u hu v hv e
    obtain ⟨w, hw0, hwb⟩ := Point.exists_of_weight (N := N) hab
      (k := u.1 b + n) (by have := v.le_succ b; omega)
    have hw : w ∈ Point.edgeSpan N a b i j := by
      have := hu.2
      have := hv.2
      exact ⟨hw0, by omega, by omega⟩
    exact Q.dual.rel_trans _ _ _ _ (ih u hu w hw hwb) (Q.dual.rel_adj _ _ _ (hX w hw).1 (hX v hv).1
      (Point.adj_of_weight hab hw0 hv.1 (by omega)) (hX w hw).2 (hX v hv).2)

end IsSpan

end State

end NormalSurfaces
