/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.Pattern.Closure
import Canon.Lemmas.NormalSurfaces.Pattern.NoShort
import Canon.Lemmas.NormalSurfaces.Shrink.Full
import Canon.Lemmas.NormalSurfaces.Shrink.Steps

/-!
# Climbing from an open state to its closure

From an open state finitely many fills of short gaps, each of which keeps the state open, lead to
its closure; and when the closure is full, only runs from corners are left on the other side.

## Main results

* `NormalSurfaces.State.IsOpen.exists_climb`: the chain of fills.
* `NormalSurfaces.State.IsFull.exists_zone`: an uncoloured point has an uncoloured run to a
  corner.
* `NormalSurfaces.State.IsFull.corner_eq`: two points of one uncoloured region of a face have
  runs to the same corner.
* `NormalSurfaces.State.IsFull.hasCornerZones`: an open full state has corner zones only.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

variable {Q : State g N}

/-- Filling a gap keeps a state open. -/
theorem IsOpen.fillGap (hQ : Q.IsOpen) {t : τ} {p r : Point N} (h : Q.IsGap t p r) :
    (Q.fillGap t p r).IsOpen :=
  hQ.fill (isGlueInvariant_gapPoints t p r) fun _ _ _ hxy _ hy hx =>
    ((Q.mem_fill_pts _).1 (h.mem_fillGap_of_adj hx hxy)).resolve_left hy

/-- A state with a short gap filled stays below the closure. -/
theorem fillGap_le_cl {R : State g N} (hR : R ≤ Q.cl) {t : τ} {p r : Point N}
    (h : R.IsShort t p r) : R.fillGap t p r ≤ Q.cl := by
  refine (R.fill_le_iff _).2 ⟨hR, fun s x hx => ?_⟩
  simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨q, hq, hx⟩ := hx
  exact (Q.cl.mem_iff_of_mem_pointClass hx).2
    (Q.isClosed_cl t p q r (h.2.mono hR) (Point.strictBetween_iff.1 hq).1)

/-- In an open state the other side has no short gap. -/
theorem IsOpen.not_isShort_dual (hQ : Q.IsOpen) (t : τ) (p r : Point N) :
    ¬ Q.dual.IsShort t p r :=
  IsClosed.not_isShort hQ t p r

/-- **From an open state short fills lead to the closure**, through open states. -/
theorem IsOpen.exists_climb [Finite τ] (hQ : Q.IsOpen) :
    Relation.ReflTransGen (fun R R' : State g N => R.IsOpen ∧ R.ShortFill R') Q Q.cl := by
  suffices H : ∀ n, ∀ R : State g N, R.weight = n → R.IsOpen → Q ≤ R → R ≤ Q.cl →
      Relation.ReflTransGen (fun R R' : State g N => R.IsOpen ∧ R.ShortFill R') R Q.cl from
    H _ Q rfl hQ le_rfl Q.le_cl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro R hn hRo hQR hRcl
    by_cases hc : R.IsClosed
    · rw [hRcl.antisymm (cl_le hc hQR)]
    obtain ⟨t, p, r, hs | hs⟩ := exists_isShort_of_not_isClosed hc
    · refine Relation.ReflTransGen.head ⟨hRo, t, p, r, hs, rfl⟩
        (ih _ (hn ▸ weight_fillGap_lt hs.1) _ rfl (hRo.fillGap hs.1)
          (hQR.trans (R.le_fill _)) (fillGap_le_cl hRcl hs))
    · exact absurd hs (hRo.not_isShort_dual t p r)

/-- Uncoloured points between two uncoloured points make the two joined on that side. -/
theorem conn_dual_of_forall_between {t : τ} {p r : Point N} {a b : Fin 4} (hab : a ≠ b)
    (hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hr : ∀ c, c ≠ a → c ≠ b → r.1 c = 0)
    (hle : p.1 b ≤ r.1 b) (h : ∀ q, Point.Between p q r → q ∉ Q.pts t) :
    Q.dual.Conn t p r := by
  suffices H : ∀ k, ∀ s : Point N, (∀ c, c ≠ a → c ≠ b → s.1 c = 0) → r.1 b = s.1 b + k →
      p.1 b ≤ s.1 b → Q.dual.Conn t s r from H (r.1 b - p.1 b) p hp (by omega) le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs hk hps
    rw [Point.eq_of_edge hab hs hr hk.symm]
    exact Q.dual.conn_refl (h r ⟨a, b, hab, fun c h h' => ⟨hp c h h', hr c h h', hr c h h'⟩,
      hle, le_rfl⟩)
  | succ k ih =>
    intro s hs hk hps
    obtain ⟨u, hadj, hu, hub⟩ := Point.exists_adj_of_lt hab hs (by have := r.le_succ b; omega)
    refine (Q.dual.conn_of_adj hadj ?_ ?_).trans (ih u hu (by omega) (by omega))
    · exact h s ⟨a, b, hab, fun c h h' => ⟨hp c h h', hs c h h', hr c h h'⟩, hps, by omega⟩
    · exact h u ⟨a, b, hab, fun c h h' => ⟨hp c h h', hu c h h', hr c h h'⟩, by omega, by omega⟩

/-- In a full state an uncoloured point has an uncoloured run to a corner. -/
theorem IsFull.exists_zone (hQ : Q.IsFull) {t : τ} {p : Point N} (hp : p ∉ Q.pts t) :
    ∃ a, 0 < p.1 a ∧ ∀ q, Point.Between (Point.corner N a) q p → q ∉ Q.pts t := by
  by_cases hcor : ∃ a, p.1 a = N + 1
  · obtain ⟨a, ha⟩ := hcor
    refine ⟨a, by omega, fun q hq hqQ => hp ?_⟩
    obtain ⟨x, y, hxy, h0, hle, hle'⟩ := hq
    have hc : ∀ c, c ≠ a → p.1 c = 0 := fun c hc => by
      have h := p.2.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha] at h
      have h' : ∑ d ∈ Finset.univ.erase a, p.1 d = 0 := by omega
      exact Finset.sum_eq_zero_iff.1 h' c (by simp [hc])
    have hpa : p = Point.corner N a := Subtype.ext (funext fun c => by
      rcases eq_or_ne c a with rfl | h
      · simp [Point.corner, ha]
      · simp [Point.corner, hc c h, h])
    rwa [← Point.eq_of_edge hxy (fun c h h' => (h0 c h h').2.1) (fun c h h' => (h0 c h h').2.2)
      (le_antisymm hle' (by rw [hpa]; exact hle))]
  push Not at hcor
  obtain ⟨a, b, h0⟩ := p.2.2
  have hab : a ≠ b := fun e => by
    subst e
    exact hcor a ((Finset.sum_eq_single a (fun c _ hc => h0 c hc hc) (by simp)).symm.trans p.2.1)
  have hpsum := Point.weight_add hab h0
  obtain ⟨hconn, hedge⟩ := hQ.2 t
  obtain ⟨u, hu, hu'⟩ := hedge a b hab
  have husum := Point.weight_add hab hu'
  -- the end on the far side from the central point
  have side : ∀ {a b : Fin 4}, a ≠ b → (∀ c, c ≠ a → c ≠ b → p.1 c = 0) →
      (∀ c, c ≠ a → c ≠ b → u.1 c = 0) → p.1 b ≤ u.1 b →
      ∀ q, Point.Between (Point.corner N a) q p → q ∉ Q.pts t := by
    intro a b hab h0 hu' hle q hq hqQ
    obtain ⟨x, y, hxy, hq0, h1, h2⟩ := hq
    have hsum := Point.weight_add hab h0
    have hpa : 0 < p.1 a := Nat.pos_of_ne_zero fun e => hcor b (by omega)
    have hpb : 0 < p.1 b := Nat.pos_of_ne_zero fun e => hcor a (by omega)
    have key : ∀ x y a b : Fin 4, a ≠ b → x ≠ y → (a = x ∨ a = y) → (b = x ∨ b = y) →
        x = a ∧ y = b ∨ x = b ∧ y = a := by decide
    have mem : ∀ {z}, 0 < p.1 z → z = x ∨ z = y := fun {z} hz => by
      by_contra! hne
      exact hz.ne' (hq0 z hne.1 hne.2).2.2
    have hcor0 : (Point.corner N a).1 a = N + 1 ∧ (Point.corner N a).1 b = 0 := by
      simp [Point.corner, hab.symm]
    have hqq := Point.weight_add hxy fun c h h' => (hq0 c h h').2.1
    have hqb : q.1 b ≤ p.1 b ∧ ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := by
      rcases key x y a b hab hxy (mem hpa) (mem hpb) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h2, fun c h h' => (hq0 c h h').2.1⟩
      · exact ⟨by omega, fun c h h' => (hq0 c h' h).2.1⟩
    exact hp (hQ.1 t q p u (hconn q u hqQ hu)
      ⟨a, b, hab, fun c h h' => ⟨hqb.2 c h h', h0 c h h', hu' c h h'⟩, hqb.1, hle⟩)
  have hne : ∀ c, p.1 c ≠ N + 1 := hcor
  rcases le_total (p.1 b) (u.1 b) with h | h
  · exact ⟨a, by have := hne b; omega, side hab h0 hu' h⟩
  · exact ⟨b, by have := hne a; omega,
      side hab.symm (fun c h h' => h0 c h' h) (fun c h h' => hu' c h' h) (by omega)⟩

/-- The run from a corner to an uncoloured point joins the two on the other side. -/
theorem conn_dual_corner {t : τ} {a : Fin 4} {p : Point N}
    (ha : ∀ q, Point.Between (Point.corner N a) q p → q ∉ Q.pts t) (hp : 0 < p.1 a) :
    Q.dual.Conn t (Point.corner N a) p := by
  obtain ⟨x, y, h0⟩ := p.2.2
  have key : ∀ x y a : Fin 4, a = x ∨ a = y → ∃ b, b ≠ a ∧ ∀ c, c ≠ a → c ≠ b → c ≠ x ∧ c ≠ y := by
    decide
  obtain ⟨b, hb, hb'⟩ := key x y a (by by_contra! h; exact hp.ne' (h0 a h.1 h.2))
  exact conn_dual_of_forall_between hb.symm
    (fun c h h' => by simp [Point.corner, h]) (fun c h h' => h0 c (hb' c h h').1 (hb' c h h').2)
    (by simp [Point.corner, hb]) ha

/-- **In an open full state two points of one uncoloured region of a face run to one corner.** -/
theorem IsFull.corner_eq (hQ : Q.IsFull) (hopen : Q.IsOpen) {f : τ × Fin 4} {p q : Point N}
    (h : Q.dual.rel f p q) {a b : Fin 4} (hpa : 0 < p.1 a)
    (ha : ∀ x, Point.Between (Point.corner N a) x p → x ∉ Q.pts f.1) (hqb : 0 < q.1 b)
    (hb : ∀ x, Point.Between (Point.corner N b) x q → x ∉ Q.pts f.1) : a = b := by
  by_contra hab
  have hc : Q.dual.Conn f.1 (Point.corner N a) (Point.corner N b) :=
    (conn_dual_corner ha hpa).trans
      ((Q.dual.conn_of_rel (t := f.1) (a := f.2) h).trans (conn_dual_corner hb hqb).symm)
  obtain ⟨u, hu, hu'⟩ := (hQ.2 f.1).2 a b hab
  exact hopen f.1 _ u _ hc ⟨a, b, hab, fun c h h' => ⟨by simp [Point.corner, h], hu' c h h',
    by simp [Point.corner, h']⟩, by simp [Point.corner, Ne.symm hab],
    by simpa [Point.corner] using u.le_succ b⟩ hu

/-- **An open full state leaves only corner zones on the other side.** -/
theorem IsFull.hasCornerZones (hQ : Q.IsFull) (hopen : Q.IsOpen) : Q.HasCornerZones := by
  refine ⟨fun t p hp => ?_, fun f p q h => ?_⟩
  · obtain ⟨a, hpa, ha⟩ := hQ.exists_zone hp
    exact ⟨a, hpa, ha⟩
  · obtain ⟨a, hpa, ha⟩ := hQ.exists_zone (Q.dual.rel_mem' h).2.2.1
    obtain ⟨b, hqb, hb⟩ := hQ.exists_zone (Q.dual.rel_mem' h).2.2.2
    suffices hab : a = b from
      ⟨a, ⟨hpa, ha⟩, hab ▸ ⟨hqb, hb⟩⟩
    exact hQ.corner_eq hopen h hpa ha hqb hb

end State

end NormalSurfaces
