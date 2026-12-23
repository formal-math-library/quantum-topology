/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Restrict

/-!
# Points along the edges

Two neighbours lie on a face, the weights of a point at the ends of its edge add up to `N + 1`,
and in a closed state the interval between two joined points of an edge lies in their component:
`NormalSurfaces.State.IsClosed.conn_of_between`.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- The weights of a point at the ends of its edge add up to `N + 1`. -/
theorem weight_add {p : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) : p.1 a + p.1 b = N + 1 :=
  (Finset.sum_pair hab).symm.trans <| (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact h0 c hc.1 hc.2).trans p.2.1

/-- A point before the end of an edge has a successor on it. -/
theorem exists_adj_of_lt {p : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hlt : p.1 b < N + 1) :
    ∃ s : Point N, p.Adj s ∧ (∀ c, c ≠ a → c ≠ b → s.1 c = 0) ∧ s.1 b = p.1 b + 1 := by
  have hsum := weight_add hab h0
  refine ⟨⟨fun c => if c = a then p.1 a - 1 else if c = b then p.1 b + 1 else 0, ?_, a, b,
    fun c hca hcb => by simp [hca, hcb]⟩, ⟨a, b, hab, fun c hca hcb => ⟨h0 c hca hcb, ?_⟩, ?_, ?_⟩,
    fun c hca hcb => by simp [hca, hcb], by simp [hab.symm]⟩
  · rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun c _ hc => ?_, Finset.sum_pair hab]
    · simp only [if_true, if_neg hab.symm]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [hc.1, hc.2]
  · simp [hca, hcb]
  · simp only [if_true]
    omega
  · simp [hab.symm]

/-- Two points of one edge with the same weight at one of its ends are equal. -/
theorem eq_of_edge {p q : Point N} {a b : Fin 4} (hab : a ≠ b)
    (hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0)
    (h : p.1 b = q.1 b) : p = q := by
  refine Subtype.ext (funext fun c => ?_)
  by_cases hb : c = b
  · rw [hb, h]
  by_cases ha : c = a
  · have := weight_add hab hp
    have := weight_add hab hq
    subst ha
    omega
  · rw [hp c ha hb, hq c ha hb]

/-- The neighbours of a point inside an edge lie on every face on which it lies. -/
theorem OnFace.of_adj {f : Fin 4} {p q : Point N} (hp : p.OnFace f) (h : p.Adj q)
    (hinner : ∀ a, p.1 a ≠ N + 1) : q.OnFace f := by
  obtain ⟨a, b, hab, h0, ha, hb⟩ := h
  have hpb : p.1 b ≠ 0 := by
    intro e
    have := weight_add hab fun c h h' => (h0 c h h').1
    exact hinner a (by omega)
  refine (h0 f (fun e => ?_) fun e => hpb ?_).2
  · rw [← e, hp] at ha
    omega
  · rw [← e]
    exact hp

/-- A point strictly inside an interval of an edge is no corner. -/
theorem Between.inner {p q r : Point N} (h : Between p q r) (hp : p ≠ q) (hr : r ≠ q) :
    ∀ a, q.1 a ≠ N + 1 := by
  obtain ⟨a, b, hab, h0, hle, hle'⟩ := h
  have hpb : p.1 b < q.1 b := lt_of_le_of_ne hle fun e =>
    hp (eq_of_edge hab (fun c h h' => (h0 c h h').1) (fun c h h' => (h0 c h h').2.1) e)
  have hrb : q.1 b < r.1 b := lt_of_le_of_ne hle' fun e =>
    hr (eq_of_edge hab (fun c h h' => (h0 c h h').2.1) (fun c h h' => (h0 c h h').2.2) e).symm
  have hsum := weight_add hab fun c h h' => (h0 c h h').2.1
  have := r.le_succ b
  intro c hc
  by_cases hca : c = a
  · subst hca; omega
  by_cases hcb : c = b
  · subst hcb; omega
  rw [(h0 c hca hcb).2.1] at hc
  omega

/-- Two neighbours lie on one face. -/
theorem Adj.exists_onFace {p q : Point N} (h : p.Adj q) : ∃ a, p.OnFace a ∧ q.OnFace a := by
  obtain ⟨a, b, -, h0, -⟩ := h
  have key : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := key a b
  exact ⟨c, h0 c hca hcb⟩

end Point

namespace State

variable (Q : State g N)

/-- Coloured neighbours are joined. -/
theorem conn_of_adj {t : τ} {p q : Point N} (h : p.Adj q) (hp : p ∈ Q.pts t) (hq : q ∈ Q.pts t) :
    Q.Conn t p q := by
  obtain ⟨c, hpc, hqc⟩ := h.exists_onFace
  exact Q.conn_of_rel (Q.rel_adj (t, c) p q hpc hqc h hp hq)

variable {Q}

/-- **In a closed state the interval between two joined points of an edge lies in their
component.** -/
theorem IsClosed.conn_of_between (hQ : Q.IsClosed) {t : τ} {p q r : Point N}
    (h : Q.Conn t p r) (hb : Point.Between p q r) : Q.Conn t p q := by
  obtain ⟨a, b, hab, h0, hle, hle'⟩ := hb
  suffices ∀ n, ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → p.1 b ≤ x.1 b →
      x.1 b ≤ q.1 b → q.1 b = x.1 b + n → Q.Conn t p x → Q.Conn t p q from
    this (q.1 b - p.1 b) p (fun c h h' => (h0 c h h').1) le_rfl hle (by omega) (Q.conn_refl h.1)
  intro n
  induction n with
  | zero =>
    intro x hx _ _ hn hcx
    rwa [Point.eq_of_edge hab (fun c h h' => (h0 c h h').2.1) hx hn]
  | succ n ih =>
    intro x hx hpx hxq hn hcx
    obtain ⟨s, hadj, hs0, hsb⟩ := Point.exists_adj_of_lt hab hx
      (by have := q.le_succ b; omega)
    have hs : s ∈ Q.pts t := hQ t p s r h
      ⟨a, b, hab, fun c h h' => ⟨(h0 c h h').1, hs0 c h h', (h0 c h h').2.2⟩, by omega, by omega⟩
    exact ih s hs0 (by omega) (by omega) (by omega) (hcx.trans (Q.conn_of_adj hadj hcx.2.1 hs))

end State

end NormalSurfaces
