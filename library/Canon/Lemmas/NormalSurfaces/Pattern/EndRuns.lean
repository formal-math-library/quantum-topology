/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.Pattern.EndMove

/-!
# Moving the end of a run by several places

Filling the points strictly between a coloured and an uncoloured point of an edge, none of them
coloured, moves the end of a run one place after another, when no two of them are glued and the
uncoloured point is glued to none of them.

* `NormalSurfaces.Point.StrictBetween.of_edge`: strictly between two points of a given edge.
* `NormalSurfaces.State.fill_fill`: filling twice is filling once.
* `NormalSurfaces.State.reflTransGen_endMove`: the chain of moves.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A point strictly between two points of an edge lies on it, between their weights. -/
theorem Point.StrictBetween.of_edge {q y r : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 ∧ r.1 c = 0) (hlt : q.1 b < r.1 b)
    (h : Point.StrictBetween q y r) :
    (∀ c, c ≠ a → c ≠ b → y.1 c = 0) ∧ q.1 b < y.1 b ∧ y.1 b < r.1 b := by
  obtain ⟨u, v, huv, h0', h1, h2⟩ := h
  have hsq := Point.weight_add huv fun c hu hv => (h0' c hu hv).1
  have hsy := Point.weight_add huv fun c hu hv => (h0' c hu hv).2.1
  have hsr := Point.weight_add huv fun c hu hv => (h0' c hu hv).2.2
  have hv : v = b := by
    by_contra e
    by_cases e' : v = a
    · subst e'
      have := Point.weight_add hab fun c ha hb => (h0 c ha hb).1
      have := Point.weight_add hab fun c ha hb => (h0 c ha hb).2
      omega
    · have := (h0 v e' e).2
      omega
  subst hv
  refine ⟨fun c ha hb => ?_, h1, h2⟩
  by_cases hc : c = u
  · subst hc
    have := (h0 c ha hb).1
    omega
  · exact (h0' c hc hb).2.1

namespace State

variable (Q : State g N)

/-- Filling twice is filling once. -/
theorem fill_fill {P P' U : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    (hP' : IsGlueInvariant g P') (hU : IsGlueInvariant g U) (h : ∀ t, U t = P t ∪ P' t) :
    (Q.fill P hP).fill P' hP' = Q.fill U hU := by
  refine le_antisymm ((fill_le_iff _ _).2 ⟨(fill_le_iff _ _).2 ⟨Q.le_fill hU, fun t x hx => ?_⟩,
    fun t x hx => ?_⟩) ((fill_le_iff _ _).2 ⟨(Q.le_fill hP).trans (le_fill _ hP'),
    fun t x hx => ?_⟩)
  · exact (Q.mem_fill_pts hU).2 (.inr (h t ▸ .inl hx))
  · exact (Q.mem_fill_pts hU).2 (.inr (h t ▸ .inr hx))
  · rcases (h t ▸ hx : x ∈ P t ∪ P' t) with e | e
    · exact (mem_fill_pts _ hP').2 (.inl ((Q.mem_fill_pts hP).2 (.inr e)))
    · exact (mem_fill_pts _ hP').2 (.inr e)

/-- Filling nothing changes nothing. -/
theorem fill_empty {P : τ → Set (Point N)} (hP : IsGlueInvariant g P) (h : ∀ t, P t = ∅) :
    Q.fill P hP = Q :=
  le_antisymm ((fill_le_iff _ _).2 ⟨le_rfl, fun t x hx => absurd (h t ▸ hx) (Set.notMem_empty x)⟩)
    (Q.le_fill hP)

/-- **Moving the end of a run by several places.**  The points strictly between the coloured `q`
and the uncoloured `r` are uncoloured, no two of them are glued, and `r` is glued to none. -/
theorem reflTransGen_endMove {t : τ} {q r : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 ∧ r.1 c = 0) (hlt : q.1 b < r.1 b)
    (hq : q ∈ Q.pts t) (hr : r ∉ Q.pts t)
    (hbet : ∀ x, Point.StrictBetween q x r → x ∉ Q.pts t)
    (hinj : ∀ x y, Point.StrictBetween q x r → Point.StrictBetween q y r →
      y ∈ pointClass g (t, x) t → y = x)
    (hend : r ∉ gapPoints g t q r t) :
    ReflTransGen (fun R R' : State g N => ∃ (P : τ → Set (Point N)) (h : R.IsEndMove P),
      R' = R.fill P h.1) Q (Q.fill (gapPoints g t q r) (isGlueInvariant_gapPoints t q r)) := by
  induction hn : r.1 b - q.1 b using Nat.strong_induction_on generalizing Q q with
  | _ n ih =>
    have mkBetween : ∀ {u x : Point N}, (∀ c, c ≠ a → c ≠ b → u.1 c = 0) →
        (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → u.1 b < x.1 b → x.1 b < r.1 b →
          Point.StrictBetween u x r :=
      fun hu hx h₁ h₂ => ⟨a, b, hab, fun c ha hb => ⟨hu c ha hb, hx c ha hb, (h0 c ha hb).2⟩,
        h₁, h₂⟩
    have hq0 : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := fun c ha hb => (h0 c ha hb).1
    obtain ⟨x, hqx, hx0, hxb⟩ := Point.exists_adj_of_lt hab hq0
      (show q.1 b < N + 1 by have := r.le_succ b; omega)
    by_cases hxr : x.1 b = r.1 b
    · suffices he : ∀ s, gapPoints g t q r s = ∅ by
        rw [Q.fill_empty (isGlueInvariant_gapPoints t q r) he]
      refine fun s => Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
      simp only [gapPoints, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨z, hz, -⟩ := hy
      obtain ⟨-, h1, h2⟩ := hz.of_edge hab h0 hlt
      omega
    have hxr' : x.1 b < r.1 b := by omega
    have hx : Point.StrictBetween q x r := mkBetween hq0 hx0 (by omega) hxr'
    obtain ⟨x', hxx', hx'0, hx'b⟩ := Point.exists_adj_of_lt hab hx0
      (show x.1 b < N + 1 by have := r.le_succ b; omega)
    have hx'mem : x' ∉ Q.pts t ∧ x' ∉ pointClass g (t, x) t := by
      by_cases e : x'.1 b = r.1 b
      · obtain rfl := Point.eq_of_edge hab hx'0 (fun c ha hb => (h0 c ha hb).2) e
        exact ⟨hr, fun e' => hend (Set.mem_iUnion₂.2 ⟨x, hx, e'⟩)⟩
      · have hx' : Point.StrictBetween q x' r := mkBetween hq0 hx'0 (by omega) (by omega)
        refine ⟨hbet x' hx', fun e' => ?_⟩
        have := congrArg (fun z : Point N => z.1 b) (hinj x x' hx hx' e')
        simp at this
        omega
    have hmove : Q.IsEndMove (pointClass g (t, x)) := by
      refine ⟨isGlueInvariant_pointClass _, fun s y hy => ?_⟩
      obtain ⟨σ, rfl, -, -, hσ⟩ := exists_map_of_mem_pointClass hx hy
      refine ⟨fun e => hbet x hx ((Q.mem_iff_of_mem_pointClass hy).1 e), fun c => ?_,
        q.map σ, x'.map σ, hqx.symm.map σ, hxx'.map σ,
        (Q.mem_iff_of_mem_pointClass (hσ q hqx.symm)).2 hq,
        fun e => hx'mem.1 ((Q.mem_iff_of_mem_pointClass (hσ x' hxx')).1 e), fun e => hx'mem.2 ?_⟩
      · obtain ⟨u, v, huv, h0', h1, h2⟩ := hx
        refine Point.Between.inner ⟨u, v, huv, h0', h1.le, h2.le⟩
          (fun e => by subst e; omega) (fun e => by subst e; omega) (σ.symm c)
      · exact EqvGen.trans _ _ _ e (EqvGen.symm _ _ (hσ x' hxx'))
    set Q' := Q.fill (pointClass g (t, x)) hmove.1
    refine .head ⟨_, hmove, rfl⟩ ?_
    have hsub : ∀ y, Point.StrictBetween x y r → Point.StrictBetween q y r := by
      intro y hy
      obtain ⟨hy0, h1, h2⟩ := hy.of_edge hab (fun c ha hb => ⟨hx0 c ha hb, (h0 c ha hb).2⟩) hxr'
      exact mkBetween hq0 hy0 (by omega) h2
    have hnot : ∀ y, Point.StrictBetween x y r → y ∉ pointClass g (t, x) t := fun y hy e => by
      have := hinj x y hx (hsub y hy) e
      subst this
      exact (Point.strictBetween_iff.1 hy).2.1 rfl
    have key := ih (r.1 b - x.1 b) (by omega) Q' (q := x)
      (fun c ha hb => ⟨hx0 c ha hb, (h0 c ha hb).2⟩) hxr'
      ((Q.mem_fill_pts hmove.1).2 (.inr (mem_pointClass_self _)))
      (fun e => ((Q.mem_fill_pts hmove.1).1 e).elim hr
        fun e => hend (Set.mem_iUnion₂.2 ⟨x, hx, e⟩))
      (fun y hy e => ((Q.mem_fill_pts hmove.1).1 e).elim (hbet y (hsub y hy)) (hnot y hy))
      (fun y z hy hz => hinj y z (hsub y hy) (hsub z hz))
      (fun e => hend ((Set.iUnion₂_mono' fun y hy => ⟨y, hsub y hy, subset_rfl⟩) e)) rfl
    have hU : ∀ s, gapPoints g t q r s = pointClass g (t, x) s ∪ gapPoints g t x r s := by
      intro s
      refine Set.Subset.antisymm (fun y hy => ?_) (Set.union_subset
        (fun y hy => Set.mem_iUnion₂.2 ⟨x, hx, hy⟩)
        (Set.iUnion₂_mono' fun y hy => ⟨y, hsub y hy, subset_rfl⟩))
      simp only [gapPoints, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨z, hz, hy⟩ := hy
      by_cases e : z = x
      · exact .inl (e ▸ hy)
      · obtain ⟨hz0, h1, h2⟩ := hz.of_edge hab h0 hlt
        exact .inr (Set.mem_iUnion₂.2 ⟨z, mkBetween hx0 hz0
          (lt_of_le_of_ne (by omega) fun h => e (Point.eq_of_edge hab hz0 hx0 h.symm)) h2, hy⟩)
    rwa [Q.fill_fill hmove.1 _ (isGlueInvariant_gapPoints t q r) hU] at key

end State

end NormalSurfaces
