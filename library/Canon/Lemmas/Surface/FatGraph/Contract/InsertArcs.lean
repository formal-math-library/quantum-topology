/-
The pieces of the circles under the pieces of the circles of a collapsed graph.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpVertices
import Canon.Lemmas.Surface.FatGraph.Contract.InsertWord

/-!
# The pieces under the pieces of the circles of a collapsed graph

Under the piece of a circle after a dart of the collapsed graph lie no piece, between two darts
from the tail, or one, or two, when the tail has no other dart and the piece passes the head.

* `Surface.FatGraph.arcCount`: the number of pieces under one.
* `Surface.FatGraph.IsCollapsibleEdge.forwardArc_eq_circleArc`: the insertion takes the piece to
  them.
* `Surface.FatGraph.tailHeight`: a height of the vertices which climbs along the pieces under
  which there is none.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

/-- The number of pieces of the circles of the graph under the piece of a circle of the collapsed
graph after a dart. -/
def arcCount (G : FatGraph) (e d : G.Dart) : ℕ :=
  if G.SameVertex e d then (if G.σ d = e then 1 else 0)
  else if G.σ d = G.τ e ∧ G.σ e = e then 2 else 1

namespace IsCollapsibleEdge

variable (he : G.IsCollapsibleEdge e)

include he

/-- The next dart at the new vertex. -/
theorem collapse_σ_cases (u : (G.collapseEdge he).Dart) :
    (G.SameVertex e u.1 ∧ G.σ u.1 ≠ e ∧ ((G.collapseEdge he).σ u).1 = G.σ u.1) ∨
    (G.SameVertex e u.1 ∧ G.σ u.1 = e ∧ G.σ (G.τ e) ≠ G.τ e ∧
      ((G.collapseEdge he).σ u).1 = G.σ (G.τ e)) ∨
    (G.SameVertex e u.1 ∧ G.σ u.1 = e ∧ G.σ (G.τ e) = G.τ e ∧ G.σ e ≠ e ∧
      ((G.collapseEdge he).σ u).1 = G.σ e) ∨
    (¬ G.SameVertex e u.1 ∧ G.σ u.1 ≠ G.τ e ∧ ((G.collapseEdge he).σ u).1 = G.σ u.1) ∨
    (¬ G.SameVertex e u.1 ∧ G.σ u.1 = G.τ e ∧ G.σ e ≠ e ∧
      ((G.collapseEdge he).σ u).1 = G.σ e) ∨
    (¬ G.SameVertex e u.1 ∧ G.σ u.1 = G.τ e ∧ G.σ e = e ∧ G.σ (G.τ e) ≠ G.τ e ∧
      ((G.collapseEdge he).σ u).1 = G.σ (G.τ e)) := by
  have h₁ : G.σ e ≠ G.τ e := he.apply_ne e (Or.inl rfl)
  have h₂ : G.σ (G.τ e) ≠ e := fun k =>
    he.apply_ne (G.τ e) (Or.inr rfl) (by rw [k, G.τ_τ])
  have hσ : ((G.collapseEdge he).σ u).1 = skipEdge G e G.σ u.1 := rfl
  rw [hσ]
  by_cases k : G.SameVertex e u.1
  · by_cases k' : G.σ u.1 = e
    · by_cases k'' : G.σ (G.τ e) = G.τ e
      · refine Or.inr (Or.inr (Or.inl ⟨k, k', k'', ?_, ?_⟩))
        · exact fun c => he.exists_other.elim (fun j => j c) fun j => j k''
        · unfold skipEdge
          rw [k', if_pos (show G.OnEdge e e from Or.inl rfl), k'',
            if_pos (show G.OnEdge e (G.τ e) from Or.inr rfl), G.τ_τ]
      · refine Or.inr (Or.inl ⟨k, k', k'', ?_⟩)
        unfold skipEdge
        rw [k', if_pos (show G.OnEdge e e from Or.inl rfl),
          if_neg (show ¬ G.OnEdge e (G.σ (G.τ e)) from not_or.2 ⟨h₂, k''⟩)]
    · refine Or.inl ⟨k, k', ?_⟩
      unfold skipEdge
      rw [if_neg]
      rintro (c | c)
      · exact k' c
      · exact he.not_loop ((k.trans (sameVertex_σ _)).trans (c ▸ SameVertex.refl G _))
  · by_cases k' : G.σ u.1 = G.τ e
    · by_cases k'' : G.σ e = e
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, k', k'', ?_, ?_⟩))))
        · exact fun c => he.exists_other.elim (fun j => j k'') fun j => j c
        · unfold skipEdge
          rw [k', if_pos (show G.OnEdge e (G.τ e) from Or.inr rfl), G.τ_τ, k'',
            if_pos (show G.OnEdge e e from Or.inl rfl)]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, k', k'', ?_⟩))))
        unfold skipEdge
        rw [k', if_pos (show G.OnEdge e (G.τ e) from Or.inr rfl), G.τ_τ,
          if_neg (show ¬ G.OnEdge e (G.σ e) from not_or.2 ⟨k'', h₁⟩)]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k, k', ?_⟩)))
      unfold skipEdge
      rw [if_neg]
      rintro (c | c)
      · exact k ((c ▸ (sameVertex_σ u.1).symm :))
      · exact k' c

/-- The piece of a circle after a dart goes over that many pieces. -/
theorem forwardArc_eq_circleArc (u : (G.collapseEdge he).Dart) :
    (collapseInsert he).forwardArc ((collapseInsert he).first u)
        ((collapseInsert he).first ((G.collapseEdge he).σ u)) =
      G.circleArc (G.arcCount e u.1) (G.insertBase e u.1) := by
  set p := collapseInsert he
  set v := (G.collapseEdge he).σ u with hv
  by_cases hends : G.AtEnds e u.1
  swap
  · -- away from the edge
    have hl : ¬ G.SameVertex e u.1 := fun k => hends (Or.inl k)
    have hne : G.σ u.1 ≠ G.τ e := fun k => hends (Or.inr (k ▸ (sameVertex_σ u.1).symm :))
    rw [arcCount, if_neg hl, if_neg fun k => hne k.1]
    have hvv : v.1 = G.σ u.1 := by
      rcases he.collapse_σ_cases u with c | c | c | c | c | c
      exacts [absurd c.1 hl, absurd c.1 hl, absurd c.1 hl, c.2.2, absurd c.2.1 hne,
        absurd c.2.1 hne]
    have hvl : ¬ G.SameVertex e v.1 := fun k => hl (k.trans (hvv ▸ (sameVertex_σ u.1).symm :))
    rw [p.forwardArc_eq, over_first_collapseInsert]
    congr 1
    by_cases hl' : p.lt (p.first u) (p.first v)
    · exfalso
      have ho := p.lt_over _ _ hl'
      rw [over_first_collapseInsert, over_first_collapseInsert, insertBase, if_neg hl, insertBase,
        if_neg hvl] at ho
      rw [← Subtype.ext ho] at hl'
      exact p.lt_irrefl _ hl'
    rw [p.arcLen_of_not_lt hl', over_first_collapseInsert, over_first_collapseInsert, insertBase,
      if_neg hl, insertBase, if_neg hvl, hvv, steps_σ_self]
  have hvends : G.AtEnds e v.1 := (atEnds_skipEdge sameVertex_σ u.1).2 hends
  rw [forwardArc_collapseInsert he hends hvends, ← signedArc_natCast]
  congr 1
  set M := G.steps (G.τ e) (G.τ e)
  set N := G.steps e e
  have hL : ∀ {d : (G.collapseEdge he).Dart}, G.SameVertex e d.1 →
      G.headPos e d.1 = 0 ∧ G.endKey e d.1 = G.steps e d.1 ∧ 0 < G.steps e d.1 ∧
        G.steps e d.1 < N := fun {d} h =>
    ⟨headPos_of_left h, he.endKey_of_left h, steps_pos h,
      steps_lt_self h fun k => d.2 (Or.inl k.symm)⟩
  have hR : ∀ {d : (G.collapseEdge he).Dart}, G.SameVertex (G.τ e) d.1 →
      G.headPos e d.1 = G.steps (G.τ e) d.1 ∧
        G.endKey e d.1 = N + 1 + G.steps (G.τ e) d.1 ∧ 0 < G.steps (G.τ e) d.1 ∧
          G.steps (G.τ e) d.1 < M := fun {d} h => by
    have hl := steps_lt_self h fun k => d.2 (Or.inr k.symm)
    rw [headPos, insertBase_of_right he h, he.endKey_of_right h, Nat.mod_eq_of_lt hl]
    exact ⟨rfl, rfl, steps_pos h, hl⟩
  have hone : ∀ {c d : G.Dart}, G.SameVertex c d → G.σ d = c →
      G.steps c d + 1 = G.steps c c ∨ G.steps c d = G.steps c c := fun {c d} h k => by
    have := steps_σ_right h
    rw [k] at this
    rcases (steps_le_self h).eq_or_lt with j | j
    · exact Or.inr j
    · rw [Nat.mod_eq_of_lt j] at this
      exact Or.inl this.symm
  rcases he.collapse_σ_cases u with ⟨k, k', hσ⟩ | ⟨k, k', k'', hσ⟩ | ⟨k, k', k'', j, hσ⟩ |
    ⟨k, k', hσ⟩ | ⟨k, k', k'', hσ⟩ | ⟨k, k', k'', j, hσ⟩
  · have hc : G.arcCount e u.1 = 0 := by simp [arcCount, k, k']
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hL k
    obtain ⟨b₁, b₂, -, -⟩ := hL (d := v) (hσ ▸ k.trans (sameVertex_σ u.1) :)
    have h := steps_σ_right k
    rw [Nat.mod_eq_of_lt a₄, ← hσ, ← hv] at h
    rw [hc, a₁, b₁, a₂, b₂, if_pos (by omega)]
    simp
  · have hc : G.arcCount e u.1 = 1 := by simp [arcCount, k, k']
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hL k
    obtain ⟨b₁, b₂, -, -⟩ := hR (d := v) (hσ ▸ sameVertex_σ (G.τ e) :)
    have h : G.steps (G.τ e) v.1 = 1 := by rw [hv, hσ, steps_σ_self]
    rw [hc, a₁, b₁, a₂, b₂, if_pos (by omega), h]
    simp
  · have hc : G.arcCount e u.1 = 1 := by simp [arcCount, k, k']
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hL k
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hL (d := v) (hσ ▸ sameVertex_σ e :)
    have hM : M = 1 := by
      have h := steps_σ_self (G.τ e)
      rwa [k''] at h
    have h : G.steps e v.1 = 1 := by rw [hv, hσ, steps_σ_self]
    rw [hc, a₁, b₁, a₂, b₂, if_neg (by omega), hM]
    simp
  · have hc : G.arcCount e u.1 = 1 := by simp [arcCount, k, k']
    have hk := hends.resolve_left k
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hR hk
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hR (d := v) (hσ ▸ hk.trans (sameVertex_σ u.1) :)
    have h := steps_σ_right hk
    rw [Nat.mod_eq_of_lt a₄, ← hσ, ← hv] at h
    rw [hc, a₁, b₁, a₂, b₂, if_pos (by omega), h]
    simp
  · have hc : G.arcCount e u.1 = 1 := by simp [arcCount, k, k'']
    have hk := hends.resolve_left k
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hR hk
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hL (d := v) (hσ ▸ sameVertex_σ e :)
    have hM : G.steps (G.τ e) u.1 + 1 = M := (hone hk k').resolve_right a₄.ne
    rw [hc, a₁, b₁, a₂, b₂, if_neg (by omega), ← hM]
    push_cast
    ring
  · have hc : G.arcCount e u.1 = 2 := by simp [arcCount, k, k', k'']
    have hk := hends.resolve_left k
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hR hk
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hR (d := v) (hσ ▸ sameVertex_σ (G.τ e) :)
    have hM : G.steps (G.τ e) u.1 + 1 = M := (hone hk k').resolve_right a₄.ne
    have h : G.steps (G.τ e) v.1 = 1 := by rw [hv, hσ, steps_σ_self]
    rw [hc, a₁, b₁, a₂, b₂, if_neg (by omega), ← hM, h]
    push_cast
    ring

/-- The pieces lead from the image of a dart to the image of the next one. -/
theorem pow_arcCount (u : (G.collapseEdge he).Dart) :
    (G.σ ^ G.arcCount e u.1) (G.insertBase e u.1) =
      G.insertBase e ((G.collapseEdge he).σ u).1 := by
  have hb : ∀ {d : G.Dart}, ¬ G.SameVertex e d → G.insertBase e d = d := fun h => if_neg h
  have hl : G.insertBase e (G.σ e) = G.τ e := if_pos (sameVertex_σ e)
  have hr : ¬ G.SameVertex e (G.σ (G.τ e)) := fun k =>
    he.not_loop (k.trans (sameVertex_σ (G.τ e)).symm)
  rcases he.collapse_σ_cases u with ⟨k, k', hσ⟩ | ⟨k, k', k'', hσ⟩ | ⟨k, k', k'', j, hσ⟩ |
    ⟨k, k', hσ⟩ | ⟨k, k', k'', hσ⟩ | ⟨k, k', k'', j, hσ⟩ <;>
    simp only [arcCount, hσ] <;> clear hσ
  · rw [if_pos k, if_neg k', insertBase, insertBase, if_pos k,
      if_pos (k.trans (sameVertex_σ u.1))]
    rfl
  · rw [if_pos k, if_pos k', hb hr, insertBase, if_pos k, pow_one]
  · rw [if_pos k, if_pos k', hl, insertBase, if_pos k, pow_one, k'']
  · rw [if_neg k, if_neg fun c => k' c.1, hb k,
      hb fun c => k (c.trans (sameVertex_σ u.1).symm), pow_one]
  · rw [if_neg k, if_neg fun c => k'' c.2, hb k, hl, pow_one, k']
  · rw [if_neg k, if_pos ⟨k', k''⟩, hb k, hb hr, pow_succ', pow_one, Equiv.Perm.mul_apply, k']

/-- A dart of a marked vertex which is not at the tail goes to a dart of a marked vertex. -/
theorem mem_marked_of_not_sameVertex {u : (G.collapseEdge he).Dart}
    (hu : u ∈ (G.collapseEdge he).marked) (k : ¬ G.SameVertex e u.1) : u.1 ∈ G.marked :=
  hu.elim id fun c => absurd c.1 k

/-- Marked darts have marked images. -/
theorem insertBase_mem {u : (G.collapseEdge he).Dart} (hu : u ∈ (G.collapseEdge he).marked) :
    G.insertBase e u.1 ∈ G.marked := by
  by_cases k : G.SameVertex e u.1
  · rw [insertBase, if_pos k]
    exact (hu.resolve_left fun c => he.notMem (k.mem_marked.2 c)).2
  · rw [insertBase, if_neg k]
    exact he.mem_marked_of_not_sameVertex hu k

omit he in
/-- No piece lies under a piece of a circle only between darts from the tail. -/
theorem arcCount_eq_zero {d : G.Dart} :
    G.arcCount e d = 0 ↔ G.SameVertex e d ∧ G.σ d ≠ e := by
  unfold arcCount
  split_ifs <;> simp_all

omit he in
/-- At most two pieces lie under one. -/
theorem arcCount_le (d : G.Dart) : G.arcCount e d ≤ 2 := by
  unfold arcCount
  split_ifs <;> omega

/-- A piece of a circle of the graph lies under only one piece. -/
theorem arcCount_injective {u v : (G.collapseEdge he).Dart}
    (hu : u ∈ (G.collapseEdge he).marked) (hv : v ∈ (G.collapseEdge he).marked) {i j : ℕ}
    (hi : i < G.arcCount e u.1) (hj : j < G.arcCount e v.1)
    (h : (G.σ ^ i) (G.insertBase e u.1) = (G.σ ^ j) (G.insertBase e v.1)) : u = v ∧ i = j := by
  -- the dart under a place
  have key : ∀ {w : (G.collapseEdge he).Dart} {l : ℕ}, w ∈ (G.collapseEdge he).marked →
      l < G.arcCount e w.1 →
      ((G.σ ^ l) (G.insertBase e w.1) = w.1 ∧ l = 0 ∧ ¬ G.SameVertex e w.1) ∨
      ((G.σ ^ l) (G.insertBase e w.1) = G.τ e ∧
        ((l = 0 ∧ G.σ w.1 = e ∧ G.σ e ≠ e) ∨ (l = 1 ∧ G.σ w.1 = G.τ e ∧ G.σ e = e))) := by
    intro w l _ hl
    unfold arcCount at hl
    split_ifs at hl with k k' k'
    · obtain rfl : l = 0 := by omega
      refine Or.inr ⟨if_pos k, Or.inl ⟨rfl, k', fun c => w.2 (Or.inl ?_)⟩⟩
      obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq k
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self c] at hn
      exact hn.symm
    · omega
    · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨if_neg k, rfl, k⟩
      · refine Or.inr ⟨?_, Or.inr ⟨rfl, k'⟩⟩
        rw [pow_one, insertBase, if_neg k]
        exact k'.1
    · obtain rfl : l = 0 := by omega
      exact Or.inl ⟨if_neg k, rfl, k⟩
  rcases key hu hi with ⟨e₁, rfl, k₁⟩ | ⟨e₁, k₁⟩ <;> rcases key hv hj with ⟨e₂, rfl, k₂⟩ | ⟨e₂, k₂⟩
  · exact ⟨Subtype.ext (e₁.symm.trans (h.trans e₂)), rfl⟩
  · exact absurd (Or.inr (e₁.symm.trans (h.trans e₂))) u.2
  · exact absurd (Or.inr (e₂.symm.trans (h.symm.trans e₁))) v.2
  · rcases k₁ with ⟨rfl, a, a'⟩ | ⟨rfl, a, a'⟩ <;> rcases k₂ with ⟨rfl, b, b'⟩ | ⟨rfl, b, b'⟩
    · exact ⟨Subtype.ext (G.σ.injective (a.trans b.symm)), rfl⟩
    · exact absurd b' a'
    · exact absurd a' b'
    · exact ⟨Subtype.ext (G.σ.injective (a.trans b.symm)), rfl⟩

/-- Every piece of a circle of the graph lies under one. -/
theorem exists_arcCount {d : G.Dart} (hd : d ∈ G.marked) :
    ∃ (u : (G.collapseEdge he).Dart) (i : ℕ), u ∈ (G.collapseEdge he).marked ∧
      i < G.arcCount e u.1 ∧ (G.σ ^ i) (G.insertBase e u.1) = d := by
  by_cases hdτ : d = G.τ e
  · subst hdτ
    by_cases hσ : G.σ e = e
    · -- the tail has no other dart
      have hne : G.σ (G.τ e) ≠ G.τ e := fun c => he.exists_other.elim (fun j => j hσ) fun j => j c
      have hu : ¬ G.OnEdge e (G.σ⁻¹ (G.τ e)) := by
        rintro (c | c)
        · rw [Equiv.Perm.inv_eq_iff_eq, hσ] at c
          exact G.τ_ne e c
        · rw [Equiv.Perm.inv_eq_iff_eq] at c
          exact hne c.symm
      have hv : G.SameVertex (G.τ e) (G.σ⁻¹ (G.τ e)) := by
        simpa using (sameVertex_σ (G.σ⁻¹ (G.τ e))).symm
      have hl : ¬ G.SameVertex e (G.σ⁻¹ (G.τ e)) := fun c => he.not_loop (c.trans hv.symm)
      have hinv : G.σ (G.σ⁻¹ (G.τ e)) = G.τ e := Equiv.apply_symm_apply _ _
      refine ⟨⟨_, hu⟩, 1, Or.inl (hv.mem_marked.1 hd), ?_, ?_⟩
      · show 1 < G.arcCount e (G.σ⁻¹ (G.τ e))
        rw [arcCount, if_neg hl, if_pos ⟨hinv, hσ⟩]
        omega
      · show (G.σ ^ 1) (G.insertBase e (G.σ⁻¹ (G.τ e))) = G.τ e
        rw [pow_one, insertBase, if_neg hl, hinv]
    · have hu : ¬ G.OnEdge e (G.σ⁻¹ e) := by
        rintro (c | c)
        · rw [Equiv.Perm.inv_eq_iff_eq] at c
          exact hσ c.symm
        · rw [Equiv.Perm.inv_eq_iff_eq] at c
          exact he.apply_ne (G.τ e) (Or.inr rfl) (by rw [G.τ_τ, ← c])
      have hv : G.SameVertex e (G.σ⁻¹ e) := by
        simpa using (sameVertex_σ (G.σ⁻¹ e)).symm
      refine ⟨⟨_, hu⟩, 0, Or.inr ⟨hv, hd⟩, ?_, ?_⟩
      · show 0 < G.arcCount e (G.σ⁻¹ e)
        rw [arcCount, if_pos hv, if_pos (show G.σ (G.σ⁻¹ e) = e from Equiv.apply_symm_apply _ _)]
        omega
      · exact if_pos hv
  · have hu : ¬ G.OnEdge e d := by
      rintro (c | c)
      · exact he.notMem (c ▸ hd)
      · exact hdτ c
    have hl : ¬ G.SameVertex e d := fun c => he.notMem (c.mem_marked.2 hd)
    refine ⟨⟨d, hu⟩, 0, Or.inl hd, ?_, if_neg hl⟩
    simp only [arcCount, if_neg hl]
    split_ifs <;> omega

end IsCollapsibleEdge

/-- The height on the blown up collapsed graph which orders the darts from the tail. -/
def tailHeight (G : FatGraph) {e : G.Dart} (he : G.IsCollapsibleEdge e)
    (z : (G.collapseEdge he).blowUp.Dart) : ℕ :=
  if tailDart (G.collapseEdge he) z ∈ (G.collapseEdge he).marked then
    (if G.SameVertex e (tailDart (G.collapseEdge he) z).1 then
      G.steps e (tailDart (G.collapseEdge he) z).1 else 0)
  else 0

namespace IsCollapsibleEdge

variable (he : G.IsCollapsibleEdge e)

include he

/-- The height belongs to the vertices. -/
theorem tailHeight_eq {c d : (G.collapseEdge he).blowUp.Dart}
    (h : (G.collapseEdge he).blowUp.SameVertex c d) :
    G.tailHeight he c = G.tailHeight he d := by
  unfold tailHeight
  by_cases k : tailDart (G.collapseEdge he) c ∈ (G.collapseEdge he).marked
  · rw [tailDart_eq_of_mem h k]
  · rw [if_neg k, if_neg fun k' => k ((sameVertex_tailDart h).mem_marked.2 k')]

end IsCollapsibleEdge

end FatGraph

end Surface

end
