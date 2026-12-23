/-
The fat graph in which one edge with two different ends is collapsed.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Index

/-!
# Collapsing one edge

When an edge `e` with two different ends, the tail unmarked, is collapsed, the other darts of
the two ends form one vertex, marked if the head was, whose rotation runs through the darts
after `e` and then through those after its reverse.

## Main definitions

* `Surface.FatGraph.IsCollapsibleEdge`: edges which can be collapsed.
* `Surface.FatGraph.collapseEdge`: the collapsed graph, on the other darts.
* `Surface.FatGraph.endKey`: the place of a dart of the two ends in the line which reads the
  darts after `e`, then `e`, its reverse, and the darts after the reverse.

## Main results

* `Surface.FatGraph.IsCollapsibleEdge.sameVertex_iff`, `Surface.FatGraph.IsCollapsibleEdge.btw_iff`:
  the vertices and their cyclic orders.
* `Surface.FatGraph.IsCollapsibleEdge.btw_iff_endKey`: the cyclic orders of the two ends.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

/-- An edge which can be collapsed: its ends differ, its tail is unmarked, and one of the ends
has another dart. -/
structure IsCollapsibleEdge (G : FatGraph) (e : G.Dart) : Prop where
  /-- The ends differ. -/
  not_loop : ¬ G.SameVertex e (G.τ e)
  /-- The tail is unmarked. -/
  notMem : e ∉ G.marked
  /-- One of the ends has another dart. -/
  exists_other : G.σ e ≠ e ∨ G.σ (G.τ e) ≠ G.τ e

/-- A dart at one of the ends of an edge. -/
def AtEnds (G : FatGraph) (e d : G.Dart) : Prop :=
  G.SameVertex e d ∨ G.SameVertex (G.τ e) d

/-- A dart on an edge. -/
def OnEdge (G : FatGraph) (e d : G.Dart) : Prop :=
  d = e ∨ d = G.τ e

theorem OnEdge.τ {d : G.Dart} (h : G.OnEdge e d) : G.OnEdge e (G.τ d) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (G.τ_τ e)

theorem onEdge_τ_iff {d : G.Dart} : G.OnEdge e (G.τ d) ↔ G.OnEdge e d :=
  ⟨fun h => by simpa [G.τ_τ] using h.τ, OnEdge.τ⟩

theorem atEnds_of_onEdge {d : G.Dart} (h : G.OnEdge e d) : G.AtEnds e d := by
  rcases h with rfl | rfl
  · exact Or.inl (SameVertex.refl _ _)
  · exact Or.inr (SameVertex.refl _ _)

theorem atEnds_congr {c d : G.Dart} (h : G.SameVertex c d) : G.AtEnds e c ↔ G.AtEnds e d :=
  ⟨fun h' => h'.imp (fun h' => h'.trans h) (fun h' => h'.trans h),
    fun h' => h'.imp (fun h' => h'.trans h.symm) (fun h' => h'.trans h.symm)⟩

/-- The next dart off the edge `e`, when a dart of the edge is passed to the rotation at its
other end. -/
def skipEdge (G : FatGraph) (e : G.Dart) (f : Equiv.Perm G.Dart) (x : G.Dart) : G.Dart :=
  if G.OnEdge e (f x) then
    if G.OnEdge e (f (G.τ (f x))) then f (G.τ (f (G.τ (f x)))) else f (G.τ (f x))
  else f x

section

variable {f : Equiv.Perm G.Dart}

/-- A rotation which keeps the ends of the edge apart and does not fix both darts of it. -/
theorem skipEdge_not_onEdge (h₁ : ∀ p, G.OnEdge e p → f p ≠ G.τ p)
    (h₂ : f e ≠ e ∨ f (G.τ e) ≠ G.τ e) (x : G.Dart) : ¬ G.OnEdge e (skipEdge G e f x) := by
  unfold skipEdge
  split_ifs with h h'
  · -- both darts of the edge were passed, so the second is fixed
    have hp : G.OnEdge e (G.τ (f x)) := h.τ
    have hfix : f (G.τ (f x)) = G.τ (f x) := by
      rcases h' with e₁ | e₁ <;> rcases hp with e₂ | e₂ <;> rw [e₂] at e₁ ⊢
      · exact e₁
      · exact absurd (by rw [e₁, G.τ_τ]) (h₁ _ (Or.inr rfl))
      · exact absurd e₁ (h₁ _ (Or.inl rfl))
      · exact e₁
    rw [hfix, G.τ_τ]
    intro h''
    have hfix' : f (f x) = f x := by
      rcases h'' with e₁ | e₁ <;> rcases h with e₂ | e₂ <;> rw [e₂] at e₁ ⊢
      · exact e₁
      · exact absurd (by rw [e₁, G.τ_τ]) (h₁ _ (Or.inr rfl))
      · exact absurd e₁ (h₁ _ (Or.inl rfl))
      · exact e₁
    rcases h with e₁ | e₁
    · rw [e₁] at hfix hfix'
      exact h₂.elim (fun k => k hfix') (fun k => k hfix)
    · rw [e₁, G.τ_τ] at hfix
      rw [e₁] at hfix'
      exact h₂.elim (fun k => k hfix) (fun k => k hfix')
  · exact h'
  · exact h

/-- Passing the edge backwards undoes passing it forwards. -/
theorem skipEdge_symm_skipEdge {x : G.Dart} (hx : ¬ G.OnEdge e x) :
    skipEdge G e f.symm (skipEdge G e f x) = x := by
  by_cases h : G.OnEdge e (f x)
  · by_cases h' : G.OnEdge e (f (G.τ (f x)))
    · have hh : G.OnEdge e (G.τ (f (G.τ (f x)))) := h'.τ
      have e₁ : skipEdge G e f x = f (G.τ (f (G.τ (f x)))) := by
        rw [skipEdge, if_pos h, if_pos h']
      rw [e₁, skipEdge, if_pos (by rw [Equiv.symm_apply_apply]; exact hh), Equiv.symm_apply_apply,
        G.τ_τ, Equiv.symm_apply_apply, if_pos h.τ, G.τ_τ, Equiv.symm_apply_apply]
    · have e₁ : skipEdge G e f x = f (G.τ (f x)) := by rw [skipEdge, if_pos h, if_neg h']
      rw [e₁, skipEdge, if_pos (by rw [Equiv.symm_apply_apply]; exact h.τ), Equiv.symm_apply_apply,
        G.τ_τ, Equiv.symm_apply_apply, if_neg hx]
  · rw [skipEdge, skipEdge, if_neg h, Equiv.symm_apply_apply, if_neg hx]

theorem atEnds_skipEdge (hf : ∀ d, G.SameVertex d (f d)) (x : G.Dart) :
    G.AtEnds e (skipEdge G e f x) ↔ G.AtEnds e x := by
  unfold skipEdge
  split_ifs with h h'
  · exact iff_of_true ((atEnds_congr (hf _)).1 (atEnds_of_onEdge h'.τ))
      ((atEnds_congr (hf x)).2 (atEnds_of_onEdge h))
  · exact iff_of_true ((atEnds_congr (hf _)).1 (atEnds_of_onEdge h.τ))
      ((atEnds_congr (hf x)).2 (atEnds_of_onEdge h))
  · exact (atEnds_congr (hf x)).symm

end

namespace IsCollapsibleEdge

variable (he : G.IsCollapsibleEdge e)

include he

theorem symm_apply_ne (p : G.Dart) (hp : G.OnEdge e p) : G.σ.symm p ≠ G.τ p := by
  intro h
  have hv : G.SameVertex p (G.τ p) := by
    have := sameVertex_σ (G.σ.symm p)
    rw [Equiv.apply_symm_apply, h] at this
    exact this.symm
  rcases hp with rfl | rfl
  · exact he.not_loop hv
  · exact he.not_loop (by simpa [G.τ_τ] using hv.symm)

theorem apply_ne (p : G.Dart) (hp : G.OnEdge e p) : G.σ p ≠ G.τ p := by
  intro h
  have hv : G.SameVertex p (G.τ p) := h ▸ sameVertex_σ p
  rcases hp with rfl | rfl
  · exact he.not_loop hv
  · exact he.not_loop (by simpa [G.τ_τ] using hv.symm)

theorem symm_exists_other : G.σ.symm e ≠ e ∨ G.σ.symm (G.τ e) ≠ G.τ e :=
  he.exists_other.imp (fun h h' => h (by conv_lhs => rw [← h', Equiv.apply_symm_apply]))
    (fun h h' => h (by conv_lhs => rw [← h', Equiv.apply_symm_apply]))

theorem mem_marked_iff {d : G.Dart} (hd : G.AtEnds e d) :
    (d ∈ G.marked ∨ (G.SameVertex e d ∧ G.τ e ∈ G.marked)) ↔ G.τ e ∈ G.marked := by
  refine ⟨fun h => h.elim (fun hm => ?_) And.right, fun hm => ?_⟩
  · rcases hd with hd | hd
    · exact absurd (hd.mem_marked.2 hm) he.notMem
    · exact hd.mem_marked.2 hm
  · rcases hd with hd | hd
    · exact Or.inr ⟨hd, hm⟩
    · exact Or.inl (hd.mem_marked.1 hm)

end IsCollapsibleEdge

/-- The graph in which the edge `e` is collapsed; its darts are the other darts. -/
@[reducible] def collapseEdge (G : FatGraph) {e : G.Dart} (he : G.IsCollapsibleEdge e) :
    FatGraph where
  Dart := {d // ¬ G.OnEdge e d}
  σ :=
    { toFun := fun x => ⟨skipEdge G e G.σ x.1,
        skipEdge_not_onEdge he.apply_ne he.exists_other x.1⟩
      invFun := fun x => ⟨skipEdge G e G.σ.symm x.1,
        skipEdge_not_onEdge he.symm_apply_ne he.symm_exists_other x.1⟩
      left_inv := fun x => Subtype.ext (skipEdge_symm_skipEdge x.2)
      right_inv := fun x => Subtype.ext <| by
        have h := skipEdge_symm_skipEdge (f := G.σ.symm) x.2
        rwa [Equiv.symm_symm] at h }
  τ x := ⟨G.τ x.1, fun h => x.2 (onEdge_τ_iff.1 h)⟩
  τ_τ x := Subtype.ext (G.τ_τ x.1)
  τ_ne x h := G.τ_ne x.1 (congrArg Subtype.val h)
  marked := {x | x.1 ∈ G.marked ∨ (G.SameVertex e x.1 ∧ G.τ e ∈ G.marked)}
  σ_mem_marked x := by
    show (skipEdge G e G.σ x.1 ∈ G.marked ∨
      (G.SameVertex e (skipEdge G e G.σ x.1) ∧ G.τ e ∈ G.marked)) ↔ _
    by_cases hx : G.AtEnds e x.1
    · exact (he.mem_marked_iff ((atEnds_skipEdge sameVertex_σ x.1).2 hx)).trans
        (he.mem_marked_iff hx).symm
    · have h₀ : ¬ G.OnEdge e (G.σ x.1) := fun h =>
        hx ((atEnds_congr (sameVertex_σ x.1)).2 (atEnds_of_onEdge h))
      simp only [skipEdge, if_neg h₀, G.σ_mem_marked]
      exact or_congr_right (and_congr_left fun _ =>
        ⟨fun h => absurd (Or.inl (SameVertex.trans h (sameVertex_σ x.1).symm)) hx,
          fun h => absurd (Or.inl h) hx⟩)

/-- The place of a dart of the two ends in the line which reads the darts after `e`, then `e`,
its reverse, and the darts after the reverse. -/
def endKey (G : FatGraph) (e d : G.Dart) : ℕ :=
  if d = G.τ e then G.steps e e + 1
  else if G.SameVertex e d then G.steps e d
  else G.steps e e + 1 + G.steps (G.τ e) d

namespace IsCollapsibleEdge

variable (he : G.IsCollapsibleEdge e) {a b c d : G.Dart}

theorem endKey_self : G.endKey e e = G.steps e e := by
  rw [endKey, if_neg (G.τ_ne e).symm, if_pos (SameVertex.refl _ _)]

theorem endKey_τ : G.endKey e (G.τ e) = G.steps e e + 1 := if_pos rfl

include he

/-- The key on the tail. -/
theorem endKey_of_left (h : G.SameVertex e d) : G.endKey e d = G.steps e d := by
  rw [endKey, if_neg (fun h' => he.not_loop (by rwa [← h'])), if_pos h]

/-- The key on the head. -/
theorem endKey_of_right (h : G.SameVertex (G.τ e) d) :
    G.endKey e d = G.steps e e + 1 + G.steps (G.τ e) d % G.steps (G.τ e) (G.τ e) := by
  by_cases h' : d = G.τ e
  · subst h'
    rw [endKey_τ, Nat.mod_self, add_zero]
  · rw [endKey, if_neg h', if_neg fun k => he.not_loop (k.trans h.symm),
      Nat.mod_eq_of_lt (steps_lt_self h (Ne.symm h'))]

theorem endKey_injOn : Set.InjOn (G.endKey e) {d | G.AtEnds e d} := by
  intro a ha b hb h
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [he.endKey_of_left ha, he.endKey_of_left hb] at h
    exact eq_of_steps_eq ha hb h
  · rw [he.endKey_of_left ha, he.endKey_of_right hb] at h
    have := steps_le_self ha
    omega
  · rw [he.endKey_of_right ha, he.endKey_of_left hb] at h
    have := steps_le_self hb
    omega
  · rw [he.endKey_of_right ha, he.endKey_of_right hb] at h
    refine eq_of_steps_eq ha hb ?_
    rcases (steps_le_self ha).eq_or_lt with e₁ | e₁ <;>
      rcases (steps_le_self hb).eq_or_lt with e₂ | e₂
    · omega
    all_goals
      first | rw [e₁, Nat.mod_self] at h | rw [Nat.mod_eq_of_lt e₁] at h
      first | rw [e₂, Nat.mod_self] at h | rw [Nat.mod_eq_of_lt e₂] at h
      have := steps_pos ha
      have := steps_pos hb
      omega

/-- The cyclic order at the two ends is that of the key. -/
theorem btw_iff_endKey (ha : G.AtEnds e a) :
    G.Btw a b c ↔ G.SameVertex a b ∧ G.SameVertex a c ∧ Cyclic (G.endKey e) a b c := by
  rcases ha with ha | ha
  · have hi := fun d (h : G.SameVertex e d) => he.endKey_of_left h
    obtain ⟨hv, hb⟩ := sameVertex_and_btw_of_index (P := {d | G.SameVertex e d})
      (idx := fun d => G.steps e d - 1) (L := G.steps e e)
      (fun d h => SameVertex.trans h (sameVertex_σ d))
      (fun d h => by have := steps_le_self h; have := steps_pos h; omega)
      (fun x hx y hy h => eq_of_steps_eq hx hy (by
        have := steps_pos hx
        have := steps_pos hy
        simp only at h
        omega))
      (fun d h => by
        have := steps_pos h
        simp only [steps_σ_right h, Nat.add_sub_cancel]
        rw [Nat.sub_add_cancel this]) (a := a) ha
    rw [hb, hv, hv]
    refine and_congr_right fun hb' => and_congr_right fun hc' => ?_
    have := steps_pos ha
    have := steps_pos hb'
    have := steps_pos hc'
    simp only [Cyclic, hi a ha, hi b hb', hi c hc']
    omega
  · have hi := fun d (h : G.SameVertex (G.τ e) d) => he.endKey_of_right h
    obtain ⟨hv, hb⟩ := sameVertex_and_btw_of_index (P := {d | G.SameVertex (G.τ e) d})
      (idx := fun d => G.steps (G.τ e) d % G.steps (G.τ e) (G.τ e))
      (L := G.steps (G.τ e) (G.τ e))
      (fun d h => SameVertex.trans h (sameVertex_σ d))
      (fun d h => Nat.mod_lt _ (steps_pos (SameVertex.refl _ _)))
      (fun x hx y hy h => he.endKey_injOn (Or.inr hx) (Or.inr hy) (by
        simp only at h
        rw [hi x hx, hi y hy, h]))
      (fun d h => by simp only [steps_σ_right h]) (a := a) ha
    rw [hb, hv, hv]
    refine and_congr_right fun hb' => and_congr_right fun hc' => ?_
    simp only [Cyclic, hi a ha, hi b hb', hi c hc']
    omega

/-- The place of a dart of the new vertex. -/
theorem collapse_index {x : (G.collapseEdge he).Dart} (hx : G.AtEnds e x.1) :
    ∀ (y : G.Dart), y = skipEdge G e G.σ x.1 →
      (let idx := fun d => if G.endKey e d < G.steps e e then G.endKey e d - 1
        else G.endKey e d - 3
      let L := G.steps e e + G.steps (G.τ e) (G.τ e) - 2
      idx x.1 < L ∧ idx y = (idx x.1 + 1) % L) := by
  rintro y rfl
  dsimp only
  have hN := steps_pos (SameVertex.refl G e)
  have hM := steps_pos (SameVertex.refl G (G.τ e))
  have hNM : 3 ≤ G.steps e e + G.steps (G.τ e) (G.τ e) := by
    by_contra hlt
    refine he.exists_other.elim (fun h => h ?_) (fun h => h ?_)
    · simpa [show G.steps e e = 1 by omega] using pow_steps (SameVertex.refl G e)
    · simpa [show G.steps (G.τ e) (G.τ e) = 1 by omega] using
        pow_steps (SameVertex.refl G (G.τ e))
  set N := G.steps e e
  set M := G.steps (G.τ e) (G.τ e)
  have hne : ∀ d, ¬ G.OnEdge e d → G.SameVertex e d →
      0 < G.steps e d ∧ G.steps e d < N := fun d hd h =>
    ⟨steps_pos h, steps_lt_self h fun k => hd (Or.inl k.symm)⟩
  have hne' : ∀ d, ¬ G.OnEdge e d → G.SameVertex (G.τ e) d →
      0 < G.steps (G.τ e) d ∧ G.steps (G.τ e) d < M := fun d hd h =>
    ⟨steps_pos h, steps_lt_self h fun k => hd (Or.inr k.symm)⟩
  rcases hx with hx | hx
  · obtain ⟨hs₁, hs₂⟩ := hne _ x.2 hx
    have hkx := he.endKey_of_left hx
    rw [hkx, if_pos hs₂]
    refine ⟨by omega, ?_⟩
    have hs := steps_σ_right hx
    rw [Nat.mod_eq_of_lt hs₂] at hs
    have hσ : G.SameVertex e (G.σ x.1) := hx.trans (sameVertex_σ _)
    by_cases hlast : G.σ x.1 = e
    · rw [hlast] at hs
      by_cases hfix : G.σ (G.τ e) = G.τ e
      · have hM1 : M = 1 := by
          have := steps_σ_self (G.τ e)
          rwa [hfix] at this
        have hN2 : G.steps e (G.σ e) = 1 := steps_σ_self e
        rw [skipEdge, if_pos (show G.OnEdge e (G.σ x.1) from Or.inl hlast), hlast,
          if_pos (show G.OnEdge e (G.σ (G.τ e)) from Or.inr hfix), hfix, G.τ_τ,
          he.endKey_of_left (sameVertex_σ e), hN2, if_pos (by omega)]
        rw [show G.steps e x.1 - 1 + 1 = N + M - 2 by omega, Nat.mod_self]
      · have h1 : ¬ G.OnEdge e (G.σ (G.τ e)) := fun h => h.elim
          (fun k => he.not_loop (SameVertex.symm (by simpa [k] using sameVertex_σ (G.τ e)))) hfix
        obtain ⟨-, hM2⟩ := hne' _ h1 (sameVertex_σ _)
        rw [steps_σ_self] at hM2
        rw [skipEdge, if_pos (show G.OnEdge e (G.σ x.1) from Or.inl hlast), hlast, if_neg h1,
          he.endKey_of_right (sameVertex_σ _), steps_σ_self, Nat.mod_eq_of_lt hM2,
          if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · have h1 : ¬ G.OnEdge e (G.σ x.1) := fun h => h.elim hlast
        fun k => he.not_loop (by simpa [k] using hσ)
      obtain ⟨-, h2⟩ := hne _ h1 hσ
      rw [skipEdge, if_neg h1, he.endKey_of_left hσ, if_pos h2, hs, Nat.mod_eq_of_lt (by omega)]
      omega
  · obtain ⟨hs₁, hs₂⟩ := hne' _ x.2 hx
    have hkx := he.endKey_of_right hx
    rw [Nat.mod_eq_of_lt hs₂] at hkx
    rw [hkx, if_neg (by omega)]
    refine ⟨by omega, ?_⟩
    have hs := steps_σ_right hx
    rw [Nat.mod_eq_of_lt hs₂] at hs
    have hσ : G.SameVertex (G.τ e) (G.σ x.1) := hx.trans (sameVertex_σ _)
    by_cases hlast : G.σ x.1 = G.τ e
    · rw [hlast] at hs
      by_cases hfix : G.σ e = e
      · have hN1 : N = 1 := by
          have := steps_σ_self e
          rwa [hfix] at this
        have h1 : ¬ G.OnEdge e (G.σ (G.τ e)) := fun h => h.elim
          (fun k => he.not_loop (SameVertex.symm (by simpa [k] using sameVertex_σ (G.τ e))))
          fun k => he.exists_other.elim (fun j => j hfix) (fun j => j k)
        obtain ⟨-, hM2⟩ := hne' _ h1 (sameVertex_σ _)
        rw [steps_σ_self] at hM2
        rw [skipEdge, if_pos (show G.OnEdge e (G.σ x.1) from Or.inr hlast), hlast, G.τ_τ,
          if_pos (show G.OnEdge e (G.σ e) from Or.inl hfix), hfix,
          he.endKey_of_right (sameVertex_σ _), steps_σ_self, Nat.mod_eq_of_lt hM2,
          if_neg (by omega)]
        rw [show N + 1 + G.steps (G.τ e) x.1 - 3 + 1 = N + M - 2 by omega, Nat.mod_self]
        omega
      · have h1 : ¬ G.OnEdge e (G.σ e) := fun h => h.elim hfix
          fun k => he.not_loop (by simpa [k] using sameVertex_σ e)
        obtain ⟨-, hN2⟩ := hne _ h1 (sameVertex_σ _)
        rw [steps_σ_self] at hN2
        rw [skipEdge, if_pos (show G.OnEdge e (G.σ x.1) from Or.inr hlast), hlast, G.τ_τ, if_neg h1,
          he.endKey_of_left (sameVertex_σ _), steps_σ_self, if_pos hN2]
        rw [show N + 1 + G.steps (G.τ e) x.1 - 3 + 1 = N + M - 2 by omega, Nat.mod_self]
    · have h1 : ¬ G.OnEdge e (G.σ x.1) := fun h => h.elim
        (fun k => he.not_loop (SameVertex.symm (by simpa [k] using hσ))) hlast
      obtain ⟨-, h2⟩ := hne' _ h1 hσ
      rw [skipEdge, if_neg h1, he.endKey_of_right hσ, Nat.mod_eq_of_lt h2, hs, if_neg (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- The order of the numbering of the new vertex is that of the key. -/
theorem collapse_btw_aux {x : (G.collapseEdge he).Dart} (hx : G.AtEnds e x.1) :
    (∀ y, (G.collapseEdge he).SameVertex x y ↔ G.AtEnds e y.1) ∧
      ∀ y z, (G.collapseEdge he).Btw x y z ↔
        G.AtEnds e y.1 ∧ G.AtEnds e z.1 ∧ Cyclic (fun w : (G.collapseEdge he).Dart =>
          G.endKey e w.1) x y z := by
  let idx : G.Dart → ℕ := fun d =>
    if G.endKey e d < G.steps e e then G.endKey e d - 1 else G.endKey e d - 3
  have hmono : ∀ w : (G.collapseEdge he).Dart, G.AtEnds e w.1 →
      (G.endKey e w.1 < G.steps e e ∧ 1 ≤ G.endKey e w.1 ∧ idx w.1 = G.endKey e w.1 - 1) ∨
        (G.steps e e + 2 ≤ G.endKey e w.1 ∧ 0 < G.steps e e ∧ idx w.1 = G.endKey e w.1 - 3) := by
    rintro w (hw | hw)
    · have h : G.steps e w.1 < G.steps e e :=
        steps_lt_self hw fun k => w.2 (Or.inl k.symm)
      rw [← he.endKey_of_left hw] at h
      exact Or.inl ⟨h, he.endKey_of_left hw ▸ steps_pos hw, if_pos h⟩
    · have h : G.steps (G.τ e) w.1 < G.steps (G.τ e) (G.τ e) :=
        steps_lt_self hw fun k => w.2 (Or.inr k.symm)
      have h' := he.endKey_of_right hw
      rw [Nat.mod_eq_of_lt h] at h'
      have := steps_pos hw
      exact Or.inr ⟨by omega, steps_pos (SameVertex.refl G e), if_neg (by omega)⟩
  obtain ⟨hv, hb⟩ := sameVertex_and_btw_of_index (G := G.collapseEdge he)
    (P := {w | G.AtEnds e w.1}) (idx := fun w => idx w.1)
    (L := G.steps e e + G.steps (G.τ e) (G.τ e) - 2)
    (fun w h => (atEnds_skipEdge sameVertex_σ w.1).2 h)
    (fun w h => (he.collapse_index h _ rfl).1)
    (fun v hv w hw h => Subtype.ext (he.endKey_injOn hv hw (by
      have := hmono v hv
      have := hmono w hw
      simp only at h
      omega)))
    (fun w h => (he.collapse_index h _ rfl).2) (a := x) hx
  refine ⟨hv, fun y z => (hb y z).trans (and_congr_right fun hy => and_congr_right fun hz => ?_)⟩
  have := hmono x hx
  have := hmono y hy
  have := hmono z hz
  simp only [Cyclic]
  omega

/-- The vertices of the collapsed graph. -/
theorem sameVertex_iff {x y : (G.collapseEdge he).Dart} :
    (G.collapseEdge he).SameVertex x y ↔
      G.SameVertex x.1 y.1 ∨ (G.AtEnds e x.1 ∧ G.AtEnds e y.1) := by
  by_cases hx : G.AtEnds e x.1
  · rw [(he.collapse_btw_aux hx).1]
    exact ⟨fun h => Or.inr ⟨hx, h⟩, fun h => h.elim (fun h => (atEnds_congr h).1 hx) And.right⟩
  · simp only [hx, false_and, or_false]
    have hnot : ∀ d, G.SameVertex x.1 d → ¬ G.OnEdge e d := fun d h k =>
      hx ((atEnds_congr h).2 (atEnds_of_onEdge k))
    have hpow : ∀ i : ℕ, ((((G.collapseEdge he).σ ^ i) x).1 = (G.σ ^ i) x.1) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        refine (congrArg (skipEdge G e G.σ) ih).trans (if_neg (hnot _ ?_))
        exact (sameVertex_σ_pow x.1 i).trans (sameVertex_σ _)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← pow_steps h, hpow]
      exact sameVertex_σ_pow x.1 _
    · rw [show y = ((G.collapseEdge he).σ ^ G.steps x.1 y.1) x from
        Subtype.ext (by rw [hpow, pow_steps h])]
      exact sameVertex_σ_pow x _

/-- The cyclic orders of the collapsed graph. -/
theorem btw_iff {x y z : (G.collapseEdge he).Dart} :
    (G.collapseEdge he).Btw x y z ↔
      (¬ G.AtEnds e x.1 ∧ G.Btw x.1 y.1 z.1) ∨
        (G.AtEnds e x.1 ∧ G.AtEnds e y.1 ∧ G.AtEnds e z.1 ∧
          Cyclic (G.endKey e) x.1 y.1 z.1) := by
  by_cases hx : G.AtEnds e x.1
  · rw [(he.collapse_btw_aux hx).2]
    simp [hx, Cyclic]
  · have hnot : ∀ d, G.SameVertex x.1 d → ¬ G.OnEdge e d := fun d h k =>
      hx ((atEnds_congr h).2 (atEnds_of_onEdge k))
    have hsteps : ∀ w : (G.collapseEdge he).Dart, G.SameVertex x.1 w.1 →
        (G.collapseEdge he).steps x w = G.steps x.1 w.1 := by
      intro w hw
      have hpow : ∀ i : ℕ, ((((G.collapseEdge he).σ ^ i) x).1 = (G.σ ^ i) x.1) := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          exact (congrArg (skipEdge G e G.σ) ih).trans
            (if_neg (hnot _ ((sameVertex_σ_pow x.1 i).trans (sameVertex_σ _))))
      have hw' := (he.sameVertex_iff).2 (Or.inl hw)
      refine le_antisymm (steps_le (steps_pos hw) (Subtype.ext (by rw [hpow, pow_steps hw]))) ?_
      exact steps_le (steps_pos hw') (by rw [← hpow, pow_steps hw'])
    simp only [Btw, he.sameVertex_iff, hx, false_and, or_false, not_false_eq_true, true_and]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    · exact ⟨h₁, h₂, fun k => h₃ (Subtype.ext k), fun k => h₄ (Subtype.ext k),
        by rwa [hsteps y h₁, hsteps z h₂] at h₅⟩
    · exact ⟨h₁, h₂, fun k => h₃ (congrArg Subtype.val k), fun k => h₄ (congrArg Subtype.val k),
        by rwa [hsteps y h₁, hsteps z h₂]⟩

end IsCollapsibleEdge

end FatGraph

end Surface

end
