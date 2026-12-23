/-
The strands which stay over the vertex of a monogon lie in windows of one period.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.CapLetters

/-!
# Windows at the vertex of a monogon

Let the monogon `b` go along the monogon `c`.  Two strands off the monogons which start at one
vertex of the new subdivided source have lifts over the vertex of `c` which are joined, and these
lifts lie in one window cut out by the lifts of the anchor of `b`.  Within a window the cyclic
order upstairs is the one downstairs.

## Main definitions

* `Surface.FatGraph.FatMap.InWindow`: a lift lies in a window.

## Main results

* `Surface.FatGraph.FatMap.InWindow.cyclic_iff`: the two cyclic orders in a window.
* `Surface.FatGraph.FatMap.IsLoopInvariant.inWindow_legs`,
  `Surface.FatGraph.FatMap.IsLoopInvariant.inWindow_segment`: joined lifts share a window.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {c : G.Dart} {L : Set G.Dart}

namespace FatMap

/-- The lift of `s` to the copy `k` lies in the window number `j` of the anchor `m`, which
contains its lower end. -/
def InWindow (g : FatMap K G) (c : G.Dart) (m : g.Strands) (j : ℤ) (s : g.Strands) (k : ℤ) : Prop :=
  g.legHeight c m + j * g.linePeriod c ≤ g.height c s k ∧
    g.height c s k < g.legHeight c m + (j + 1) * g.linePeriod c

namespace InWindow

variable {g : FatMap K G} {m s t u : g.Strands} {j k k' k'' : ℤ}

theorem shift (h : g.InWindow c m j s k) (n : ℤ) : g.InWindow c m (j + n) s (k + n) := by
  simp only [InWindow, height, add_mul] at h ⊢
  omega

theorem eq {j' : ℤ} (h : g.InWindow c m j s k) (h' : g.InWindow c m j' s k) : j = j' := by
  have hP : (0 : ℤ) ≤ g.linePeriod c := Int.natCast_nonneg _
  have h₁ : j < j' + 1 := Int.lt_of_mul_lt_mul_right
    (by have := h.1; have := h'.2; omega) hP
  have h₂ : j' < j + 1 := Int.lt_of_mul_lt_mul_right
    (by have := h'.1; have := h.2; omega) hP
  omega

/-- In one window the lifts are in the cyclic order of the strands. -/
theorem cyclic_iff {N : ℕ} [NeZero N] (hs : g.InWindow c m j s k) (ht : g.InWindow c m j t k')
    (hu : g.InWindow c m j u k'') :
    Cyclic (g.linePos c) (s, (k : ZMod N)) (t, (k' : ZMod N)) (u, (k'' : ZMod N)) ↔
      Cyclic (g.blockPos c) s t u := by
  have hN : (1 : ℤ) ≤ N := by
    have := NeZero.pos N
    omega
  have hP : (g.linePeriod c : ℤ) ≤ N * g.linePeriod c :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) hN
  simp only [InWindow, add_mul, one_mul] at hs ht hu
  rw [cyclic_iff_of_window (A := g.legHeight c m + j * g.linePeriod c)
      (g.linePos_eq_height_emod s k) (g.linePos_eq_height_emod t k')
      (g.linePos_eq_height_emod u k'') ⟨hs.1, by omega⟩ ⟨ht.1, by omega⟩ ⟨hu.1, by omega⟩,
    cyclic_iff_of_window (A := g.legHeight c m + j * g.linePeriod c)
      (g.blockPos_eq_height_emod s k) (g.blockPos_eq_height_emod t k')
      (g.blockPos_eq_height_emod u k'') ⟨hs.1, by omega⟩ ⟨ht.1, by omega⟩ ⟨hu.1, by omega⟩]

end InWindow

namespace IsLoopInvariant

variable {g : FatMap G G} (hL : G.IsMonogonSet L) {N : ℕ} [NeZero N]
include hL

omit [NeZero N] in
/-- The first strand which stays over the vertex of a monogon is a first strand off it. -/
theorem isLeg_capKeep (hc : c ∈ L) {t : Strand (g.capLetters hL)} (ht : (t.2 : ℕ) = 0)
    (hv : G.SameVertex c (g.capKeep hL t).over) : g.IsLeg c (g.capKeep hL t) := by
  have hoff := not_onLoop_capKeep (g := g) hL t
  refine ⟨⟨hv, fun e => hoff (Or.inl (e ▸ hc)), fun e => hoff (e ▸ onLoop_τ_iff.2 (Or.inl hc))⟩,
    fun k hk => ?_⟩
  have hrun : ∀ i (hi : i < ((g.capKeep hL t).2 : ℕ)),
      G.OnLoop L ((g.word t.1.1)[i]'(hi.trans (g.capKeep hL t).2.2)) := fun i hi => by
    by_contra h
    exact (g.isLetterDeletion_capLetters hL).notMem_range_of_first ht hi ⟨⟨_, h⟩, rfl⟩
  exact eq_or_eq_τ_of_sameVertex hL hc (hv.trans (sameVertex_run (g := g) hL hk.le
    (g.capKeep hL t).2.2 fun i hi _ => hrun i hi).symm) (hrun k hk)

variable {b : G.Dart} (hc : c ∈ L) (hb : b ∈ L) (H : g.IsLoopOver c b) {m : g.Strands}
  (hm : m.1 = G.σ b) (hleg : g.IsLeg c m)
include hc hb H hm hleg

omit H in
/-- A later strand which stays is not the anchor. -/
theorem capKeep_ne_anchor {s : Strand (g.capLetters hL)} (hs : (s.2 : ℕ) ≠ 0) :
    g.capKeep hL s ≠ m := fun e => hs (by
  have hd : ¬ G.OnLoop L (G.σ b) := hL.not_onLoop_σ hb
  obtain ⟨u, hu, he⟩ := (g.isLetterDeletion_capLetters hL).exists_keep (x := ⟨_, hd⟩) m hm
    ⟨⟨_, fun h => (not_onLoop_capKeep (g := g) hL s) (e.symm ▸ h)⟩, rfl⟩
  obtain rfl : s = u := (g.isLetterDeletion_capLetters hL).keep_injective (e.trans he.symm)
  by_contra hne
  let u₀ : Strand (g.capLetters hL) := ⟨s.1, ⟨0, Nat.zero_lt_of_lt s.2.2⟩⟩
  have hlt := (g.isLetterDeletion_capLetters hL).keep_lt_of_lt (s := u₀) (t := s) rfl
    (Nat.pos_of_ne_zero hne)
  obtain ⟨d, i⟩ := m
  rw [he] at hlt
  have hnot := not_onLoop_capKeep (g := g) hL u₀
  have hfst : s.1.1 = d := congrArg (fun x : g.Strands => x.1) he
  subst hfst
  rcases hleg.2 _ hlt with k | k
  · exact hnot (Or.inl ((show (g.capKeep hL u₀).over = c from k) ▸ hc))
  · exact hnot ((show (g.capKeep hL u₀).over = G.τ c from k) ▸ onLoop_τ_iff.2 (Or.inl hc)))

/-- The first strands which stay of darts at one vertex share a window. -/
theorem inWindow_legs (hN : 2 * Fintype.card g.Strands + 2 < N) {s t : Strand (g.capLetters hL)}
    (hs : (s.2 : ℕ) = 0) (ht : (t.2 : ℕ) = 0) (hst : G.SameVertex s.1.1 t.1.1)
    (hv : G.SameVertex c (g.capKeep hL s).over) :
    g.IsLeg c (g.capKeep hL s) ∧ g.IsLeg c (g.capKeep hL t) ∧ ∃ j,
      g.InWindow c m j (g.capKeep hL s) (g.runLevel c s.1.1 (g.capKeep hL s).2) ∧
      g.InWindow c m j (g.capKeep hL t) (g.runLevel c t.1.1 (g.capKeep hL t).2) := by
  have hvt : G.SameVertex c (g.capKeep hL t).over := (hv.trans
    (sameVertex_base_capKeep hL s hs).symm).trans ((g.toWalkMap.sameVertex_base hst).trans
      (sameVertex_base_capKeep hL t ht))
  have ls := isLeg_capKeep hL hc hs hv
  have lt' := isLeg_capKeep hL hc ht hvt
  refine ⟨ls, lt', ?_⟩
  by_cases hbs : G.SameVertex b s.1.1
  · have key : ∀ u : Strand (g.capLetters hL), g.IsLeg c (g.capKeep hL u) →
        G.SameVertex b u.1.1 →
        g.InWindow c m 0 (g.capKeep hL u) (g.runLevel c u.1.1 (g.capKeep hL u).2) := by
      intro u lu hbu
      by_cases e : g.capKeep hL u = m
      · have hP : (0 : ℤ) < g.linePeriod c := by
          have := g.blockPos_lt (c := c) m
          omega
        show _ ≤ g.legHeight c (g.capKeep hL u) ∧ g.legHeight c (g.capKeep hL u) < _
        rw [e]
        simp only [zero_mul, zero_add, one_mul, add_zero]
        omega
      · obtain ⟨h₁, h₂⟩ := H.mem_window (N := N) hm hleg hN lu hbu
          (fun k => u.1.2 (Or.inl ((show u.1.1 = b from k).symm ▸ hb)))
          (fun k => u.1.2 ((show u.1.1 = G.τ b from k).symm ▸ onLoop_τ_iff.2 (Or.inl hb))) e
        show _ ≤ g.legHeight c (g.capKeep hL u) ∧ g.legHeight c (g.capKeep hL u) < _
        simp only [zero_mul, zero_add, one_mul, add_zero]
        exact ⟨h₁.le, h₂⟩
    exact ⟨0, key s ls hbs, key t lt' (hbs.trans hst)⟩
  · have hne : ∀ u : Strand (g.capLetters hL), G.SameVertex s.1.1 u.1.1 →
        g.capKeep hL u ≠ m := fun u hu e => hbs (by
      have h1 : u.1.1 = G.σ b := (congrArg (fun x : g.Strands => x.1) e).trans hm
      exact (sameVertex_σ b).trans (h1 ▸ hu.symm))
    have as := g.abs_runLevel_le c (g.capKeep hL s).1 (g.capKeep hL s).2
    have at' := g.abs_runLevel_le c (g.capKeep hL t).1 (g.capKeep hL t).2
    rw [abs_le] at as at'
    have hj := (ls.isLinked (N := N) H.next_target 0).2.conj
      (lt'.isLinked (N := N) H.next_target 0).2
    simp only [zero_add] at hj
    obtain ⟨j, ⟨h₁, h₂⟩, h₃, h₄⟩ := H.exists_window (N := N) hm hleg hN ls.1 lt'.1
      (hne s (SameVertex.refl _ _)) (hne t hst) ⟨by omega, by omega⟩
      (AddSubgroup.subset_closure (show chord (g.first s.1.1, (0 : ZMod N)) (g.first t.1.1, 0) ∈
        g.piecesOff N c b from ⟨_, _, 0, Or.inl ⟨rfl, rfl, hst⟩,
          (ls.isLinked (N := N) H.next_target 0).1, fun h => hbs (by
            rcases h with ⟨-, -, k⟩ | ⟨k, -⟩
            · exact SameVertex.symm k
            · exact absurd rfl k), rfl⟩)) hj
    exact ⟨j, ⟨h₁.le, h₂⟩, h₃.le, h₄⟩

/-- Strands which follow each other after the deletion are joined and share a window. -/
theorem inWindow_segment (hN : 2 * Fintype.card g.Strands + 2 < N)
    {s t : Strand (g.capLetters hL)} (hs : (s.2 : ℕ) ≠ 0) (ht : t.1 = (G.capLoops hL).τ s.1)
    (hst : (s.2 : ℕ) + t.2 = (g.capLetters hL s.1).length)
    (hv : G.SameVertex c (g.capKeep hL s).over) :
    ∃ k : ℤ, G.SameVertex c (g.capKeep hL t).over ∧
      (∀ u : Strand (g.capLetters hL), u.1 = s.1 → (u.2 : ℕ) + 1 = s.2 →
        k = g.runLevel c s.1.1 (((g.capKeep hL u).2 : ℕ) + 1)) ∧
      (∀ n : ℤ, g.IsLinked c
        (chord (g.capKeep hL s, ((g.runLevel c s.1.1 (g.capKeep hL s).2 + n : ℤ) : ZMod N))
          (g.capKeep hL t, ((k + n : ℤ) : ZMod N))) 0) ∧
      ∃ j, g.InWindow c m j (g.capKeep hL s) (g.runLevel c s.1.1 (g.capKeep hL s).2) ∧
        g.InWindow c m j (g.capKeep hL t) k := by
  have ht0 : (t.2 : ℕ) ≠ 0 := by
    have := s.2.2
    omega
  obtain ⟨⟨d, hd⟩, i, hi⟩ := s
  obtain ⟨d', j⟩ := t
  simp only at ht hst hs
  subst ht
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  let u : Strand (g.capLetters hL) := ⟨⟨d, hd⟩, ⟨q, by omega⟩⟩
  have hrev : u.IsRev ⟨(G.capLoops hL).τ ⟨d, hd⟩, j⟩ := ⟨rfl, by simp only [u]; omega⟩
  obtain ⟨-, hr⟩ := (g.isLetterDeletion_capLetters hL).keep_isRev hrev
  have hlt := (g.isLetterDeletion_capLetters hL).keep_lt_of_lt (s := u)
    (t := ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩) rfl (Nat.lt_succ_self q)
  have hoffs := not_onLoop_capKeep (g := g) hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩
  have hnm := capKeep_ne_anchor hL hc hb hm hleg (s := ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩) hs
  have hnm' := capKeep_ne_anchor hL hc hb hm hleg
    (s := ⟨(G.capLoops hL).τ ⟨d, hd⟩, j⟩) ht0
  have hofft := not_onLoop_capKeep (g := g) hL ⟨(G.capLoops hL).τ ⟨d, hd⟩, j⟩
  set s' := g.capKeep hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩ with hs'
  set t' := g.capKeep hL ⟨(G.capLoops hL).τ ⟨d, hd⟩, j⟩ with ht'
  set p := ((g.capKeep hL u).2 : ℕ) with hp
  have hb1 : p + 1 < (g.word d).length := lt_of_le_of_lt hlt s'.2.2
  have hloop : ∀ k (hk : k < (s'.2 : ℕ)), p + 1 ≤ k →
      G.OnLoop L ((g.word d)[k]'(hk.trans s'.2.2)) := fun k hk hlow =>
    onLoop_between (g := g) hL (u := u) (t := ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩) rfl rfl hlow hk
  have hvp : G.SameVertex c ((g.word d)[p + 1]'hb1) :=
    hv.trans (sameVertex_run (g := g) hL hlt s'.2.2 hloop).symm
  have hrun : ∀ k (hk : k < (s'.2 : ℕ)), p + 1 ≤ k →
      (g.word d)[k]'(hk.trans s'.2.2) = c ∨ (g.word d)[k]'(hk.trans s'.2.2) = G.τ c :=
    fun k hk hlow =>
    eq_or_eq_τ_of_sameVertex hL hc (hvp.trans (sameVertex_run (g := g) hL hlow (hk.trans s'.2.2)
      fun i hi' hlow' => hloop i (hi'.trans hk) hlow')) (hloop k hk hlow)
  have hsv : (g.strandAt d (p + 1) hb1).SameVertex t' := by
    refine Or.inr ⟨Nat.succ_ne_zero _, Or.inr ⟨rfl, ?_⟩⟩
    have hr' : p + t'.2 + 1 = (g.word d).length := hr
    simp only [strandAt]
    omega
  have hvt : G.SameVertex c t'.over := hvp.trans (g.sameVertex_over hsv)
  have link : ∀ n : ℤ, g.IsLinked c (chord (s', ((g.runLevel c d s'.2 + n : ℤ) : ZMod N))
      (t', ((g.runLevel c d (p + 1) + n : ℤ) : ZMod N))) 0 := fun n => by
    obtain ⟨-, h⟩ := g.isLinked_run (N := N) H.next_target (d := d) hlt s'.2.2 hrun
      ((n : ℤ) : ZMod N)
    push_cast
    rw [add_comm (g.runLevel c d s'.2 : ZMod N), add_comm (g.runLevel c d (p + 1) : ZMod N)]
    exact h.symm.trans (IsLinked.of_piece _ hsv (Nat.succ_ne_zero _) hvp)
  refine ⟨g.runLevel c d (p + 1), hvt, fun v hv₁ hv₂ => ?_, link, ?_⟩
  · rw [FatMap.strand_ext (t := u) hv₁ (by simp only [u] at hv₂ ⊢; omega)]
  · have as := g.abs_runLevel_le c d s'.2
    have at' := g.abs_runLevel_le c d (p + 1)
    rw [abs_le] at as at'
    obtain ⟨l, ⟨h₁, h₂⟩, h₃, h₄⟩ := H.exists_window (N := N) hm hleg hN (s := s') (t := t')
      (k := g.runLevel c d s'.2) (k' := g.runLevel c d (p + 1))
      ⟨hv, fun e => hoffs (Or.inl (show s'.over ∈ L from e ▸ hc)),
        fun e => hoffs (show G.OnLoop L s'.over from e ▸ onLoop_τ_iff.2 (Or.inl hc))⟩
      ⟨hvt, fun e => hofft (Or.inl (show t'.over ∈ L from e ▸ hc)),
        fun e => hofft (show G.OnLoop L t'.over from e ▸ onLoop_τ_iff.2 (Or.inl hc))⟩
      hnm hnm' ⟨by omega, by omega⟩ (zero_mem _) (by simpa only [add_zero] using link 0)
    exact ⟨l, ⟨h₁.le, h₂⟩, h₃.le, h₄⟩

end IsLoopInvariant

end FatMap

end FatGraph

end Surface

end
