import Canon.Lemmas.Subfactor.HaagerupGram
import Canon.PrincipalGraph.Haagerup

/-!
# The Haagerup pair of graphs is determined by its numbers of paths of length two

In each graph of the Haagerup pair the vertices have two colours, and every edge joins vertices
of different colours. This file shows that the vertices of the second colour, with their edges,
are determined by the numbers of paths of length two between the vertices of the first colour: a
matrix `e` of natural numbers without zero rows, with columns indexed by the vertices of the
first colour and with `∑ j, e j v * e j v'` the number of paths of length two from `v` to `v'`, is
the matrix of the numbers of edges from the vertices of the second colour, for a numbering of
these by the rows.

For the first graph the first colour consists of the vertices `0, 2, 4, 6, 7, 9` (the bimodules
over `N` and `N` of the Haagerup subfactor), for the second graph of the vertices `1, 3, 6, 7`
(the bimodules over `M` and `N`).

## Main statements

* `Subfactor.HaagerupGram.haagerup_rigid`: the first graph.
* `Subfactor.HaagerupGram.haagerupDual_rigid`: the second graph.
-/

namespace Subfactor.HaagerupGram

open PointedGraph

/-! ### The first graph -/

/-- The vertices `0`, `6`, `9` of the first graph: the ends of the three arms, the classes of
the bimodules `S^g`. -/
def armEnd : Fin 3 → {v : Fin 10 // v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))} :=
  ![⟨0, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩]

/-- The vertices `2`, `4`, `7` of the first graph: the neighbours of the centre, the classes of
the bimodules `S^g Y`. -/
def armStart : Fin 3 → {v : Fin 10 // v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))} :=
  ![⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]

/-- The vertices `1`, `5`, `8` of the first graph, the middles of the three arms, and the centre
`3`. -/
def armMiddle : Option (Fin 3) → {w : Fin 10 // w ∉ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))}
  | none => ⟨3, by decide⟩
  | some g => (![⟨1, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩] :
      Fin 3 → {w : Fin 10 // w ∉ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))}) g

/-- The map `armMiddle` is a bijection. -/
theorem armMiddle_bijective : Function.Bijective armMiddle := by decide

/-- The Gram matrix of the rows of the Haagerup graph at the ends and the starts of the three arms
is `evenMatrix (Fin 3)`. -/
theorem haagerup_gram (v w : Fin 3 ⊕ Fin 3) :
    ∑ u, haagerup.adj (Sum.elim armEnd armStart v).1 u *
        haagerup.adj (Sum.elim armEnd armStart w).1 u = evenMatrix (Fin 3) v w := by
  rcases v with g | g <;> rcases w with g' | g'
  · rw [evenMatrix_inl_inl]
    revert g g'
    decide
  · rw [evenMatrix_inl_inr]
    revert g g'
    decide
  · rw [evenMatrix_inr_inl]
    revert g g'
    decide
  · rw [evenMatrix_inr_inr]
    revert g g'
    decide

/-- Every edge of the first graph joins a vertex among `0, 2, 4, 6, 7, 9` to a vertex among
`1, 3, 5, 8`. -/
theorem haagerup_bipartite (v w : Fin 10) (h : haagerup.adj v w ≠ 0) :
    v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)) ↔ ¬ w ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)) := by
  revert v w
  decide

/-- The map `Sum.elim armEnd armStart` is a bijection. -/
theorem sum_elim_armEnd_armStart_bijective :
    Function.Bijective (Sum.elim armEnd armStart) := by decide

/-- The map `Sum.elim armEnd armStart` is surjective. -/
theorem sum_elim_armEnd_armStart_surjective :
    Function.Surjective (Sum.elim armEnd armStart) :=
  sum_elim_armEnd_armStart_bijective.2

/-- **The first graph of the Haagerup pair is determined by its paths of length two.** A matrix
`e` of natural numbers without zero rows, with columns indexed by the vertices `0, 2, 4, 6, 7, 9`
of the graph, such that `∑ j, e j v * e j v'` is the number of paths of length two from `v` to
`v'`, is the matrix of the numbers of edges from the vertices `1, 3, 5, 8`, for a numbering of
these by the rows. -/
theorem haagerup_rigid (m : ℕ)
    (e : Fin m → {v : Fin 10 // v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' = ∑ w, haagerup.adj v w * haagerup.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 10 // w ∉ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))},
      ∀ j v, e j v = haagerup.adj (σ j) v := by
  obtain ⟨a, c, ha, hac, h1, h2⟩ :=
    exists_odd_labels (fun v k => e k (Sum.elim armEnd armStart v)) (fun v w => by
      rw [← haagerup_gram v w]
      exact hgram _ _)
  have h1' : ∀ g k, e k (armEnd g) = if k = a g then 1 else 0 := fun g k => by
    have h := congrFun (h1 g) k
    rw [Pi.single_apply] at h
    exact h
  have h2' : ∀ g k, e k (armStart g) = (if k = a g then 1 else 0) + if k = c then 1 else 0 :=
    fun g k => by
      have h := congrFun (h2 g) k
      rw [Pi.add_apply, Pi.single_apply, Pi.single_apply] at h
      exact h
  -- the rows are the `a g` and `c`
  let τ : Option (Fin 3) → Fin m := fun o => o.elim c a
  have hτinj : Function.Injective τ := by
    rintro (_ | g) (_ | g') h
    · rfl
    · exact absurd h.symm (hac g')
    · exact absurd h (hac g)
    · exact congrArg some (ha h)
  have hτsurj : Function.Surjective τ := by
    intro k
    obtain ⟨v, hv⟩ := hrow k
    obtain ⟨u, rfl⟩ := sum_elim_armEnd_armStart_surjective v
    rcases u with g | g
    · refine ⟨some g, ?_⟩
      show a g = k
      by_contra hne
      apply hv
      show e k (armEnd g) = 0
      rw [h1' g k, if_neg (Ne.symm hne)]
    · by_cases hk : k = a g
      · exact ⟨some g, hk.symm⟩
      · refine ⟨none, ?_⟩
        show c = k
        by_contra hne
        apply hv
        show e k (armStart g) = 0
        rw [h2' g k, if_neg hk, if_neg (Ne.symm hne)]
  let τe : Option (Fin 3) ≃ Fin m := Equiv.ofBijective τ ⟨hτinj, hτsurj⟩
  refine ⟨τe.symm.trans (Equiv.ofBijective armMiddle armMiddle_bijective), fun j v => ?_⟩
  obtain ⟨o, rfl⟩ := hτsurj j
  have ho : τe.symm (τ o) = o := τe.symm_apply_apply o
  obtain ⟨u, rfl⟩ := sum_elim_armEnd_armStart_surjective v
  rw [Equiv.trans_apply, ho, Equiv.ofBijective_apply]
  clear ho
  have hτn : τ none = c := rfl
  have hτs : ∀ g, τ (some g) = a g := fun _ => rfl
  rcases u with g | g
  · show e (τ o) (armEnd g) = _
    rw [h1' g (τ o)]
    rcases o with _ | g'
    · rw [hτn, if_neg (Ne.symm (hac g))]
      revert g
      decide
    · rw [hτs, if_congr (ha.eq_iff (a := g') (b := g)) rfl rfl]
      revert g g'
      decide
  · show e (τ o) (armStart g) = _
    rw [h2' g (τ o)]
    rcases o with _ | g'
    · rw [hτn, if_neg (Ne.symm (hac g)), if_pos rfl]
      revert g
      decide
    · rw [hτs, if_congr (ha.eq_iff (a := g') (b := g)) rfl rfl, if_neg (hac g')]
      revert g g'
      decide

/-! ### The second graph -/

/-- The vertices `1`, `6`, `7`, `3` of the second graph: the classes of the bimodules `X`,
`S X`, `S² X` and `c` over `M` and `N`, in the order of the rows of `dualMatrix`. -/
def dualFirst : Fin 4 → {v : Fin 8 // v ∈ ({1, 3, 6, 7} : Finset (Fin 8))} :=
  ![⟨1, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨3, by decide⟩]

/-- The vertices `0`, `2`, `5`, `4` of the second graph: the classes of the four bimodules over
`M` and `M`. -/
def dualSecond : Fin 4 → {w : Fin 8 // w ∉ ({1, 3, 6, 7} : Finset (Fin 8))} :=
  ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩]

/-- The map `dualFirst` is a bijection. -/
theorem dualFirst_bijective : Function.Bijective dualFirst := by decide

/-- The map `dualFirst` is surjective. -/
theorem dualFirst_surjective : Function.Surjective dualFirst := dualFirst_bijective.2

/-- The map `dualSecond` is a bijection. -/
theorem dualSecond_bijective : Function.Bijective dualSecond := by decide

/-- Every edge of the second graph joins a vertex among `1, 3, 6, 7` to a vertex among
`0, 2, 4, 5`. -/
theorem haagerupDual_bipartite (v w : Fin 8) (h : haagerupDual.adj v w ≠ 0) :
    v ∈ ({1, 3, 6, 7} : Finset (Fin 8)) ↔ ¬ w ∈ ({1, 3, 6, 7} : Finset (Fin 8)) := by
  revert v w
  decide

/-- The Gram matrix of the rows of the dual Haagerup graph at the vertices `dualFirst v` is
`dualMatrix`. -/
theorem haagerupDual_gram (v w : Fin 4) :
    ∑ u, haagerupDual.adj (dualFirst v).1 u * haagerupDual.adj (dualFirst w).1 u =
      dualMatrix v w := by
  fin_cases v <;> fin_cases w <;> decide

/-- **The second graph of the Haagerup pair is determined by its paths of length two.** A matrix
`e` of natural numbers without zero rows, with columns indexed by the vertices `1, 3, 6, 7` of
the graph, such that `∑ j, e j v * e j v'` is the number of paths of length two from `v` to `v'`,
is the matrix of the numbers of edges from the vertices `0, 2, 4, 5`, for a numbering of these by
the rows. -/
theorem haagerupDual_rigid (m : ℕ)
    (e : Fin m → {v : Fin 8 // v ∈ ({1, 3, 6, 7} : Finset (Fin 8))} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' = ∑ w, haagerupDual.adj v w * haagerupDual.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 8 // w ∉ ({1, 3, 6, 7} : Finset (Fin 8))},
      ∀ j v, e j v = haagerupDual.adj (σ j) v := by
  have hn : ∀ v w, ∑ k, e k (dualFirst v) * e k (dualFirst w) = dualMatrix v w := fun v w => by
    rw [← haagerupDual_gram v w]
    exact hgram _ _
  -- a row with an entry at `X` and none at `c`
  obtain ⟨one, h0, h3⟩ : ∃ k, e k (dualFirst 0) = 1 ∧ e k (dualFirst 3) = 0 := by
    by_contra hcon
    push Not at hcon
    have h00 : ∑ k, e k (dualFirst 0) * e k (dualFirst 0) = 2 := hn 0 0
    have h03 : ∑ k, e k (dualFirst 0) * e k (dualFirst 3) = 1 := hn 0 3
    have hle : ∀ k, e k (dualFirst 0) ≤ 1 := by
      intro k
      by_contra hk
      have h2 : 2 ≤ e k (dualFirst 0) := by omega
      have h4 : 4 ≤ e k (dualFirst 0) * e k (dualFirst 0) := by nlinarith
      have := Finset.single_le_sum (f := fun k => e k (dualFirst 0) * e k (dualFirst 0))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hmono : ∑ k, e k (dualFirst 0) * e k (dualFirst 0) ≤
        ∑ k, e k (dualFirst 0) * e k (dualFirst 3) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := hle k
      rcases Nat.eq_zero_or_pos (e k (dualFirst 0)) with hz | hp
      · rw [hz, Nat.zero_mul]
        exact Nat.zero_le _
      · have h1' : e k (dualFirst 0) = 1 := by omega
        have h2 := hcon k h1'
        rw [h1', Nat.one_mul, Nat.one_mul]
        omega
    omega
  obtain ⟨two, three, four, h12, h13, h14, h23, h24, h34, hN0, hN1, hN2, hN3⟩ :=
    exists_dual_labels (fun v k => e k (dualFirst v)) hn one h0 h3
  let τ : Fin 4 → Fin m := ![one, two, three, four]
  have hτinj : Function.Injective τ := by
    intro o o' h
    fin_cases o <;> fin_cases o' <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have hn0 : ∀ k, e k (dualFirst 0) = (if k = τ 0 then 1 else 0) + if k = τ 1 then 1 else 0 :=
    fun k => by
      have h := congrFun hN0 k
      rw [Pi.add_apply, Pi.single_apply, Pi.single_apply] at h
      exact h
  have hn1 : ∀ k, e k (dualFirst 1) = if k = τ 3 then 1 else 0 := fun k => by
    have h := congrFun hN1 k
    rw [Pi.single_apply] at h
    exact h
  have hn2 : ∀ k, e k (dualFirst 2) = if k = τ 3 then 1 else 0 := fun k => by
    have h := congrFun hN2 k
    rw [Pi.single_apply] at h
    exact h
  have hn3 : ∀ k, e k (dualFirst 3) =
      (if k = τ 1 then 1 else 0) + (if k = τ 2 then 1 else 0) + if k = τ 3 then 1 else 0 :=
    fun k => by
      have h := congrFun hN3 k
      rw [Pi.add_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply] at h
      exact h
  have hτsurj : Function.Surjective τ := by
    intro k
    by_contra hk
    push Not at hk
    obtain ⟨v, hv⟩ := hrow k
    obtain ⟨u, rfl⟩ := dualFirst_surjective v
    apply hv
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    have h3 := hk 3
    fin_cases u
    · exact (hn0 k).trans (by rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1)])
    · exact (hn1 k).trans (by rw [if_neg (Ne.symm h3)])
    · exact (hn2 k).trans (by rw [if_neg (Ne.symm h3)])
    · exact (hn3 k).trans (by
        rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3)])
  let τe : Fin 4 ≃ Fin m := Equiv.ofBijective τ ⟨hτinj, hτsurj⟩
  refine ⟨τe.symm.trans (Equiv.ofBijective dualSecond dualSecond_bijective), fun j v => ?_⟩
  obtain ⟨o, rfl⟩ := hτsurj j
  have ho : τe.symm (τ o) = o := τe.symm_apply_apply o
  obtain ⟨u, rfl⟩ := dualFirst_surjective v
  rw [Equiv.trans_apply, ho, Equiv.ofBijective_apply]
  clear ho
  have hiff : ∀ o', (τ o = τ o') ↔ o = o' := fun o' => hτinj.eq_iff
  fin_cases u
  · refine (hn0 (τ o)).trans ?_
    rw [if_congr (hiff 0) rfl rfl, if_congr (hiff 1) rfl rfl]
    clear hiff
    revert o
    decide
  · refine (hn1 (τ o)).trans ?_
    rw [if_congr (hiff 3) rfl rfl]
    clear hiff
    revert o
    decide
  · refine (hn2 (τ o)).trans ?_
    rw [if_congr (hiff 3) rfl rfl]
    clear hiff
    revert o
    decide
  · refine (hn3 (τ o)).trans ?_
    rw [if_congr (hiff 1) rfl rfl, if_congr (hiff 2) rfl rfl, if_congr (hiff 3) rfl rfl]
    clear hiff
    revert o
    decide

end Subfactor.HaagerupGram
