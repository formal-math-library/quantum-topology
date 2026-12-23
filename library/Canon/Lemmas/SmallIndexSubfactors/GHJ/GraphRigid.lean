import Canon.PrincipalGraph.IndexBelowFive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The graph 3311 is determined by its numbers of paths of length two

The graph 3311 is bipartite with the classes `0, 2, 4, 6, 7, 8` and `1, 3, 5`. For either class,
a matrix of natural numbers without zero rows, with columns indexed by the class, whose Gram
matrix is that of the paths of length two is the adjacency matrix, up to a numbering of its rows.

## Main statements

* `SmallIndexSubfactors.GHJ.ghj3311_rigid`: the class of the base vertex.
* `SmallIndexSubfactors.GHJ.ghj3311_rigid_odd`: the other class.
-/

open PointedGraph

namespace SmallIndexSubfactors

namespace GHJ

/-- A vector of naturals whose squares sum to one is a unit vector. -/
theorem exists_eq_ite_of_sum_mul_self {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℕ}
    (h : ∑ j, x j * x j = 1) : ∃ a, ∀ j, x j = if j = a then 1 else 0 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨a, fun j => ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)
  split_ifs with hj
  · subst hj
    have : x j * x j = 1 := by omega
    exact (mul_eq_one.1 this).1
  · have h2 : x a * x a + x j * x j ≤ ∑ j, x j * x j := by
      rw [← Finset.sum_pair (f := fun j => x j * x j) (Ne.symm hj)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have : x j * x j = 0 := by omega
    simpa using this

/-- A vector of naturals whose squares sum to two and that is one at two places vanishes
elsewhere. -/
theorem eq_ite_of_sum_mul_self_eq_two {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℕ}
    (h : ∑ j, x j * x j = 2) {a b : α} (hab : a ≠ b) (ha : x a = 1) (hb : x b = 1) (j : α) :
    x j = (if j = a then 1 else 0) + if j = b then 1 else 0 := by
  by_cases hja : j = a
  · subst hja
    simp [ha, hab]
  by_cases hjb : j = b
  · subst hjb
    simp [hb, hja]
  · have h2 : x a * x a + x b * x b + x j * x j ≤ ∑ j, x j * x j := by
      have h3 := Finset.sum_le_univ_sum_of_nonneg (f := fun j => x j * x j) (s := {a, b, j})
        fun _ => Nat.zero_le _
      rw [Finset.sum_insert (by simp [hab, Ne.symm hja]), Finset.sum_pair (Ne.symm hjb)] at h3
      omega
    have : x j * x j = 0 := by
      rw [ha, hb] at h2
      omega
    simp [hja, hjb, by simpa using this]

/-- A vector of naturals with a given unit entry splits off its square. -/
theorem sum_mul_self_eq_one_add {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℕ} {a : α}
    (ha : x a = 1) :
    ∑ j, x j * x j = 1 + ∑ j, (if j = a then 0 else x j) * (if j = a then 0 else x j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, ha]
  refine congrArg (1 + ·) ?_
  rw [Nat.zero_mul, Nat.zero_add]
  exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]

/-- A vector of naturals whose squares sum to two has exactly two unit entries. -/
theorem exists_eq_ite_add_of_sum_mul_self {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℕ}
    (h : ∑ j, x j * x j = 2) :
    ∃ a b, a ≠ b ∧ ∀ j, x j = (if j = a then 1 else 0) + if j = b then 1 else 0 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne two_ne_zero)
  have hle := Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)
  have hxa : x a = 1 := by
    have h0 : x a ≠ 0 := fun h0 => ha (by rw [h0, Nat.mul_zero])
    by_contra h1
    have := Nat.mul_le_mul (show 2 ≤ x a by omega) (show 2 ≤ x a by omega)
    omega
  have h1 := sum_mul_self_eq_one_add hxa
  obtain ⟨b, hb⟩ := exists_eq_ite_of_sum_mul_self (x := fun j => if j = a then 0 else x j)
    (by omega)
  have hba : a ≠ b := fun hab => by simpa [hab] using hb b
  refine ⟨a, b, hba, fun j => ?_⟩
  by_cases hj : j = a
  · subst hj
    simp [hxa, hba]
  · simpa [hj] using hb j

/-- The vertices of the class of the base. -/
abbrev EvenVertex : Type :=
  {v : Fin 9 // v ∈ ({0, 2, 4, 6, 7, 8} : Finset (Fin 9))}

/-- The vertices of the other class. -/
abbrev OddVertex : Type :=
  {v : Fin 9 // v ∈ ({1, 3, 5} : Finset (Fin 9))}

/-- Edges join the two classes. -/
theorem ghj3311_bipartite (v w : Fin 9) (h : ghj3311.adj v w ≠ 0) :
    v ∈ ({0, 2, 4, 6, 7, 8} : Finset (Fin 9)) ↔
      ¬ w ∈ ({0, 2, 4, 6, 7, 8} : Finset (Fin 9)) := by
  revert v w
  decide

/-- Edges join the two classes, seen from the odd one. -/
theorem ghj3311_bipartite_odd (v w : Fin 9) (h : ghj3311.adj v w ≠ 0) :
    v ∈ ({1, 3, 5} : Finset (Fin 9)) ↔ ¬ w ∈ ({1, 3, 5} : Finset (Fin 9)) := by
  revert v w
  decide

/-- **The graph 3311 is determined by its paths of length two at the class of the base.** -/
theorem ghj3311_rigid (m : ℕ) (e : Fin m → EvenVertex → ℕ) (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : EvenVertex, ∑ j, e j v * e j v' =
      ∑ w, ghj3311.adj v w * ghj3311.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 9 // w ∉ ({0, 2, 4, 6, 7, 8} : Finset (Fin 9))},
      ∀ j v, e j v = ghj3311.adj (σ j) v := by
  obtain ⟨a0, h0⟩ := exists_eq_ite_of_sum_mul_self (x := fun j => e j ⟨0, by decide⟩)
    ((hgram ⟨0, by decide⟩ ⟨0, by decide⟩).trans (by decide))
  obtain ⟨a6, h6⟩ := exists_eq_ite_of_sum_mul_self (x := fun j => e j ⟨6, by decide⟩)
    ((hgram ⟨6, by decide⟩ ⟨6, by decide⟩).trans (by decide))
  obtain ⟨a7, h7⟩ := exists_eq_ite_of_sum_mul_self (x := fun j => e j ⟨7, by decide⟩)
    ((hgram ⟨7, by decide⟩ ⟨7, by decide⟩).trans (by decide))
  obtain ⟨a8, h8⟩ := exists_eq_ite_of_sum_mul_self (x := fun j => e j ⟨8, by decide⟩)
    ((hgram ⟨8, by decide⟩ ⟨8, by decide⟩).trans (by decide))
  have at0 : ∀ v, e a0 v = ∑ w, ghj3311.adj v.1 w * ghj3311.adj 0 w := fun v => by
    rw [← hgram v ⟨0, by decide⟩]
    simp [h0]
  have at6 : ∀ v, e a6 v = ∑ w, ghj3311.adj v.1 w * ghj3311.adj 6 w := fun v => by
    rw [← hgram v ⟨6, by decide⟩]
    simp [h6]
  have at7 : ∀ v, e a7 v = ∑ w, ghj3311.adj v.1 w * ghj3311.adj 7 w := fun v => by
    rw [← hgram v ⟨7, by decide⟩]
    simp [h7]
  have h78 : a8 = a7 := by
    have h : e a7 ⟨8, by decide⟩ = 1 := (at7 _).trans (by decide)
    rw [h8] at h
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h
    exact zero_ne_one h
  have h07 : a0 ≠ a7 := fun h => by
    have h' : e a0 ⟨7, by decide⟩ = 0 := (at0 _).trans (by decide)
    rw [h, h7, if_pos rfl] at h'
    exact one_ne_zero h'
  have h06 : a0 ≠ a6 := fun h => by
    have h' : e a0 ⟨6, by decide⟩ = 0 := (at0 _).trans (by decide)
    rw [h, h6, if_pos rfl] at h'
    exact one_ne_zero h'
  have h76 : a7 ≠ a6 := fun h => by
    have h' : e a7 ⟨6, by decide⟩ = 0 := (at7 _).trans (by decide)
    rw [h, h6, if_pos rfl] at h'
    exact one_ne_zero h'
  have h2 := eq_ite_of_sum_mul_self_eq_two (x := fun j => e j ⟨2, by decide⟩)
    ((hgram ⟨2, by decide⟩ ⟨2, by decide⟩).trans (by decide)) h07
    ((at0 _).trans (by decide)) ((at7 _).trans (by decide))
  have h4 := eq_ite_of_sum_mul_self_eq_two (x := fun j => e j ⟨4, by decide⟩)
    ((hgram ⟨4, by decide⟩ ⟨4, by decide⟩).trans (by decide)) h76
    ((at7 _).trans (by decide)) ((at6 _).trans (by decide))
  -- the rows are `a0`, `a7`, `a6`
  let τ : Fin 3 → Fin m := ![a0, a7, a6]
  have hτ : Function.Bijective τ := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · intro j
      by_contra hj
      push Not at hj
      have j0 : j ≠ a0 := Ne.symm (hj 0)
      have j7 : j ≠ a7 := Ne.symm (hj 1)
      have j6 : j ≠ a6 := Ne.symm (hj 2)
      obtain ⟨⟨v, hv⟩, hne⟩ := hrow j
      apply hne
      fin_cases hv <;> simp [h0, h2, h4, h6, h7, h8, h78, j0, j7, j6]
  let odd : Fin 3 → {w : Fin 9 // w ∉ ({0, 2, 4, 6, 7, 8} : Finset (Fin 9))} :=
    ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]
  have hodd : Function.Bijective odd := by decide
  refine ⟨(Equiv.ofBijective τ hτ).symm.trans (Equiv.ofBijective odd hodd), fun j v => ?_⟩
  obtain ⟨i, rfl⟩ := hτ.2 j
  rw [Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_apply]
  fin_cases i <;> refine Eq.trans (by first | exact at0 v | exact at7 v | exact at6 v) ?_ <;>
    revert v <;> decide

/-- **The graph 3311 is determined by its paths of length two at the other class.** -/
theorem ghj3311_rigid_odd (m : ℕ) (e : Fin m → OddVertex → ℕ) (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : OddVertex, ∑ j, e j v * e j v' =
      ∑ w, ghj3311.adj v w * ghj3311.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 9 // w ∉ ({1, 3, 5} : Finset (Fin 9))},
      ∀ j v, e j v = ghj3311.adj (σ j) v := by
  -- the entries at the two ends of the middle vertex
  obtain ⟨a, b, hab, h1⟩ := exists_eq_ite_add_of_sum_mul_self
    (x := fun j => e j ⟨1, by decide⟩) ((hgram ⟨1, by decide⟩ ⟨1, by decide⟩).trans (by decide))
  obtain ⟨c, d, hcd, h5⟩ := exists_eq_ite_add_of_sum_mul_self
    (x := fun j => e j ⟨5, by decide⟩) ((hgram ⟨5, by decide⟩ ⟨5, by decide⟩).trans (by decide))
  have h13 : e a ⟨3, by decide⟩ + e b ⟨3, by decide⟩ = 1 := by
    have h := (hgram ⟨1, by decide⟩ ⟨3, by decide⟩).trans (show _ = 1 by decide)
    simpa [h1, add_mul, Finset.sum_add_distrib] using h
  have h53 : e c ⟨3, by decide⟩ + e d ⟨3, by decide⟩ = 1 := by
    have h := (hgram ⟨5, by decide⟩ ⟨3, by decide⟩).trans (show _ = 1 by decide)
    simpa [h5, add_mul, Finset.sum_add_distrib] using h
  obtain ⟨a, b, hab, h1, ha3, hb3⟩ : ∃ a b, a ≠ b ∧ (∀ j, e j ⟨1, by decide⟩ =
      (if j = a then 1 else 0) + if j = b then 1 else 0) ∧
      e a ⟨3, by decide⟩ = 0 ∧ e b ⟨3, by decide⟩ = 1 := by
    rcases Nat.eq_zero_or_pos (e a ⟨3, by decide⟩) with h | h
    · exact ⟨a, b, hab, h1, h, by omega⟩
    · exact ⟨b, a, Ne.symm hab, fun j => (h1 j).trans (add_comm _ _), by omega, by omega⟩
  obtain ⟨c, d, hcd, h5, hc3, hd3⟩ : ∃ c d, c ≠ d ∧ (∀ j, e j ⟨5, by decide⟩ =
      (if j = c then 1 else 0) + if j = d then 1 else 0) ∧
      e c ⟨3, by decide⟩ = 1 ∧ e d ⟨3, by decide⟩ = 0 := by
    rcases Nat.eq_zero_or_pos (e d ⟨3, by decide⟩) with h | h
    · exact ⟨c, d, hcd, h5, by omega, h⟩
    · exact ⟨d, c, Ne.symm hcd, fun j => (h5 j).trans (add_comm _ _), by omega, by omega⟩
  have hout : e a ⟨5, by decide⟩ + e b ⟨5, by decide⟩ = 0 := by
    have h := (hgram ⟨1, by decide⟩ ⟨5, by decide⟩).trans (show _ = 0 by decide)
    simpa [h1, add_mul, Finset.sum_add_distrib] using h
  simp only [h5] at hout
  have hac : a ≠ c := fun h => by simp [h] at hout
  have had : a ≠ d := fun h => by simp [h] at hout
  have hbc : b ≠ c := fun h => by simp [h] at hout
  have hbd : b ≠ d := fun h => by simp [h] at hout
  have hsum := (hgram ⟨3, by decide⟩ ⟨3, by decide⟩).trans (show _ = 4 by decide)
  rw [sum_mul_self_eq_one_add (x := fun j => e j ⟨3, by decide⟩) hb3,
    sum_mul_self_eq_one_add (a := c)
      (x := fun j => if j = b then 0 else e j ⟨3, by decide⟩) (by simp [Ne.symm hbc, hc3])] at hsum
  obtain ⟨p, q, hpq, h3⟩ := exists_eq_ite_add_of_sum_mul_self
    (x := fun j => if j = c then 0 else if j = b then 0 else e j ⟨3, by decide⟩) (by omega)
  have hp := h3 p
  have hq := h3 q
  simp only [Fin.isValue, ↓reduceIte, hpq, add_zero, Ne.symm hpq, zero_add] at hp hq
  have hpa : p ≠ a := fun h => by simp [h, ha3, hab, hac] at hp
  have hpb : p ≠ b := fun h => by simp [h] at hp
  have hpc : p ≠ c := fun h => by simp [h] at hp
  have hpd : p ≠ d := fun h => by simp [h, hd3] at hp
  have hqa : q ≠ a := fun h => by simp [h, ha3] at hq
  have hqb : q ≠ b := fun h => by simp [h] at hq
  have hqc : q ≠ c := fun h => by simp [h] at hq
  have hqd : q ≠ d := fun h => by simp [h, hd3] at hq
  have h3' : ∀ j, e j ⟨3, by decide⟩ = (if j = b then 1 else 0) + (if j = c then 1 else 0) +
      (if j = p then 1 else 0) + if j = q then 1 else 0 := by
    intro j
    by_cases hjb : j = b
    · subst hjb
      simp [hb3, hbc, Ne.symm hpb, Ne.symm hqb]
    by_cases hjc : j = c
    · subst hjc
      simp [hc3, hjb, Ne.symm hpc, Ne.symm hqc]
    simpa [hjb, hjc] using h3 j
  -- the rows
  let τ : Fin 6 → Fin m := ![a, b, c, d, p, q]
  have hτ : Function.Bijective τ := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · intro j
      by_contra hj
      push Not at hj
      obtain ⟨⟨v, hv⟩, hne⟩ := hrow j
      apply hne
      have ja : j ≠ a := Ne.symm (hj 0)
      have jb : j ≠ b := Ne.symm (hj 1)
      have jc : j ≠ c := Ne.symm (hj 2)
      have jd : j ≠ d := Ne.symm (hj 3)
      have jp : j ≠ p := Ne.symm (hj 4)
      have jq : j ≠ q := Ne.symm (hj 5)
      fin_cases hv <;> simp [h1, h3', h5, ja, jb, jc, jd, jp, jq]
  let even : Fin 6 → {w : Fin 9 // w ∉ ({1, 3, 5} : Finset (Fin 9))} :=
    ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
      ⟨8, by decide⟩]
  have heven : Function.Bijective even := by decide
  refine ⟨(Equiv.ofBijective τ hτ).symm.trans (Equiv.ofBijective even heven), fun j v => ?_⟩
  obtain ⟨i, rfl⟩ := hτ.2 j
  rw [Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_apply]
  obtain ⟨v, hv⟩ := v
  have hτ' : ∀ k, τ i = τ k ↔ i = k := fun k => hτ.1.eq_iff
  fin_cases hv <;> simp only [h1, h3', h5, show a = τ 0 from rfl, show b = τ 1 from rfl,
    show c = τ 2 from rfl, show d = τ 3 from rfl, show p = τ 4 from rfl, show q = τ 5 from rfl,
    hτ'] <;> clear * - <;> revert i <;> decide

end GHJ

end SmallIndexSubfactors
