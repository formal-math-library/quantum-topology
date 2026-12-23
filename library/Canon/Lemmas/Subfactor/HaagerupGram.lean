import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Gram matrices of the Haagerup pair of graphs

The Haagerup subfactor `N ≤ M` has six irreducible `N`-`N` bimodules `S^g` and `S^g Y`, with `g`
in `ℤ/3`, and `M = N ⊕ Y`. Tensoring with `M` acts on them by the matrix `1 + R`, where `R` is
multiplication by `Y`, which sends `S^g` to `S^g Y` and `S^g Y` to `S^g + ∑ h, S^h Y`. This file
holds the counting arguments which recover the two principal graphs from the dimensions of spaces
of bimodule maps, as statements on matrices and vectors of natural numbers; no bimodule occurs.

The index set of the group is any finite type `ι`; the classes `S^g` are the elements `Sum.inl g`
and the classes `S^g Y` the elements `Sum.inr g` of `ι ⊕ ι`.

## Main statements

* `Subfactor.HaagerupGram.evenMatrix ι`: the matrix `1 + R` on `ι ⊕ ι`.
* `Subfactor.HaagerupGram.gram_eq_one`: a matrix of natural numbers that commutes with
  `evenMatrix ι`, has non-zero diagonal entries at the `Sum.inl i` and a column of the identity
  matrix at one `Sum.inl i₀`, is the identity matrix. With `G v w` the dimension of the space of
  maps between the bimodules of `v` and `w`, it says that these are irreducible and pairwise
  non-isomorphic.
* `Subfactor.HaagerupGram.exists_odd_labels`: vectors `m v` of natural numbers, for `v` in
  `ι ⊕ ι`, with the scalar products `evenMatrix ι v w` are `m (inl i) = e (a i)` and
  `m (inr i) = e (a i) + e c` for distinct indices `a i` and `c`. For the Haagerup subfactor
  these are the four odd vertices of the principal graph, with its nine edges.
* `Subfactor.HaagerupGram.exists_dual_labels`: four vectors with the scalar products
  `dualMatrix`, the first with a coordinate `1` at a given index `one` where the last one
  vanishes, are `e one + e two`, `e four`, `e four` and `e two + e three + e four`. These are
  the four even vertices of the dual principal graph, with its seven edges.
-/

namespace Subfactor.HaagerupGram

open Matrix

section Even

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of tensoring with `M = N ⊕ Y` on the classes `S^g` (at `Sum.inl g`) and `S^g Y`
(at `Sum.inr g`) of a category with the fusion rules `S^g Y Y = S^g + ∑ h, S^h Y`: in blocks,
`1`, `1`, `1` and `1 + J`, with `J` the matrix all of whose entries are `1`. -/
def evenMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℕ :=
  Matrix.fromBlocks 1 1 1 (1 + Matrix.of fun _ _ => 1)

/-- The entry of `evenMatrix ι` at `S^i`, `S^j`. -/
theorem evenMatrix_inl_inl (i j : ι) :
    evenMatrix ι (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [evenMatrix, Matrix.one_apply]

/-- The entry of `evenMatrix ι` at `S^i`, `S^j Y`. -/
theorem evenMatrix_inl_inr (i j : ι) :
    evenMatrix ι (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [evenMatrix, Matrix.one_apply]

/-- The entry of `evenMatrix ι` at `S^i Y`, `S^j`. -/
theorem evenMatrix_inr_inl (i j : ι) :
    evenMatrix ι (Sum.inr i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [evenMatrix, Matrix.one_apply]

/-- The entry of `evenMatrix ι` at `S^i Y`, `S^j Y`. -/
theorem evenMatrix_inr_inr (i j : ι) :
    evenMatrix ι (Sum.inr i) (Sum.inr j) = (if i = j then 1 else 0) + 1 := by
  simp [evenMatrix, Matrix.one_apply]

/-- **The even vertices.** A matrix `G` of natural numbers that commutes with `evenMatrix ι`,
whose diagonal entries at the indices `Sum.inl i` are not zero and whose column at one index
`Sum.inl i₀` is that of the identity matrix, is the identity matrix. -/
theorem gram_eq_one (G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℕ)
    (hdiag : ∀ i, 1 ≤ G (Sum.inl i) (Sum.inl i))
    (hcomm : G * evenMatrix ι = evenMatrix ι * G) (i₀ : ι)
    (h0 : ∀ v, G v (Sum.inl i₀) = if v = Sum.inl i₀ then 1 else 0) : G = 1 := by
  have h : ∀ v w, ∑ u, G v u * evenMatrix ι u w = ∑ u, evenMatrix ι v u * G u w := fun v w => by
    have := congrFun (congrFun hcomm v) w
    simpa [Matrix.mul_apply] using this
  -- the four blocks of the commutation relation
  have h11 : ∀ i j, G (Sum.inl i) (Sum.inr j) = G (Sum.inr i) (Sum.inl j) := by
    intro i j
    have := h (Sum.inl i) (Sum.inl j)
    simpa [Fintype.sum_sum_type, evenMatrix_inl_inl, evenMatrix_inl_inr, evenMatrix_inr_inl]
      using this
  have h12 : ∀ i j, G (Sum.inl i) (Sum.inl j) + ∑ k, G (Sum.inl i) (Sum.inr k) =
      G (Sum.inr i) (Sum.inr j) := by
    intro i j
    have := h (Sum.inl i) (Sum.inr j)
    simp [Fintype.sum_sum_type, evenMatrix_inl_inl, evenMatrix_inl_inr, evenMatrix_inr_inr,
      mul_add, Finset.sum_add_distrib] at this
    omega
  have h21 : ∀ i j, G (Sum.inr i) (Sum.inr j) =
      G (Sum.inl i) (Sum.inl j) + ∑ k, G (Sum.inr k) (Sum.inl j) := by
    intro i j
    have := h (Sum.inr i) (Sum.inl j)
    simp [Fintype.sum_sum_type, evenMatrix_inl_inl, evenMatrix_inr_inl, evenMatrix_inr_inr,
      add_mul, Finset.sum_add_distrib] at this
    omega
  have h22 : ∀ i j, ∑ k, G (Sum.inr i) (Sum.inr k) = ∑ k, G (Sum.inr k) (Sum.inr j) := by
    intro i j
    have := h (Sum.inr i) (Sum.inr j)
    simp [Fintype.sum_sum_type, evenMatrix_inl_inr, evenMatrix_inr_inl, evenMatrix_inr_inr,
      add_mul, mul_add, Finset.sum_add_distrib, h11] at this
    omega
  -- the blocks off the diagonal vanish
  have hc0 : ∀ k, G (Sum.inr k) (Sum.inl i₀) = 0 := fun k => by simp [h0]
  have hb : ∀ i k, G (Sum.inl i) (Sum.inr k) = 0 := by
    intro i k
    have h1 := h12 i i₀
    have h2 := h21 i i₀
    have h3 : ∑ k, G (Sum.inl i) (Sum.inr k) = 0 := by
      simp only [hc0, Finset.sum_const_zero, add_zero] at h2
      omega
    exact (Finset.sum_eq_zero_iff.1 h3) k (Finset.mem_univ k)
  have hc : ∀ i j, G (Sum.inr i) (Sum.inl j) = 0 := fun i j => by rw [← h11, hb]
  -- the diagonal blocks agree, and their rows add up to `1`
  have hd : ∀ i j, G (Sum.inr i) (Sum.inr j) = G (Sum.inl i) (Sum.inl j) := by
    intro i j
    have h1 := h12 i j
    simp only [hb, Finset.sum_const_zero, add_zero] at h1
    exact h1.symm
  have hrow : ∀ i, ∑ k, G (Sum.inl i) (Sum.inl k) = 1 := by
    intro i
    have h1 := h22 i i₀
    simp only [hd] at h1
    rw [h1]
    simp [h0]
  have ha : ∀ i j, G (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
    intro i j
    have h1 := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 := hdiag i
    have h3 : ∑ k ∈ Finset.univ.erase i, G (Sum.inl i) (Sum.inl k) = 0 := by omega
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      omega
    · rw [if_neg hij]
      exact (Finset.sum_eq_zero_iff.1 h3) j (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
  ext v w
  rcases v with i | i <;> rcases w with j | j
  · simp [ha, Matrix.one_apply]
  · simp [hb]
  · simp [hc]
  · simp [hd, ha, Matrix.one_apply]

end Even

section Indicator

variable {κ : Type*} [DecidableEq κ]

/-- The indicator of a set with one element is a coordinate vector. -/
theorem indicator_singleton (a : κ) :
    (fun k => if k ∈ ({a} : Finset κ) then (1 : ℕ) else 0) = Pi.single a 1 := by
  funext k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [hk]

/-- The indicator of a set with two elements is the sum of two coordinate vectors. -/
theorem indicator_pair {a b : κ} (hab : a ≠ b) :
    (fun k => if k ∈ ({a, b} : Finset κ) then (1 : ℕ) else 0) = Pi.single a 1 + Pi.single b 1 := by
  funext k
  by_cases hka : k = a
  · subst hka
    simp [hab]
  · by_cases hkb : k = b
    · subst hkb
      simp [hka]
    · simp [hka, hkb]

/-- The indicator of a set with three elements is the sum of three coordinate vectors. -/
theorem indicator_triple {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (fun k => if k ∈ ({a, b, c} : Finset κ) then (1 : ℕ) else 0) =
      Pi.single a 1 + Pi.single b 1 + Pi.single c 1 := by
  funext k
  by_cases hka : k = a
  · subst hka
    simp [hab, hac]
  · by_cases hkb : k = b
    · subst hkb
      simp [hka, hbc]
    · by_cases hkc : k = c
      · subst hkc
        simp [hka, hkb]
      · simp [hka, hkb, hkc]

variable [Fintype κ]

/-- A vector of natural numbers whose squares add up to at most three is the indicator of a
finite set, whose cardinality is the sum of the squares. -/
theorem exists_finset_of_sum_sq_le_three (f : κ → ℕ) (h : ∑ k, f k * f k ≤ 3) :
    ∃ S : Finset κ, (∀ k, f k = if k ∈ S then 1 else 0) ∧ S.card = ∑ k, f k * f k := by
  have hle : ∀ k, f k ≤ 1 := by
    intro k
    by_contra hk
    have h2 : 2 ≤ f k := by omega
    have h4 : 4 ≤ f k * f k := by nlinarith
    have := Finset.single_le_sum (f := fun k => f k * f k) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  refine ⟨Finset.univ.filter fun k => f k = 1, fun k => ?_, ?_⟩
  · have := hle k
    by_cases hk : f k = 1
    · simp [hk]
    · have h0 : f k = 0 := by omega
      simp [h0]
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hle k
    by_cases hk : f k = 1
    · simp [hk]
    · have h0 : f k = 0 := by omega
      simp [h0]

/-- The scalar product of the indicators of two finite sets is the cardinality of their
intersection. -/
theorem sum_indicator_mul_indicator (S T : Finset κ) :
    ∑ k, (if k ∈ S then 1 else 0) * (if k ∈ T then 1 else 0) = (S ∩ T).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S ∩ T)]
  have h1 : ∑ k ∈ Finset.univ.filter (· ∈ S ∩ T),
      (if k ∈ S then 1 else 0) * (if k ∈ T then 1 else 0) = ∑ k ∈ S ∩ T, 1 := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_inter] at hk
    simp [hk.1, hk.2]
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k ∈ S ∩ T),
      (if k ∈ S then 1 else 0) * (if k ∈ T then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_inter] at hk
    by_cases hS : k ∈ S
    · have hT : k ∉ T := fun hT => hk.2 ⟨hS, hT⟩
      simp [hT]
    · simp [hS]
  rw [h1, h2, add_zero]

end Indicator

section Odd

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The odd vertices.** Let `m v`, for `v` in `ι ⊕ ι`, be vectors of natural numbers whose
scalar products are the entries of `evenMatrix ι`. Then there are distinct indices `a i`, for
`i` in `ι`, and one more index `c` such that `m (Sum.inl i)` is the coordinate vector at `a i`
and `m (Sum.inr i)` is the sum of the coordinate vectors at `a i` and at `c`. -/
theorem exists_odd_labels [Nonempty ι] (m : ι ⊕ ι → κ → ℕ)
    (hm : ∀ v w, ∑ k, m v k * m w k = evenMatrix ι v w) :
    ∃ (a : ι → κ) (c : κ), Function.Injective a ∧ (∀ i, a i ≠ c) ∧
      (∀ i, m (Sum.inl i) = Pi.single (a i) 1) ∧
      ∀ i, m (Sum.inr i) = Pi.single (a i) 1 + Pi.single c 1 := by
  -- every vector is the indicator of a finite set
  have hS : ∀ v, ∃ S : Finset κ, (∀ k, m v k = if k ∈ S then 1 else 0) ∧
      S.card = ∑ k, m v k * m v k := fun v =>
    exists_finset_of_sum_sq_le_three (m v) (by
      rw [hm v v]
      rcases v with i | i
      · simp [evenMatrix_inl_inl]
      · simp [evenMatrix_inr_inr])
  choose S hS hcard using hS
  have hinter : ∀ v w, (S v ∩ S w).card = evenMatrix ι v w := by
    intro v w
    rw [← hm v w, ← sum_indicator_mul_indicator]
    exact Finset.sum_congr rfl fun k _ => by rw [hS v k, hS w k]
  -- the sets of the `inl i` are singletons
  have h1 : ∀ i, ∃ a, S (Sum.inl i) = {a} := fun i =>
    Finset.card_eq_one.1 (by rw [hcard, hm, evenMatrix_inl_inl, if_pos rfl])
  choose a ha using h1
  -- the sets of the `inr i` are pairs containing `a i`
  have hmem : ∀ i, a i ∈ S (Sum.inr i) := by
    intro i
    have h := hinter (Sum.inl i) (Sum.inr i)
    rw [evenMatrix_inl_inr, if_pos rfl, ha] at h
    by_contra hn
    rw [Finset.singleton_inter_of_notMem hn] at h
    simp at h
  have h2 : ∀ i, ∃ c, c ≠ a i ∧ S (Sum.inr i) = {a i, c} := by
    intro i
    have hc2 : (S (Sum.inr i)).card = 2 := by
      rw [hcard, hm, evenMatrix_inr_inr, if_pos rfl]
    have hc1 : ((S (Sum.inr i)).erase (a i)).card = 1 := by
      rw [Finset.card_erase_of_mem (hmem i), hc2]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hc1
    have hcm : c ∈ (S (Sum.inr i)).erase (a i) := by rw [hc]; exact Finset.mem_singleton_self c
    refine ⟨c, (Finset.mem_erase.1 hcm).1, ?_⟩
    rw [← Finset.insert_erase (hmem i), hc]
  choose c hca hc using h2
  have hnot : ∀ i j, i ≠ j → a i ∉ S (Sum.inr j) := by
    intro i j hij hn
    have h := hinter (Sum.inl i) (Sum.inr j)
    rw [evenMatrix_inl_inr, if_neg hij, ha, Finset.singleton_inter_of_mem hn] at h
    simp at h
  have hainj : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact hnot i j hne (hij ▸ hmem j)
  -- the second elements of the pairs agree
  have hceq : ∀ i j, c i = c j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have h := hinter (Sum.inr i) (Sum.inr j)
    rw [evenMatrix_inr_inr, if_neg hij, zero_add] at h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
    have hxm : x ∈ S (Sum.inr i) ∩ S (Sum.inr j) := by rw [hx]; exact Finset.mem_singleton_self x
    rw [Finset.mem_inter] at hxm
    obtain ⟨hxi, hxj⟩ := hxm
    rw [hc i, Finset.mem_insert, Finset.mem_singleton] at hxi
    rw [hc j, Finset.mem_insert, Finset.mem_singleton] at hxj
    rcases hxi with rfl | rfl
    · exact absurd (by rw [hc j, Finset.mem_insert, Finset.mem_singleton]; exact hxj)
        (hnot i j hij)
    · rcases hxj with h' | h'
      · exact absurd (by rw [hc i, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr h'.symm)
          (hnot j i (Ne.symm hij))
      · exact h'
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨a, c i₀, hainj, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hceq i₀ i]
    exact (hca i).symm
  · rw [← indicator_singleton, ← ha i]
    exact funext (hS _)
  · rw [← indicator_pair (by rw [hceq i₀ i]; exact (hca i).symm), hceq i₀ i, ← hc i]
    exact funext (hS _)

end Odd

section Dual

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The matrix `1 + L` of the Haagerup fusion rules on the classes `X`, `S X`, `S² X` and `c`
of bimodules with one action of `N` and one of `M`: here `L` is multiplication by `Y`, with
`Y X = X + c`, `Y S X = S² X + c`, `Y S² X = S X + c` and `Y c = X + S X + S² X + 2 c`. -/
def dualMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  !![2, 0, 0, 1; 0, 1, 1, 1; 0, 1, 1, 1; 1, 1, 1, 3]

/-- **The dual graph.** Let `n 0`, `n 1`, `n 2`, `n 3` be vectors of natural numbers whose
scalar products are the entries of `dualMatrix`, and let `one` be an index at which `n 0` has the
coordinate `1` and `n 3` the coordinate `0`. Then there are indices `two`, `three`, `four`, all
different and different from `one`, such that `n 0` is the sum of the coordinate vectors at `one`
and `two`, both `n 1` and `n 2` are the coordinate vector at `four`, and `n 3` is the sum of the
coordinate vectors at `two`, `three` and `four`. -/
theorem exists_dual_labels (n : Fin 4 → κ → ℕ)
    (hn : ∀ v w, ∑ k, n v k * n w k = dualMatrix v w) (one : κ) (h0 : n 0 one = 1)
    (h3 : n 3 one = 0) :
    ∃ two three four : κ, one ≠ two ∧ one ≠ three ∧ one ≠ four ∧ two ≠ three ∧ two ≠ four ∧
      three ≠ four ∧ n 0 = Pi.single one 1 + Pi.single two 1 ∧ n 1 = Pi.single four 1 ∧
      n 2 = Pi.single four 1 ∧ n 3 = Pi.single two 1 + Pi.single three 1 + Pi.single four 1 := by
  have hS : ∀ v, ∃ S : Finset κ, (∀ k, n v k = if k ∈ S then 1 else 0) ∧
      S.card = ∑ k, n v k * n v k := fun v =>
    exists_finset_of_sum_sq_le_three (n v) (by
      rw [hn v v]
      fin_cases v <;> simp [dualMatrix])
  choose S hS hcard using hS
  have hinter : ∀ v w, (S v ∩ S w).card = dualMatrix v w := by
    intro v w
    rw [← hn v w, ← sum_indicator_mul_indicator]
    exact Finset.sum_congr rfl fun k _ => by rw [hS v k, hS w k]
  have hmem : ∀ v k, k ∈ S v ↔ n v k = 1 := by
    intro v k
    rw [hS v k]
    by_cases hk : k ∈ S v <;> simp [hk]
  -- the set of `1` is a singleton `{four}`, and it is the set of `2`
  obtain ⟨four, h1⟩ := Finset.card_eq_one.1
    (show (S 1).card = 1 by rw [hcard, hn]; simp [dualMatrix])
  obtain ⟨four', h2⟩ := Finset.card_eq_one.1
    (show (S 2).card = 1 by rw [hcard, hn]; simp [dualMatrix])
  have h12 := hinter 1 2
  have hff : four' = four := by
    by_contra hne
    rw [h1, h2, Finset.singleton_inter_of_notMem (by simpa using Ne.symm hne)] at h12
    simp [dualMatrix] at h12
  subst hff
  -- the set of `0` is a pair `{one, two}`
  have hone0 : one ∈ S 0 := (hmem 0 one).2 h0
  have hc0 : ((S 0).erase one).card = 1 := by
    rw [Finset.card_erase_of_mem hone0, hcard, hn]
    simp [dualMatrix]
  obtain ⟨two, htwo⟩ := Finset.card_eq_one.1 hc0
  have htwom : two ∈ (S 0).erase one := by rw [htwo]; exact Finset.mem_singleton_self two
  have hS0 : S 0 = {one, two} := by rw [← Finset.insert_erase hone0, htwo]
  have h12' : one ≠ two := (Finset.mem_erase.1 htwom).1.symm
  -- `four` is not in the set of `0`
  have hfour0 : four' ∉ S 0 := by
    intro hmem0
    have h := hinter 1 0
    rw [h1, Finset.singleton_inter_of_mem hmem0] at h
    simp [dualMatrix] at h
  have h14 : one ≠ four' := fun h => hfour0 (h ▸ hone0)
  have h24 : two ≠ four' := fun h => hfour0 (h ▸ (Finset.mem_erase.1 htwom).2)
  -- the set of `3` contains `four` and `two`, not `one`
  have hfour3 : four' ∈ S 3 := by
    by_contra hnm
    have h := hinter 1 3
    rw [h1, Finset.singleton_inter_of_notMem hnm] at h
    simp [dualMatrix] at h
  have hone3 : one ∉ S 3 := fun h => by
    have := (hmem 3 one).1 h
    omega
  have htwo3 : two ∈ S 3 := by
    by_contra hnm
    have h := hinter 0 3
    have hempty : S 0 ∩ S 3 = ∅ := by
      rw [hS0]
      ext k
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl)
      · exact hone3
      · exact hnm
    rw [hempty] at h
    simp [dualMatrix] at h
  have hc3 : (((S 3).erase two).erase four').card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm h24, hfour3⟩),
      Finset.card_erase_of_mem htwo3, hcard, hn]
    simp [dualMatrix]
  obtain ⟨three, hthree⟩ := Finset.card_eq_one.1 hc3
  have hthreem : three ∈ ((S 3).erase two).erase four' := by
    rw [hthree]; exact Finset.mem_singleton_self three
  rw [Finset.mem_erase, Finset.mem_erase] at hthreem
  obtain ⟨h34, h32, hthree3⟩ := hthreem
  have hS3 : S 3 = {two, three, four'} := by
    rw [← Finset.insert_erase htwo3,
      ← Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm h24, hfour3⟩), hthree]
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h13 : one ≠ three := fun h => hone3 (h ▸ hthree3)
  refine ⟨two, three, four', h12', h13, h14, Ne.symm h32, h24, h34, ?_, ?_, ?_, ?_⟩
  · rw [← indicator_pair h12', ← hS0]
    exact funext (hS _)
  · rw [← indicator_singleton, ← h1]
    exact funext (hS _)
  · rw [← indicator_singleton, ← h2]
    exact funext (hS _)
  · rw [← indicator_triple (Ne.symm h32) h24 h34, ← hS3]
    exact funext (hS _)

end Dual

end Subfactor.HaagerupGram
