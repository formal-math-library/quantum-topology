import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Perm.Fin

/-!
# Ordered products and quantum exterior relations

Combinatorial lemmas over Mathlib alone, used for the quantum determinant:

* sorting a product of `q`-anticommuting elements (`QuantumGroup.prod_ofFn_comp`);
* expanding ordered products of sums and of pure tensors (`QuantumGroup.prod_ofFn_sum`,
  `QuantumGroup.prod_ofFn_tmul`);
* a model of the quantum exterior algebra in which the top product is not zero
  (`QuantumGroup.wedge`, `QuantumGroup.wedgeTop`);
* the sign of a permutation of `Fin n` as `-1` to the number of its inversions
  (`QuantumGroup.sign_eq_neg_one_pow_card`).
-/

section Sorting

/-!
## Sorting a product of `q`-anticommuting elements

Let `y` be a family of elements of an algebra, indexed by a linear order, with `y c * y c = 0` and
`y l * y k = κ • (y k * y l)` for `k < l` (the relations of a quantum exterior algebra). A product
`y c₁ * ⋯ * y cₘ` is then `0` if two of the indices agree, and otherwise `κ ^ N` times the product
of the same factors in increasing order, `N` the number of inversions of the sequence.

### Main results

* `QuantumGroup.listInversions`: the number of inversions of a list.
* `QuantumGroup.prod_map_eq_sorted`: the statement above for lists.
* `QuantumGroup.prod_ofFn_comp`: the statement for a sequence `C : Fin n → Fin n`: the product is
  `κ ^ listInversions (List.ofFn C)` times `y 0 * ⋯ * y (n - 1)` if `C` is injective, else `0`.
-/

namespace QuantumGroup

variable {α : Type*} [LinearOrder α]

/-- The number of inversions of a list: the pairs of positions whose entries are in strictly
decreasing order. -/
def listInversions : List α → ℕ
  | [] => 0
  | c :: L => L.countP (· < c) + listInversions L

@[simp] theorem listInversions_nil : listInversions ([] : List α) = 0 := rfl

@[simp] theorem listInversions_cons (c : α) (L : List α) :
    listInversions (c :: L) = L.countP (· < c) + listInversions L := rfl

variable {R : Type*} [CommSemiring R] {E : Type*} [Semiring E] [Algebra R E]

/-- Moving a factor `y c` to its place in a sorted product. -/
theorem mul_prod_map_of_pairwise {κ : R} {y : α → E} (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = κ • (y k * y l)) (c : α) :
    ∀ S : List α, S.Pairwise (· ≤ ·) →
      y c * (S.map y).prod =
        if c ∈ S then 0 else κ ^ S.countP (· < c) • ((S.orderedInsert (· ≤ ·) c).map y).prod
  | [], _ => by simp
  | s :: S, hS => by
    have hS' := List.pairwise_cons.1 hS
    rcases lt_trichotomy c s with h | h | h
    · have hc : c ∉ s :: S := by
        intro hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact lt_irrefl _ h
        · exact absurd (hS'.1 c hmem) (not_le.2 h)
      have hcount : (s :: S).countP (· < c) = 0 := by
        rw [List.countP_eq_zero]
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · simpa using h.le
        · simpa using h.le.trans (hS'.1 t ht)
      rw [if_neg hc, hcount, List.orderedInsert_cons, if_pos h.le]
      simp
    · subst h
      rw [if_pos List.mem_cons_self, List.map_cons, List.prod_cons, ← mul_assoc, hy1, zero_mul]
    · have ih := mul_prod_map_of_pairwise hy1 hy2 c S hS'.2
      have hmem : c ∈ s :: S ↔ c ∈ S := by
        rw [List.mem_cons]
        exact or_iff_right (ne_of_gt h)
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hy2 s c h, smul_mul_assoc, mul_assoc, ih]
      by_cases hc : c ∈ S
      · rw [if_pos hc, if_pos (hmem.2 hc), mul_zero, smul_zero]
      · rw [if_neg hc, if_neg (mt hmem.1 hc), List.orderedInsert_cons, if_neg (not_le.2 h),
          List.countP_cons_of_pos (by simpa using h), pow_succ, mul_smul_comm, smul_smul,
          List.map_cons, List.prod_cons]
        rw [mul_comm]

/-- A product of `q`-anticommuting elements is `0` if an index repeats, and otherwise a power of
`κ`, counted by the inversions, times the product in increasing order. -/
theorem prod_map_eq_sorted {κ : R} {y : α → E} (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = κ • (y k * y l)) :
    ∀ L : List α, (L.map y).prod =
      if L.Nodup then κ ^ listInversions L • ((L.insertionSort (· ≤ ·)).map y).prod else 0
  | [] => by simp
  | c :: L => by
    rw [List.map_cons, List.prod_cons, prod_map_eq_sorted hy1 hy2 L]
    by_cases hL : L.Nodup
    · rw [if_pos hL, mul_smul_comm,
        mul_prod_map_of_pairwise hy1 hy2 c _ (List.pairwise_insertionSort _ L)]
      by_cases hc : c ∈ L
      · rw [if_pos ((List.mem_insertionSort _).2 hc), smul_zero, if_neg]
        exact fun h => (List.nodup_cons.1 h).1 hc
      · rw [if_neg (mt (List.mem_insertionSort _).1 hc), if_pos (List.nodup_cons.2 ⟨hc, hL⟩),
          (List.perm_insertionSort _ L).countP_eq, smul_smul, listInversions_cons,
          List.insertionSort_cons, pow_add]
        rw [mul_comm]
    · rw [if_neg hL, mul_zero, if_neg]
      exact fun h => hL (List.nodup_cons.1 h).2

/-- The sorted list of the values of an injective sequence `Fin n → Fin n` is `0, …, n - 1`. -/
theorem insertionSort_ofFn_of_injective {n : ℕ} {C : Fin n → Fin n} (hC : Function.Injective C) :
    (List.ofFn C).insertionSort (· ≤ ·) = List.finRange n := by
  have hperm : (List.ofFn C).Perm (List.finRange n) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_ofFn.2 hC) (List.nodup_finRange n)
    ext c
    have hsurj := Finite.surjective_of_injective hC
    simp [List.mem_ofFn', hsurj.range_eq]
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort _ _)
    ((List.pairwise_lt_finRange n).imp le_of_lt) ((List.perm_insertionSort _ _).trans hperm)

/-- A product `y (C 0) * ⋯ * y (C (n - 1))` of `q`-anticommuting elements along a sequence `C` of
indices is `0` unless `C` is injective, and is then `κ` to the number of inversions of `C` times
`y 0 * ⋯ * y (n - 1)`. -/
theorem prod_ofFn_comp {n : ℕ} {κ : R} {y : Fin n → E} (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = κ • (y k * y l)) (C : Fin n → Fin n) :
    (List.ofFn fun a => y (C a)).prod =
      if Function.Injective C then κ ^ listInversions (List.ofFn C) • (List.ofFn y).prod else 0 := by
  have h := prod_map_eq_sorted hy1 hy2 (List.ofFn C)
  rw [List.map_ofFn] at h
  rw [show (fun a => y (C a)) = y ∘ C from rfl, h]
  by_cases hC : Function.Injective C
  · rw [if_pos (List.nodup_ofFn.2 hC), if_pos hC, insertionSort_ofFn_of_injective hC,
      ← List.ofFn_eq_map]
  · rw [if_neg (mt List.nodup_ofFn.1 hC), if_neg hC]

end QuantumGroup

end Sorting

section Expansion

/-!
## Expanding ordered products of sums

Elementary identities for ordered products `a 0 * a 1 * ⋯ * a (m - 1)`, written
`(List.ofFn a).prod`, in a ring that need not be commutative.

### Main results

* `QuantumGroup.prod_ofFn_sum`: a product of sums is the sum, over all choices of one index in
  each factor, of the products of the chosen terms.
* `QuantumGroup.prod_ofFn_tmul`: a product of pure tensors is the pure tensor of the products.
* `QuantumGroup.sum_sum_eq_diag_add_lt`: a double sum over a linear order splits into its diagonal
  and the sum over the pairs `r < s` of the two terms at `(r, s)` and `(s, r)`.
-/

open scoped TensorProduct

namespace QuantumGroup

section Sum

variable {S : Type*} [Semiring S] {ι : Type*} [Fintype ι]

/-- An ordered product of sums, expanded: `∏ₐ ∑ᵢ f a i = ∑ᵣ ∏ₐ f a (r a)`, the sum over all
sequences `r` of indices. -/
theorem prod_ofFn_sum : ∀ {m : ℕ} (f : Fin m → ι → S),
    (List.ofFn fun a => ∑ i, f a i).prod = ∑ r : Fin m → ι, (List.ofFn fun a => f a (r a)).prod
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum fun a => f a.succ, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => ι).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv]

end Sum

section Tensor

variable {R : Type*} [CommSemiring R] {A B : Type*} [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B]

/-- An ordered product of pure tensors is the pure tensor of the two ordered products. -/
theorem prod_ofFn_tmul : ∀ {m : ℕ} (u : Fin m → A) (v : Fin m → B),
    (List.ofFn fun a => u a ⊗ₜ[R] v a).prod = (List.ofFn u).prod ⊗ₜ[R] (List.ofFn v).prod
  | 0, u, v => by simp [Algebra.TensorProduct.one_def]
  | m + 1, u, v => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_tmul (fun a => u a.succ) fun a => v a.succ,
      Algebra.TensorProduct.tmul_mul_tmul, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
      List.prod_cons]

end Tensor

section Order

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Type*} [AddCommMonoid M]

/-- A double sum over a finite linear order: the diagonal terms, plus, for each pair `r < s`, the
terms at `(r, s)` and at `(s, r)`. -/
theorem sum_sum_eq_diag_add_lt (F : ι → ι → M) :
    ∑ r, ∑ s, F r s = ∑ r, F r r + ∑ r, ∑ s, if r < s then F r s + F s r else 0 := by
  have h1 : ∀ r s, F r s =
      (if r = s then F r s else 0) + ((if r < s then F r s else 0) + if s < r then F r s else 0) := by
    intro r s
    rcases lt_trichotomy r s with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : ∑ r, ∑ s, (if s < r then F r s else 0) = ∑ r, ∑ s, if r < s then F s r else 0 :=
    Finset.sum_comm
  calc ∑ r, ∑ s, F r s
      = ∑ r, ∑ s, ((if r = s then F r s else 0) +
          ((if r < s then F r s else 0) + if s < r then F r s else 0)) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h1 r s
    _ = ∑ r, F r r + (∑ r, ∑ s, (if r < s then F r s else 0) +
          ∑ r, ∑ s, if r < s then F s r else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, h2]
    _ = ∑ r, F r r + ∑ r, ∑ s, if r < s then F r s + F s r else 0 := by
        rw [← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp

end Order

end QuantumGroup

end Expansion

section Exterior

/-!
## A model of the quantum exterior algebra

For a scalar `κ` of a commutative ring `R`, the operators `QuantumGroup.wedge κ i` (`i : Fin n`)
on the functions `Finset (Fin n) → R` satisfy the relations of the quantum exterior algebra,
`wedge κ i * wedge κ i = 0` and `wedge κ l * wedge κ k = κ • (wedge κ k * wedge κ l)` for `k < l`,
and their ordered product over all of `Fin n` is not zero: the functional `QuantumGroup.wedgeTop`
takes the value `1` on it. On the basis of indicator functions `e S`, `wedge κ i` sends `e S` to
`κ ^ #{s ∈ S | s < i} • e (S ∪ {i})` if `i ∉ S` and to `0` otherwise.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The operator `e S ↦ κ ^ #{s ∈ S | s < i} • e (S ∪ {i})` (`0` if `i ∈ S`) on functions of finite
subsets of `Fin n`, written on coefficients. -/
def wedge (κ : R) (i : Fin n) : Module.End R (Finset (Fin n) → R) where
  toFun f S := if i ∈ S then κ ^ (S.filter (· < i)).card * f (S.erase i) else 0
  map_add' f g := by
    funext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' c f := by
    funext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

theorem wedge_apply (κ : R) (i : Fin n) (f : Finset (Fin n) → R) (S : Finset (Fin n)) :
    wedge κ i f S = if i ∈ S then κ ^ (S.filter (· < i)).card * f (S.erase i) else 0 :=
  rfl

theorem wedge_mul_self (κ : R) (i : Fin n) : wedge κ i * wedge κ i = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp [Module.End.mul_apply, wedge_apply]

theorem wedge_mul_wedge (κ : R) {k l : Fin n} (h : k < l) :
    wedge κ l * wedge κ k = κ • (wedge κ k * wedge κ l) := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [Module.End.mul_apply, wedge_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mem_erase, ne_eq]
  by_cases hl : l ∈ S
  · by_cases hk : k ∈ S
    · have h1 : ((S.erase l).filter (· < k)).card = (S.filter (· < k)).card := by
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, and_congr_left_iff,
          and_iff_right_iff_imp]
        intro hs _ hsl
        exact absurd (hsl ▸ hs) (not_lt.2 h.le)
      have h2 : ((S.erase k).filter (· < l)).card + 1 = (S.filter (· < l)).card := by
        rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hk, h])]
        have : 0 < (S.filter (· < l)).card := Finset.card_pos.2 ⟨k, by simp [hk, h]⟩
        omega
      rw [if_pos hl, if_pos ⟨h.ne, hk⟩, if_pos hk, if_pos ⟨h.ne', hl⟩, h1, ← h2,
        Finset.erase_right_comm]
      ring
    · simp [hl, hk]
  · simp [hl]

/-- The coefficient of `e univ` in the image of `e ∅`, as a linear functional on operators. -/
def wedgeTop : Module.End R (Finset (Fin n) → R) →ₗ[R] R :=
  LinearMap.proj (Finset.univ : Finset (Fin n)) ∘ₗ
    LinearMap.applyₗ (fun S : Finset (Fin n) => if S = ∅ then (1 : R) else 0)

theorem wedgeTop_apply (T : Module.End R (Finset (Fin n) → R)) :
    wedgeTop T = T (fun S : Finset (Fin n) => if S = ∅ then (1 : R) else 0) Finset.univ :=
  rfl

/-- The ordered product of the `wedge κ i` over a strictly increasing list sends `e ∅` to the
indicator of the set of its entries. -/
theorem prod_map_wedge_apply (κ : R) : ∀ L : List (Fin n), L.Pairwise (· < ·) →
    (L.map (wedge κ)).prod (fun S : Finset (Fin n) => if S = ∅ then (1 : R) else 0) L.toFinset = 1
  | [], _ => by simp
  | i :: L, hL => by
    have hL' := List.pairwise_cons.1 hL
    have hi : i ∉ L.toFinset := fun h => lt_irrefl i (hL'.1 i (List.mem_toFinset.1 h))
    have hfilter : (insert i L.toFinset).filter (· < i) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      rintro (rfl | hs)
      · exact le_rfl
      · exact (hL'.1 s hs).le
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, wedge_apply, List.toFinset_cons,
      if_pos (Finset.mem_insert_self _ _), hfilter, Finset.erase_insert hi,
      prod_map_wedge_apply κ L hL'.2]
    simp

/-- The ordered product of all the `wedge κ i` is not zero: `wedgeTop` is `1` on it. -/
theorem wedgeTop_prod (κ : R) : wedgeTop (List.ofFn (wedge (n := n) κ)).prod = 1 := by
  rw [wedgeTop_apply, List.ofFn_eq_map]
  have h := prod_map_wedge_apply κ (List.finRange n) (List.pairwise_lt_finRange n)
  rwa [List.toFinset_finRange] at h

end QuantumGroup

end Exterior

section Sign

/-!
## The sign of a permutation of `Fin n` by its inversions

The sign of a permutation `σ` of `Fin n` is `(-1)` to the number of its inversions, the pairs
`i < j` with `σ j < σ i`.
-/

namespace QuantumGroup

/-- The sign of a permutation of `Fin n` is `-1` to the number of pairs `i < j` with
`σ j < σ i`. -/
theorem sign_eq_neg_one_pow_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ =
      (-1) ^ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, ← Finset.prod_const, Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : Finset.Ioi i = Finset.univ.filter fun j => i < j := by
    ext j
    simp
  rw [h, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    by_cases hσ : σ i < σ j
    · simp [hij, hσ, hσ.not_gt]
    · simp [hij, hσ, lt_of_le_of_ne (not_lt.1 hσ) (Ne.symm hne)]
  · simp [hij]

end QuantumGroup

end Sign
