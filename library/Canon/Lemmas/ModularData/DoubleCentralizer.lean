import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The double centralizer theorem in numbers

The numerical core of Müger's double centralizer theorem (*On the structure of modular
categories*, Theorem 3.2) and of the generation step in his factorization theorem (Theorem 4.2).

On a finite label set `I` we are given a duality `dual : I → I`, a unit label `one : I`, a square
matrix `S` and a function `d : I → k`.  Subcategories are replaced by finite sets of labels.  A
pair of label sets `(K, K')` is thought of as a subcategory together with its centralizer; the
only thing used about such a pair is the conclusion of Müger's Lemma 2.13,

`∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0`,

which in a pre-modular category is a consequence of Lemma 8.20.3 of
Etingof–Gelaki–Nikshych–Ostrik applied to the simple objects of the subcategory.  Modularity
enters through the value of `S * S` (Proposition 8.14.2 of the same book).  No positivity and no
division by a dimension is used, so the results hold over any field; the equality
`d (dual x) = d x` is not assumed either, and comes out as a consequence
(`dim_dual_eq_of_mem`).
-/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

/-- The key identity behind the double centralizer theorem (Müger, equation (3.1), cleared of
denominators).  Let `(K, K')` and `(K', K'')` both satisfy the conclusion of Lemma 2.13, let `K`
be closed under `dual`, and let `S * S` be `D` times the permutation matrix of `dual`.  Then for
every label `x`, the product of `∑ u ∈ K, d u ^ 2` and `∑ z ∈ K', d z ^ 2`, multiplied by `d x`
if `x ∈ K''` and by `0` otherwise, equals `D` multiplied by `d (dual x)` if `x ∈ K` and by `0`
otherwise. -/
theorem sum_dim_sq_mul_sum_dim_sq_mul_ite {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (x : I) :
    ((∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z ^ 2) * (if x ∈ K'' then d x else 0) =
      D * (if x ∈ K then d (dual x) else 0) := by
  have hmem : dual x ∈ K ↔ x ∈ K :=
    ⟨fun h => by simpa [hdual x] using hKdual _ h, hKdual x⟩
  have h1 : ∑ z, S x z * ∑ u ∈ K, d u * S z u =
      (∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z * S x z := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ K')]
    have hzero : ∑ z ∈ univ.filter (fun z => ¬ z ∈ K'), S x z * ∑ u ∈ K, d u * S z u = 0 :=
      sum_eq_zero fun z hz => by
        rw [hK z, if_neg (mem_filter.mp hz).2, mul_zero]
    rw [hzero, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun z hz => ?_
    rw [hK z, if_pos hz]
    ring
  have h2 : ∑ z, S x z * ∑ u ∈ K, d u * S z u = if x ∈ K then d (dual x) * D else 0 := by
    calc ∑ z, S x z * ∑ u ∈ K, d u * S z u
        = ∑ z, ∑ u ∈ K, S x z * (d u * S z u) :=
          sum_congr rfl fun z _ => mul_sum _ _ _
      _ = ∑ u ∈ K, ∑ z, S x z * (d u * S z u) := sum_comm
      _ = ∑ u ∈ K, d u * (S * S) x u := by
          refine sum_congr rfl fun u _ => ?_
          rw [Matrix.mul_apply, mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ = ∑ u ∈ K, if u = dual x then d (dual x) * D else 0 := by
          refine sum_congr rfl fun u _ => ?_
          rw [hSS]
          split_ifs with h
          · rw [h]
          · rw [mul_zero]
      _ = if x ∈ K then d (dual x) * D else 0 := by
          rw [sum_ite_eq' K (dual x) fun _ => d (dual x) * D]
          simp only [hmem]
  have h := h1.symm.trans h2
  rw [hK' x] at h
  split_ifs at h ⊢ with hx'' hx <;> linear_combination h

/-- **Double centralizer theorem, dimension part** (Müger, Theorem 3.2 (ii)), numerical form: in
the situation of `sum_dim_sq_mul_sum_dim_sq_mul_ite`, if `K` contains the unit label, the unit
label is its own dual, `d one ≠ 0` and `D ≠ 0`, then
`(∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z ^ 2 = D`. -/
theorem sum_dim_sq_mul_sum_dim_sq {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (hdone : dual one = one) (hd1 : d one ≠ 0) (hD : D ≠ 0) (hone : one ∈ K) :
    (∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z ^ 2 = D := by
  have h := sum_dim_sq_mul_sum_dim_sq_mul_ite hdual hSS hKdual hK hK' one
  rw [if_pos hone, hdone] at h
  split_ifs at h with h1
  · exact mul_right_cancel₀ hd1 h
  · rw [mul_zero] at h
    exact absurd h.symm (mul_ne_zero hD hd1)

/-- **Double centralizer theorem** (Müger, Theorem 3.2 (i)), numerical form: in the situation of
`sum_dim_sq_mul_sum_dim_sq_mul_ite`, if `K` contains the unit label, the unit label is its own
dual, no `d x` vanishes and `D ≠ 0`, then `K'' = K`. -/
theorem double_centralizer_eq {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hd : ∀ x, d x ≠ 0) (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (hdone : dual one = one) (hD : D ≠ 0) (hone : one ∈ K) :
    K'' = K := by
  have hprod := sum_dim_sq_mul_sum_dim_sq (one := one) hdual hSS hKdual hK hK' hdone (hd one)
    hD hone
  ext x
  have h := sum_dim_sq_mul_sum_dim_sq_mul_ite hdual hSS hKdual hK hK' x
  rw [hprod] at h
  have h' := mul_left_cancel₀ hD h
  have hx := hd x
  have hx' := hd (dual x)
  by_cases hxK : x ∈ K <;> by_cases hxK'' : x ∈ K'' <;> simp_all

/-- In the situation of `double_centralizer_eq`, the function `d` takes the same value on a
label of `K` and on its dual. -/
theorem dim_dual_eq_of_mem {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hd : ∀ x, d x ≠ 0) (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (hdone : dual one = one) (hD : D ≠ 0) (hone : one ∈ K) {x : I} (hx : x ∈ K) :
    d (dual x) = d x := by
  have hprod := sum_dim_sq_mul_sum_dim_sq (one := one) hdual hSS hKdual hK hK' hdone (hd one)
    hD hone
  have hx'' : x ∈ K'' := by
    rw [double_centralizer_eq (one := one) hdual hSS hd hKdual hK hK' hdone hD hone]
    exact hx
  have h := sum_dim_sq_mul_sum_dim_sq_mul_ite hdual hSS hKdual hK hK' x
  rw [hprod, if_pos hx'', if_pos hx] at h
  exact (mul_left_cancel₀ hD h).symm

/-- A set of labels with trivial centralizer is everything (the generation step in the proof of
Müger's Theorem 4.2, numerical form).  Let `M` be a set of labels closed under `dual` and
containing the unit label, and suppose that `∑ u ∈ M, d u * S x u` vanishes unless `x` is the unit
label, where it equals `∑ u ∈ M, d u ^ 2` (this is Lemma 2.13 for a subcategory that is
centralized by the unit object only).  If `S * S` is `D` times the permutation matrix of `dual`
with `D ≠ 0`, then `M` contains every label. -/
theorem eq_univ_of_sum_dim_mul_S {D : k} {M : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hd : ∀ x, d x ≠ 0) (hSone : ∀ x, S x one = d x) (hd1 : d one = 1)
    (hMdual : ∀ x ∈ M, dual x ∈ M)
    (hM : ∀ x, ∑ u ∈ M, d u * S x u = if x = one then ∑ u ∈ M, d u ^ 2 else 0)
    (hdone : dual one = one) (hD : D ≠ 0) (hone : one ∈ M) :
    M = univ := by
  refine (double_centralizer_eq (one := one) (K := M) (K' := {one}) (K'' := univ)
    hdual hSS hd hMdual (fun z => ?_) (fun x => ?_) hdone hD hone).symm
  · rw [hM z]
    by_cases hz : z = one
    · subst hz
      rw [if_pos rfl, if_pos (mem_singleton_self _), hd1, one_mul]
    · rw [if_neg hz, if_neg (by simpa using hz)]
  · rw [if_pos (mem_univ x), sum_singleton, sum_singleton, hd1, hSone]
    ring

/-- If `∑ u, d u * S x u` vanishes unless `x` is the unit label, where it equals `∑ u, d u ^ 2`,
and `S * S` is `D` times the permutation matrix of `dual` with `D ≠ 0`, then
`∑ u, d u ^ 2 = D`. -/
theorem sum_dim_sq_eq_of_sum_dim_mul_S {D : k}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hSone : ∀ x, S x one = d x) (hd1 : d one = 1)
    (hv : ∀ x, ∑ u, d u * S x u = if x = one then ∑ u, d u ^ 2 else 0)
    (hdone : dual one = one) (hD : D ≠ 0) :
    ∑ u, d u ^ 2 = D := by
  have hd1' : d one ≠ 0 := by rw [hd1]; exact one_ne_zero
  have h := sum_dim_sq_mul_sum_dim_sq (one := one) (d := d) (K := univ) (K' := {one})
    (K'' := univ) hdual hSS (fun x _ => mem_univ _) (fun z => ?_) (fun x => ?_) hdone hd1' hD
    (mem_univ _)
  · simpa [hd1] using h
  · rw [hv z]
    by_cases hz : z = one
    · subst hz
      rw [if_pos rfl, if_pos (mem_singleton_self _), hd1, one_mul]
    · rw [if_neg hz, if_neg (by simpa using hz)]
  · rw [if_pos (mem_univ x), sum_singleton, sum_singleton, hd1, hSone]
    ring

end ModularData
