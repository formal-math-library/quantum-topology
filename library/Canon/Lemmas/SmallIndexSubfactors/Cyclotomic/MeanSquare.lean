import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The mean square of a cyclotomic integer

For `f` in `ℤ[X]` and `N` the sum of `‖f z‖ ^ 2` over the primitive `N`th roots of unity `z` is
`φ N` times the mean square of the cyclotomic integer `f z`. It is at least `φ N` unless this
integer is zero, and it splits along a prime divisor of `N`: along a repeated one as a sum, along a
simple one as a sum of the mean squares of differences (Cassels).

## Main results

* `SmallIndexSubfactors.totient_le_sum_sq`: a nonzero cyclotomic integer has mean square at
  least one.
* `SmallIndexSubfactors.exists_split_sq`: the splitting along a repeated prime.
* `SmallIndexSubfactors.exists_split_simple`: the splitting along a simple prime.
-/

open Polynomial Finset

namespace SmallIndexSubfactors

variable {N : ℕ} {f : ℤ[X]}

/-- A polynomial that vanishes at one primitive root vanishes at all of them. -/
theorem aeval_eq_zero_of_isPrimitiveRoot {z w : ℂ} (hN : 0 < N) (hz : IsPrimitiveRoot z N)
    (hw : IsPrimitiveRoot w N) (h : aeval z f = 0) : aeval w f = 0 := by
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hN) h
  rw [hg, map_mul, ← cyclotomic_eq_minpoly hz hN, cyclotomic_eq_minpoly hw hN, minpoly.aeval,
    zero_mul]

/-- The product of the values at all primitive roots is an integer. -/
theorem exists_int_eq_prod_aeval (hN : 0 < N) (f : ℤ[X]) :
    ∃ m : ℤ, ∏ z ∈ primitiveRoots N ℂ, aeval z f = (m : ℂ) := by
  refine ⟨(cyclotomic N ℤ).resultant f (cyclotomic N ℤ).natDegree f.natDegree, ?_⟩
  have hz := Complex.isPrimitiveRoot_exp N hN.ne'
  have hsplit : (cyclotomic N ℂ).Splits := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz]
    exact Splits.prod fun z _ => Splits.X_sub_C z
  have h := resultant_eq_prod_eval (cyclotomic N ℂ) (f.map (Int.castRingHom ℂ)) f.natDegree
    natDegree_map_le hsplit
  rw [← map_cyclotomic_int, resultant_map_map, map_cyclotomic_int, natDegree_cyclotomic,
    (cyclotomic.monic N ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic_eq_prod_X_sub_primitiveRoots hz, roots_prod_X_sub_C] at h
  rw [natDegree_cyclotomic, show ((cyclotomic N ℤ).resultant f N.totient f.natDegree : ℂ) =
    Int.castRingHom ℂ ((cyclotomic N ℤ).resultant f N.totient f.natDegree) from rfl, h]
  simp only [aeval_def, algebraMap_int_eq, Finset.prod, eval_map]

/-- A nonzero cyclotomic integer has mean square at least one. -/
theorem totient_le_sum_sq {z : ℂ} (hN : 0 < N) (hz : IsPrimitiveRoot z N) (h : aeval z f ≠ 0) :
    (N.totient : ℝ) ≤ ∑ w ∈ primitiveRoots N ℂ, ‖aeval w f‖ ^ 2 := by
  obtain ⟨m, hm⟩ := exists_int_eq_prod_aeval hN f
  have hne : ∀ w ∈ primitiveRoots N ℂ, aeval w f ≠ 0 := fun w hw h0 =>
    h (aeval_eq_zero_of_isPrimitiveRoot hN ((mem_primitiveRoots hN).1 hw) hz h0)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, Finset.prod_eq_zero_iff] at hm
    obtain ⟨w, hw, h0⟩ := hm
    exact hne w hw h0
  have hpos : ∀ w ∈ primitiveRoots N ℂ, 0 < ‖aeval w f‖ ^ 2 := fun w hw =>
    pow_pos (norm_pos_iff.2 (hne w hw)) 2
  have h1 : (1 : ℝ) ≤ ∏ w ∈ primitiveRoots N ℂ, ‖aeval w f‖ ^ 2 := by
    rw [Finset.prod_pow, ← norm_prod, hm, Complex.norm_intCast]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hm0)
  have h2 : 0 ≤ ∑ w ∈ primitiveRoots N ℂ, (‖aeval w f‖ ^ 2 - 1) :=
    (Real.log_nonneg h1).trans <| by
      rw [Real.log_prod fun w hw => (hpos w hw).ne']
      exact Finset.sum_le_sum fun w hw => Real.log_le_sub_one_of_pos (hpos w hw)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Complex.card_primitiveRoots, nsmul_eq_mul,
    mul_one] at h2
  linarith

/-- Reindexing the double sum of the splitting. -/
theorem sum_range_sum_sq {p : ℕ} (a : Fin p → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∑ j : Fin p, ‖∑ i : Fin p, ω ^ ((i : ℕ) * j) * a i‖ ^ 2 = p * ∑ i : Fin p, ‖a i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hnorm : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * (starRingEnd ℂ) x := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : ∀ k : ℕ, (starRingEnd ℂ) (ω ^ k) = (ω ^ k)⁻¹ := fun k => by
    rw [Complex.inv_eq_conj]
    rw [norm_pow, hω.norm'_eq_one hp.ne', one_pow]
  have horth : ∀ i k : Fin p, ∑ j : Fin p, ω ^ ((i : ℕ) * j) * (ω ^ ((k : ℕ) * j))⁻¹ =
      if i = k then (p : ℂ) else 0 := by
    intro i k
    have hω0 : ω ≠ 0 := hω.ne_zero hp.ne'
    split_ifs with h
    · subst h
      rw [Finset.sum_congr rfl fun j _ => mul_inv_cancel₀ (pow_ne_zero _ hω0)]
      simp
    · have hne : ω ^ (i : ℕ) * (ω ^ (k : ℕ))⁻¹ ≠ 1 := fun h1 =>
        h (Fin.ext (hω.pow_inj i.2 k.2 ((mul_inv_eq_one₀ (pow_ne_zero _ hω0)).1 h1)))
      rw [Finset.sum_congr rfl fun (j : Fin p) _ => show ω ^ ((i : ℕ) * j) * (ω ^ ((k : ℕ) * j))⁻¹ =
        (ω ^ (i : ℕ) * (ω ^ (k : ℕ))⁻¹) ^ (j : ℕ) by rw [pow_mul, pow_mul, mul_pow, inv_pow],
        Fin.sum_univ_eq_sum_range fun j => (ω ^ (i : ℕ) * (ω ^ (k : ℕ))⁻¹) ^ j, geom_sum_eq hne,
        mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (k : ℕ), pow_mul,
        pow_mul, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one, sub_self, zero_div]
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, hnorm, map_sum, map_mul, hconj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · calc ∑ j : Fin p, ω ^ ((i : ℕ) * j) * a i * ((ω ^ ((i : ℕ) * j))⁻¹ * (starRingEnd ℂ) (a i))
        = (∑ j : Fin p, ω ^ ((i : ℕ) * j) * (ω ^ ((i : ℕ) * j))⁻¹) *
            (a i * (starRingEnd ℂ) (a i)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [horth, if_pos rfl]
  · intro k _ hk
    calc ∑ j : Fin p, ω ^ ((k : ℕ) * j) * a k * ((ω ^ ((i : ℕ) * j))⁻¹ * (starRingEnd ℂ) (a i))
        = (∑ j : Fin p, ω ^ ((k : ℕ) * j) * (ω ^ ((i : ℕ) * j))⁻¹) *
            (a k * (starRingEnd ℂ) (a i)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [horth, if_neg hk, zero_mul]
  · simp

/-- Splitting a polynomial by the residues of the exponents modulo `p`. -/
theorem exists_aeval_split {p : ℕ} (hp : 0 < p) (f : ℤ[X]) : ∃ g : Fin p → ℤ[X],
    (∀ z : ℂ, aeval z f = ∑ i : Fin p, z ^ (i : ℕ) * aeval (z ^ p) (g i)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨g₁, h₁⟩ := h₁
    obtain ⟨g₂, h₂⟩ := h₂
    exact ⟨fun i => g₁ i + g₂ i, fun z => by
      simp [h₁, h₂, mul_add, Finset.sum_add_distrib]⟩
  | monomial e c =>
    refine ⟨fun i => if i = ⟨e % p, Nat.mod_lt e hp⟩ then monomial (e / p) c else 0, fun z => ?_⟩
    rw [Finset.sum_eq_single ⟨e % p, Nat.mod_lt e hp⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp only [aeval_monomial, if_pos]
    rw [mul_left_comm, ← pow_mul, ← pow_add, Nat.mod_add_div]

/-- The primitive roots of order `p * L` for `p` dividing `L` lie in `p` above each of order `L`. -/
theorem sum_primitiveRoots_sq {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (hpL : p ∣ L) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (F : ℂ → ℝ) :
    ∑ z ∈ primitiveRoots (p * L) ℂ, F z =
      ∑ y ∈ primitiveRoots L ℂ, ∑ j : Fin p, F (ω ^ (j : ℕ) * y ^ ((1 : ℂ) / p)) := by
  have hpL0 : 0 < p * L := Nat.mul_pos hp.pos hL
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z => z ^ p) (t := primitiveRoots L ℂ)
    fun z hz => (mem_primitiveRoots hL).2 (((mem_primitiveRoots hpL0).1 hz).pow hpL0 rfl)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := (mem_primitiveRoots hL).1 hy
  have hr : (y ^ ((1 : ℂ) / p)) ^ p = y := by
    rw [one_div]
    exact Complex.cpow_nat_inv_pow y hp.ne_zero
  have hω1 : ∀ j : ℕ, (ω ^ j * y ^ ((1 : ℂ) / p)) ^ p = y := fun j => by
    rw [mul_pow, hr, ← pow_mul, mul_comm j, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hfib : ∀ z : ℂ, z ^ p = y → IsPrimitiveRoot z (p * L) := fun z hz => by
    refine ⟨by rw [pow_mul, hz, hy'.pow_eq_one], fun l hl => ?_⟩
    have h1 : L ∣ l := hy'.dvd_of_pow_eq_one l (by rw [← hz, ← pow_mul, mul_comm, pow_mul, hl,
      one_pow])
    obtain ⟨t, rfl⟩ := hpL.trans h1
    have h2 : L ∣ t := hy'.dvd_of_pow_eq_one t (by rw [← hz, ← pow_mul, hl])
    exact mul_dvd_mul_left p h2
  symm
  refine Finset.sum_bij (fun j _ => ω ^ (j : ℕ) * y ^ ((1 : ℂ) / p)) (fun j _ => ?_)
    (fun j _ k _ h => ?_) (fun z hz => ?_) (fun _ _ => rfl)
  · exact Finset.mem_filter.2 ⟨(mem_primitiveRoots hpL0).2 (hfib _ (hω1 j)), hω1 j⟩
  · refine Fin.ext (hω.pow_inj j.2 k.2 (mul_right_cancel₀ (fun h0 => ?_) h))
    exact hy'.ne_zero hL.ne' (by rw [← hr, h0, zero_pow hp.ne_zero])
  · obtain ⟨-, hz⟩ := Finset.mem_filter.1 hz
    have hy0 : y ^ ((1 : ℂ) / p) ≠ 0 := fun h0 =>
      hy'.ne_zero hL.ne' (by rw [← hr, h0, zero_pow hp.ne_zero])
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨j, hj, hje⟩ := hω.eq_pow_of_pow_eq_one (ξ := z / y ^ ((1 : ℂ) / p))
      (by rw [div_pow, hz, hr, div_self (hy'.ne_zero hL.ne')])
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, by simp only [hje, div_mul_cancel₀ _ hy0]⟩

/-- **The splitting along a repeated prime**: the mean square is the sum of those of the
parts. -/
theorem exists_split_sq {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (hpL : p ∣ L) (f : ℤ[X]) :
    ∃ g : Fin p → ℤ[X], (∀ z : ℂ, aeval z f = ∑ i : Fin p, z ^ (i : ℕ) * aeval (z ^ p) (g i)) ∧
      ∑ z ∈ primitiveRoots (p * L) ℂ, ‖aeval z f‖ ^ 2 =
        p * ∑ i : Fin p, ∑ y ∈ primitiveRoots L ℂ, ‖aeval y (g i)‖ ^ 2 := by
  obtain ⟨g, hg⟩ := exists_aeval_split hp.pos f
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω p := ⟨_, Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
  refine ⟨g, hg, ?_⟩
  rw [sum_primitiveRoots_sq hp hL hpL hω, Finset.sum_comm (f := fun i y => ‖aeval y (g i)‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := (mem_primitiveRoots hL).1 hy
  set r := y ^ ((1 : ℂ) / p)
  have hr : r ^ p = y := by
    simp only [r, one_div]
    exact Complex.cpow_nat_inv_pow y hp.ne_zero
  have hr1 : ‖r‖ = 1 := by
    have h1 : ‖r‖ ^ p = 1 := by rw [← norm_pow, hr, hy'.norm'_eq_one hL.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) hp.ne_zero).1 h1
  have key := sum_range_sum_sq (fun i : Fin p => r ^ (i : ℕ) * aeval y (g i)) hω
  simp only [norm_mul, norm_pow, hr1, one_pow, one_mul] at key
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (ω ^ (j : ℕ)) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  rw [mul_pow, mul_pow, hr, h1, one_mul, ← pow_mul, mul_comm (j : ℕ)]
  ring

/-- Splitting a polynomial at the product of two roots of unity, the first of order `p`. -/
theorem exists_aeval_mul_split {p : ℕ} (hp : 0 < p) (f : ℤ[X]) : ∃ g : Fin p → ℤ[X],
    ∀ x y : ℂ, x ^ p = 1 → aeval (x * y) f = ∑ i : Fin p, x ^ (i : ℕ) * aeval y (g i) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨g₁, h₁⟩ := h₁
    obtain ⟨g₂, h₂⟩ := h₂
    exact ⟨fun i => g₁ i + g₂ i, fun x y hx => by
      simp [h₁ x y hx, h₂ x y hx, mul_add, Finset.sum_add_distrib]⟩
  | monomial e c =>
    refine ⟨fun i => if i = ⟨e % p, Nat.mod_lt e hp⟩ then monomial e c else 0,
      fun x y hx => ?_⟩
    rw [Finset.sum_eq_single ⟨e % p, Nat.mod_lt e hp⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp only [aeval_monomial, if_pos]
    rw [mul_pow, mul_left_comm, ← pow_eq_pow_mod e hx]

/-- Products of roots of unity of coprime orders. -/
theorem isPrimitiveRoot_mul {a b : ℕ} (hab : a.Coprime b) {x y : ℂ} (hx : IsPrimitiveRoot x a)
    (hy : IsPrimitiveRoot y b) : IsPrimitiveRoot (x * y) (a * b) := by
  rw [hx.eq_orderOf, hy.eq_orderOf] at hab ⊢
  rw [← (Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hab]
  exact IsPrimitiveRoot.orderOf _

/-- **The splitting along a simple prime**: the mean square is that of the differences of the
parts. -/
theorem exists_split_simple {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L) (f : ℤ[X]) :
    ∃ g : Fin p → ℤ[X],
      (∀ x y : ℂ, x ^ p = 1 → aeval (x * y) f = ∑ i : Fin p, x ^ (i : ℕ) * aeval y (g i)) ∧
      2 * ∑ z ∈ primitiveRoots (p * L) ℂ, ‖aeval z f‖ ^ 2 =
        ∑ i : Fin p, ∑ k : Fin p, ∑ y ∈ primitiveRoots L ℂ, ‖aeval y (g i - g k)‖ ^ 2 := by
  obtain ⟨g, hg⟩ := exists_aeval_mul_split hp.pos f
  refine ⟨g, hg, ?_⟩
  have hpL0 : 0 < p * L := Nat.mul_pos hp.pos hL
  have hcop : p.Coprime L := hp.coprime_iff_not_dvd.2 hpL
  have hinj : Set.InjOn (fun xy : ℂ × ℂ => xy.1 * xy.2)
      ↑(primitiveRoots p ℂ ×ˢ primitiveRoots L ℂ) := by
    intro a ha b hb h
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
      mem_primitiveRoots hp.pos, mem_primitiveRoots hL] at ha hb
    have h1 : a.1 ^ L = b.1 ^ L := by
      have h2 := congrArg (· ^ L) h
      simpa [mul_pow, ha.2.pow_eq_one, hb.2.pow_eq_one] using h2
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨i, hi, hib⟩ := ha.1.eq_pow_of_pow_eq_one hb.1.pow_eq_one
    have h3 : a.1 = b.1 := by
      rw [← hib, ← pow_mul] at h1
      have h4 : i = 1 := by
        have h5 := (IsOfFinOrder.pow_eq_pow_iff_modEq
          (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, ha.1.pow_eq_one⟩)).1 h1
        rw [← ha.1.eq_orderOf] at h5
        have h6 : L * 1 ≡ L * i [MOD p] := by rwa [mul_one, mul_comm L i]
        have h7 := Nat.ModEq.cancel_left_of_coprime hcop h6
        exact (Nat.ModEq.eq_of_lt_of_lt h7 hp.one_lt hi).symm
      rw [← hib, h4, pow_one]
    refine Prod.ext h3 ?_
    simp only [h3] at h
    exact mul_left_cancel₀ (hb.1.ne_zero hp.ne_zero) h
  have himage : (primitiveRoots p ℂ ×ˢ primitiveRoots L ℂ).image (fun xy => xy.1 * xy.2) =
      primitiveRoots (p * L) ℂ := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_product, mem_primitiveRoots hp.pos, mem_primitiveRoots hL] at hxy
      exact (mem_primitiveRoots hpL0).2 (isPrimitiveRoot_mul hcop hxy.1 hxy.2)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Complex.card_primitiveRoots,
        Complex.card_primitiveRoots, Complex.card_primitiveRoots, Nat.totient_mul hcop]
  rw [← himage, Finset.sum_image hinj, Finset.sum_product_right, Finset.mul_sum,
    Finset.sum_congr rfl fun (i : Fin p) _ => Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := primitiveRoots L ℂ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω p := ⟨_, Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- the primitive roots are the nontrivial powers of one of them
  have hroots : primitiveRoots p ℂ =
      (Finset.univ.erase (0 : Fin p)).image fun (j : Fin p) => ω ^ (j : ℕ) :=
    (Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      have hj0 : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      exact (mem_primitiveRoots hp.pos).2 (hω.pow_of_coprime j
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2
          fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd) (not_le.2 j.2))))) (by
      rw [Finset.card_image_of_injective _ fun a b h => Fin.ext (hω.pow_inj a.2 b.2 h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Complex.card_primitiveRoots, Nat.totient_prime hp])).symm
  set a : Fin p → ℂ := fun i => aeval y (g i)
  have hall : ∑ x ∈ primitiveRoots p ℂ, ‖aeval (x * y) f‖ ^ 2 =
      p * ∑ i : Fin p, ‖a i‖ ^ 2 - ‖∑ i : Fin p, a i‖ ^ 2 := by
    rw [hroots, Finset.sum_image fun u _ v _ h => Fin.ext (hω.pow_inj u.2 v.2 h),
      ← sum_range_sum_sq a hω, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p))]
    rw [show ∑ i : Fin p, ω ^ ((i : ℕ) * ((0 : Fin p) : ℕ)) * a i = ∑ i : Fin p, a i by simp,
      add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg _ _ (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm (j : ℕ)]
  rw [hall]
  simp only [map_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.re_sum, Complex.im_sum, a]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end SmallIndexSubfactors
