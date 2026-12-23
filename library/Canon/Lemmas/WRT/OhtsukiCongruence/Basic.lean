/-
Congruences between numbers and rational power series at a root of unity of prime order.
-/
import Canon.Lemmas.WRT.RationalOhtsukiCongruence
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The calculus of congruences behind the Ohtsuki series

For a root of unity `ζ` of prime order `p` the ring `ℤ_(p)[ζ]` is `CyclotomicAdic.localAdjoin`. A
number `x` is congruent to a rational power series `F` to the order `N` when the coefficients of
`F` below `N` are `p`-integral and `x` differs from `∑_{k < N} F_k (ζ - 1)^k` by a multiple of
`(ζ - 1)^N` in that ring (`CyclotomicAdic.IsCongr`). These congruences add and multiply, can be
inverted and divided by powers of the variable, and relate `ζ ^ a` to the binomial series of any
rational `r ≡ a mod p`, up to the order `p - 1`.
-/

noncomputable section

open Finset

namespace CyclotomicAdic

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- A rational number is `p`-integral when `p` does not divide its denominator. -/
abbrev IsPIntegral (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

omit hp in
/-- The negative of a `p`-integral number is `p`-integral. -/
theorem IsPIntegral.neg {q : ℚ} (h : IsPIntegral p q) : IsPIntegral p (-q) := by
  simpa [IsPIntegral] using h

/-- Sums of `p`-integral numbers are `p`-integral. -/
theorem IsPIntegral.add {q q' : ℚ} (h : IsPIntegral p q) (h' : IsPIntegral p q') :
    IsPIntegral p (q + q') := fun hd =>
  hp.out.not_dvd_mul h h' (hd.trans (Rat.add_den_dvd q q'))

/-- Products of `p`-integral numbers are `p`-integral. -/
theorem IsPIntegral.mul {q q' : ℚ} (h : IsPIntegral p q) (h' : IsPIntegral p q') :
    IsPIntegral p (q * q') := fun hd =>
  hp.out.not_dvd_mul h h' (hd.trans (Rat.mul_den_dvd q q'))

/-- Differences of `p`-integral numbers are `p`-integral. -/
theorem IsPIntegral.sub {q q' : ℚ} (h : IsPIntegral p q) (h' : IsPIntegral p q') :
    IsPIntegral p (q - q') := sub_eq_add_neg q q' ▸ h.add h'.neg

/-- Integers are `p`-integral. -/
theorem isPIntegral_intCast (n : ℤ) : IsPIntegral p (n : ℚ) := by
  simp [IsPIntegral, hp.out.ne_one]

/-- Zero is `p`-integral. -/
theorem isPIntegral_zero : IsPIntegral p (0 : ℚ) := by
  simpa using isPIntegral_intCast (p := p) 0

/-- Natural numbers are `p`-integral. -/
theorem isPIntegral_natCast (n : ℕ) : IsPIntegral p (n : ℚ) := by
  simpa using isPIntegral_intCast (p := p) (n : ℤ)

/-- Finite sums of `p`-integral numbers are `p`-integral. -/
theorem isPIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPIntegral_intCast (p := p) 0
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The ring `ℤ_(p)[ζ]`: the complex numbers that become elements of `ℤ[ζ]` after multiplication
by some integer prime to `p`. -/
def localAdjoin (p : ℕ) [Fact p.Prime] (ζ : ℂ) : Subring ℂ where
  carrier := {y | ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℂ) * y ∈ Algebra.adjoin ℤ {ζ}}
  one_mem' := ⟨1, fun h => (Fact.out : p.Prime).ne_one (Nat.dvd_one.1 (by exact_mod_cast h)),
    by simp⟩
  mul_mem' := by
    rintro a b ⟨d, hd, ha⟩ ⟨e, he, hb⟩
    refine ⟨d * e, (Nat.prime_iff_prime_int.1 Fact.out).not_dvd_mul hd he, ?_⟩
    rw [Int.cast_mul, show (d : ℂ) * e * (a * b) = d * a * (e * b) by ring]
    exact Subalgebra.mul_mem _ ha hb
  zero_mem' := ⟨1, fun h => (Fact.out : p.Prime).ne_one (Nat.dvd_one.1 (by exact_mod_cast h)),
    by simp⟩
  add_mem' := by
    rintro a b ⟨d, hd, ha⟩ ⟨e, he, hb⟩
    refine ⟨d * e, (Nat.prime_iff_prime_int.1 Fact.out).not_dvd_mul hd he, ?_⟩
    rw [Int.cast_mul, show (d : ℂ) * e * (a + b) = (e : ℂ) * (d * a) + (d : ℂ) * (e * b) by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ha)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hb)
  neg_mem' := by
    rintro a ⟨d, hd, ha⟩
    exact ⟨d, hd, by rw [mul_neg]; exact Subalgebra.neg_mem _ ha⟩

/-- A number is in the localised ring exactly when a multiple prime to `p` is integral in `ζ`. -/
theorem mem_localAdjoin {y : ℂ} : y ∈ localAdjoin p ζ ↔
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℂ) * y ∈ Algebra.adjoin ℤ {ζ} :=
  Iff.rfl

/-- The cyclotomic integers lie in the localised ring. -/
theorem adjoin_le_localAdjoin {y : ℂ} (hy : y ∈ Algebra.adjoin ℤ {ζ}) : y ∈ localAdjoin p ζ :=
  ⟨1, fun h => hp.out.ne_one (Nat.dvd_one.1 (by exact_mod_cast h)), by simpa using hy⟩

/-- `ζ - 1` lies in the localised ring. -/
theorem self_sub_one_mem : ζ - 1 ∈ localAdjoin p ζ :=
  sub_mem (adjoin_le_localAdjoin (Algebra.subset_adjoin (Set.mem_singleton ζ))) (one_mem _)

/-- A `p`-integral rational lies in the localised ring. -/
theorem ratCast_mem {q : ℚ} (hq : IsPIntegral p q) : (q : ℂ) ∈ localAdjoin p ζ := by
  refine ⟨(q.den : ℤ), by exact_mod_cast hq, ?_⟩
  have h : ((q.den : ℤ) : ℂ) * (q : ℂ) = (q.num : ℂ) := by
    rw [mul_comm]
    exact_mod_cast q.mul_den_eq_num
  rw [h]
  exact Subalgebra.intCast_mem _ _

/-- The partial sum `∑_{k < N} F_k (ζ - 1)^k`. -/
def partialSum (ζ : ℂ) (N : ℕ) (F : PowerSeries ℚ) : ℂ :=
  ∑ k ∈ range N, ((PowerSeries.coeff k F : ℚ) : ℂ) * (ζ - 1) ^ k

/-- The number `x` is congruent to the series `F` to the order `N` at `ζ` in `ℤ_(p)[ζ]`. -/
def IsCongr (p : ℕ) [Fact p.Prime] (ζ : ℂ) (N : ℕ) (F : PowerSeries ℚ) (x : ℂ) : Prop :=
  (∀ k < N, IsPIntegral p (PowerSeries.coeff k F)) ∧
    ∃ y ∈ localAdjoin p ζ, x - partialSum ζ N F = (ζ - 1) ^ N * y

variable {N M : ℕ} {F G : PowerSeries ℚ} {x y : ℂ}

/-- A congruence, written out with an integer prime to `p` and an element of `ℤ[ζ]`. -/
theorem IsCongr.exists_congruence (h : IsCongr p ζ N F x) :
    (∀ k < N, ¬ p ∣ (PowerSeries.coeff k F).den) ∧ ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧
      ∃ c ∈ Algebra.adjoin ℤ {ζ},
        (d : ℂ) * (x - ∑ k ∈ range N, ((PowerSeries.coeff k F : ℚ) : ℂ) * (ζ - 1) ^ k) =
          (ζ - 1) ^ N * c := by
  obtain ⟨hF, y, ⟨d, hd, hy⟩, he⟩ := h
  refine ⟨hF, d, hd, _, hy, ?_⟩
  rw [partialSum] at he
  rw [he]
  ring

/-- A partial sum with `p`-integral coefficients lies in the localised ring. -/
theorem partialSum_mem (hF : ∀ k < N, IsPIntegral p (PowerSeries.coeff k F)) :
    partialSum ζ N F ∈ localAdjoin p ζ :=
  sum_mem fun k hk => mul_mem (ratCast_mem (hF k (mem_range.1 hk))) (pow_mem self_sub_one_mem k)

/-- A congruent number lies in the localised ring. -/
theorem IsCongr.mem (h : IsCongr p ζ N F x) : x ∈ localAdjoin p ζ := by
  obtain ⟨hF, y, hy, he⟩ := h
  rw [sub_eq_iff_eq_add'.1 he]
  exact add_mem (partialSum_mem hF) (mul_mem (pow_mem self_sub_one_mem N) hy)

/-- The partial sum is congruent to its series. -/
theorem isCongr_partialSum (hF : ∀ k < N, IsPIntegral p (PowerSeries.coeff k F)) :
    IsCongr p ζ N F (partialSum ζ N F) :=
  ⟨hF, 0, zero_mem _, by simp⟩

/-- A number congruent to the zero series is a multiple of `(ζ - 1)^N`. -/
theorem isCongr_zero_iff : IsCongr p ζ N 0 x ↔ ∃ y ∈ localAdjoin p ζ, x = (ζ - 1) ^ N * y := by
  simpa [IsCongr, partialSum] using fun _ _ _ k _ => isPIntegral_zero (p := p)

/-- Congruences add. -/
theorem IsCongr.add (h : IsCongr p ζ N F x) (h' : IsCongr p ζ N G y) :
    IsCongr p ζ N (F + G) (x + y) := by
  obtain ⟨hF, a, ha, hx⟩ := h
  obtain ⟨hG, b, hb, hy⟩ := h'
  refine ⟨fun k hk => by rw [map_add]; exact (hF k hk).add (hG k hk), a + b, add_mem ha hb, ?_⟩
  simp only [partialSum, map_add, Rat.cast_add, add_mul, sum_add_distrib] at hx hy ⊢
  linear_combination hx + hy

/-- Congruences can be negated. -/
theorem IsCongr.neg (h : IsCongr p ζ N F x) : IsCongr p ζ N (-F) (-x) := by
  obtain ⟨hF, a, ha, hx⟩ := h
  refine ⟨fun k hk => by rw [map_neg]; exact (hF k hk).neg, -a, neg_mem ha, ?_⟩
  simp only [partialSum, map_neg, Rat.cast_neg, neg_mul, sum_neg_distrib] at hx ⊢
  linear_combination -hx

/-- Congruences subtract. -/
theorem IsCongr.sub (h : IsCongr p ζ N F x) (h' : IsCongr p ζ N G y) :
    IsCongr p ζ N (F - G) (x - y) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- Congruences sum over finite sets. -/
theorem isCongr_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (x : ι → ℂ)
    (h : ∀ i ∈ s, IsCongr p ζ N (F i) (x i)) :
    IsCongr p ζ N (∑ i ∈ s, F i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [isCongr_zero_iff] using ⟨(0 : ℂ), zero_mem _, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A congruence to a higher order gives one to a lower order. -/
theorem IsCongr.mono (h : IsCongr p ζ N F x) (hMN : M ≤ N) : IsCongr p ζ M F x := by
  obtain ⟨hF, a, ha, hx⟩ := h
  refine ⟨fun k hk => hF k (lt_of_lt_of_le hk hMN), (ζ - 1) ^ (N - M) * a +
    ∑ k ∈ Ico M N, ((PowerSeries.coeff k F : ℚ) : ℂ) * (ζ - 1) ^ (k - M), ?_, ?_⟩
  · exact add_mem (mul_mem (pow_mem self_sub_one_mem _) ha) (sum_mem fun k hk =>
      mul_mem (ratCast_mem (hF k (mem_Ico.1 hk).2)) (pow_mem self_sub_one_mem _))
  · have hs : ∑ k ∈ Ico M N, ((PowerSeries.coeff k F : ℚ) : ℂ) * (ζ - 1) ^ k =
        (ζ - 1) ^ M * ∑ k ∈ Ico M N, ((PowerSeries.coeff k F : ℚ) : ℂ) * (ζ - 1) ^ (k - M) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      conv_lhs => rw [← Nat.add_sub_cancel' (mem_Ico.1 hk).1, pow_add]
      rw [Nat.add_sub_cancel' (mem_Ico.1 hk).1]
      ring
    have hN : (ζ - 1) ^ N = (ζ - 1) ^ M * (ζ - 1) ^ (N - M) := by
      rw [← pow_add, Nat.add_sub_cancel' hMN]
    simp only [partialSum] at hx ⊢
    rw [← sum_range_add_sum_Ico _ hMN, hN, hs] at hx
    linear_combination hx

/-- A `p`-integral constant is congruent to its series. -/
theorem isCongr_C {q : ℚ} (hq : IsPIntegral p q) : IsCongr p ζ N (PowerSeries.C q) (q : ℂ) := by
  refine ⟨fun k _ => by
    rw [PowerSeries.coeff_C]; split_ifs
    · exact hq
    · exact isPIntegral_zero, if N = 0 then (q : ℂ) else 0, ?_, ?_⟩
  · split_ifs
    · exact ratCast_mem hq
    · exact zero_mem _
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [partialSum]
    · rw [if_neg hN.ne', partialSum, sum_eq_single 0]
      · simp
      · intro b _ hb; simp [PowerSeries.coeff_C, hb]
      · exact fun h => absurd (mem_range.2 hN) h

/-- One is congruent to the series one. -/
theorem isCongr_one : IsCongr p ζ N 1 1 := by
  simpa using isCongr_C (p := p) (ζ := ζ) (N := N) (q := 1) (by simpa using isPIntegral_intCast 1)

/-- Congruences multiply. -/
theorem IsCongr.mul (h : IsCongr p ζ N F x) (h' : IsCongr p ζ N G y) :
    IsCongr p ζ N (F * G) (x * y) := by
  have hy' := h'.mem
  obtain ⟨hF, a, ha, hx⟩ := h
  obtain ⟨hG, b, hb, hy⟩ := h'
  have hFG : ∀ k < N, IsPIntegral p (PowerSeries.coeff k (F * G)) := fun k hk => by
    rw [PowerSeries.coeff_mul]
    refine isPIntegral_sum _ _ fun ij hij => ?_
    have := mem_antidiagonal.1 hij
    exact (hF _ (by omega)).mul (hG _ (by omega))
  set P := (range N ×ˢ range N).filter fun ij : ℕ × ℕ => N ≤ ij.1 + ij.2 with hP
  set t : ℕ × ℕ → ℂ := fun ij =>
    ((PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G : ℚ) : ℂ) with ht
  refine ⟨hFG, a * y + partialSum ζ N F * b + ∑ ij ∈ P, t ij * (ζ - 1) ^ (ij.1 + ij.2 - N),
    ?_, ?_⟩
  · refine add_mem (add_mem (mul_mem ha hy') (mul_mem (partialSum_mem hF) hb))
      (sum_mem fun ij hij => ?_)
    obtain ⟨hij, -⟩ := mem_filter.1 hij
    obtain ⟨h1, h2⟩ := mem_product.1 hij
    exact mul_mem (ratCast_mem ((hF _ (mem_range.1 h1)).mul (hG _ (mem_range.1 h2))))
      (pow_mem self_sub_one_mem _)
  · have hlow : ∑ ij ∈ (range N ×ˢ range N).filter (fun ij : ℕ × ℕ => ¬ N ≤ ij.1 + ij.2),
        t ij * (ζ - 1) ^ (ij.1 + ij.2) = partialSum ζ N (F * G) := by
      rw [partialSum, ← sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ => ij.1 + ij.2)
        (t := range N) (fun ij hij => mem_range.2 (not_le.1 (mem_filter.1 hij).2))]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [PowerSeries.coeff_mul, Rat.cast_sum, sum_mul]
      refine sum_congr ?_ fun ij hij => by rw [mem_antidiagonal.1 hij]
      ext ⟨i, j⟩
      simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
      omega
    have hhigh : (ζ - 1) ^ N * ∑ ij ∈ P, t ij * (ζ - 1) ^ (ij.1 + ij.2 - N) =
        ∑ ij ∈ P, t ij * (ζ - 1) ^ (ij.1 + ij.2) := by
      rw [mul_sum]
      refine sum_congr rfl fun ij hij => ?_
      conv_rhs => rw [← Nat.add_sub_cancel' (mem_filter.1 hij).2, pow_add]
      ring
    have hprod : partialSum ζ N F * partialSum ζ N G =
        ∑ ij ∈ range N ×ˢ range N, t ij * (ζ - 1) ^ (ij.1 + ij.2) := by
      rw [partialSum, partialSum, sum_mul_sum, ← sum_product']
      refine sum_congr rfl fun ij _ => ?_
      simp only [ht, Rat.cast_mul, pow_add]
      ring
    rw [← sum_filter_add_sum_filter_not _ (fun ij : ℕ × ℕ => N ≤ ij.1 + ij.2), ← hP, hlow,
      ← hhigh] at hprod
    linear_combination y * hx + partialSum ζ N F * hy + hprod

/-- Congruences multiply over finite sets. -/
theorem isCongr_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (x : ι → ℂ)
    (h : ∀ i ∈ s, IsCongr p ζ N (F i) (x i)) :
    IsCongr p ζ N (∏ i ∈ s, F i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCongr_one
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Congruences pass to powers. -/
theorem IsCongr.pow (h : IsCongr p ζ N F x) (n : ℕ) : IsCongr p ζ N (F ^ n) (x ^ n) := by
  simpa using isCongr_prod (range n) (fun _ => F) (fun _ => x) fun _ _ => h

/-- Multiplying or dividing by a power of the variable shifts the order. -/
theorem isCongr_X_pow_mul_iff (hζ : ζ - 1 ≠ 0) {m : ℕ} :
    IsCongr p ζ (N + m) (PowerSeries.X ^ m * F) ((ζ - 1) ^ m * x) ↔ IsCongr p ζ N F x := by
  have hs : partialSum ζ (N + m) (PowerSeries.X ^ m * F) = (ζ - 1) ^ m * partialSum ζ N F := by
    rw [partialSum, partialSum, add_comm N m, sum_range_add, sum_eq_zero, zero_add, mul_sum]
    · refine sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_right m k), Nat.add_sub_cancel_left,
        pow_add]
      ring
    · intro k hk
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by simpa using mem_range.1 hk)]
      simp
  constructor
  · rintro ⟨hF, a, ha, he⟩
    refine ⟨fun k hk => ?_, a, ha, mul_left_cancel₀ (pow_ne_zero m hζ) ?_⟩
    · have := hF (k + m) (by omega)
      rwa [PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_left m k),
        Nat.add_sub_cancel_right] at this
    · rw [hs, pow_add] at he
      linear_combination he
  · rintro ⟨hF, a, ha, he⟩
    refine ⟨fun k hk => ?_, a, ha, ?_⟩
    · rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hm
      · exact hF _ (by omega)
      · simpa using isPIntegral_intCast (p := p) 0
    · rw [hs, pow_add]
      linear_combination (ζ - 1) ^ m * he

omit hp in
/-- The inverse is `p`-integral when `p` does not divide the numerator. -/
theorem isPIntegral_inv {q : ℚ} (hq : ¬ (p : ℤ) ∣ q.num) : IsPIntegral p q⁻¹ := by
  rw [IsPIntegral, Rat.den_inv]
  split_ifs with h
  · simp [h] at hq
  · exact fun hd => hq (Int.natCast_dvd.2 hd)

/-- A congruence can be inverted when the inverse number lies in `ℤ_(p)[ζ]` and the constant term
is a unit at `p`. -/
theorem IsCongr.inv (h : IsCongr p ζ N F x) (h0 : ¬ (p : ℤ) ∣ (PowerSeries.constantCoeff F).num)
    (hx0 : x ≠ 0) (hx : x⁻¹ ∈ localAdjoin p ζ) : IsCongr p ζ N F⁻¹ x⁻¹ := by
  have hc : PowerSeries.constantCoeff F ≠ 0 := fun h => h0 (by simp [h])
  have hint : ∀ k < N, IsPIntegral p (PowerSeries.coeff k F⁻¹) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [PowerSeries.coeff_inv]
      split_ifs with hk0
      · exact isPIntegral_inv h0
      · refine (isPIntegral_inv h0).neg.mul (isPIntegral_sum _ _ fun ij hij => ?_)
        have := mem_antidiagonal.1 hij
        split_ifs with hlt
        · exact (h.1 _ (by omega)).mul (ih _ hlt (by omega))
        · simpa using isPIntegral_intCast (p := p) 0
  obtain ⟨-, a, ha, he⟩ := (h.mul (isCongr_partialSum hint)).sub isCongr_one
  rw [PowerSeries.mul_inv_cancel F hc] at he
  simp only [partialSum, sub_self, map_zero, Rat.cast_zero, zero_mul, sum_const_zero,
    sub_zero] at he
  refine ⟨hint, -(x⁻¹ * a), neg_mem (mul_mem hx ha), ?_⟩
  rw [partialSum]
  field_simp
  linear_combination -he

/-- The prime `p` is a multiple of `(ζ - 1)^(p - 1)`. -/
theorem exists_natCast_eq_sub_one_pow_mul (hζ : IsPrimitiveRoot ζ p) :
    ∃ u ∈ Algebra.adjoin ℤ {ζ}, (p : ℂ) = (ζ - 1) ^ (p - 1) * u := by
  have h1 := hp.out.one_le
  have hζ' : IsPrimitiveRoot ζ (p - 1 + 1) := by rwa [Nat.sub_add_cancel h1]
  refine ⟨∏ k ∈ range (p - 1), -∑ i ∈ range (k + 1), ζ ^ i,
    Subalgebra.prod_mem _ fun k _ => Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) i), ?_⟩
  conv_rhs => arg 1; rw [← card_range (p - 1), ← prod_const]
  rw [← prod_mul_distrib,
    show (p : ℂ) = ((p - 1 : ℕ) : ℂ) + 1 by rw [← Nat.cast_add_one, Nat.sub_add_cancel h1],
    ← hζ'.prod_one_sub_pow_eq_order]
  refine prod_congr rfl fun k _ => ?_
  rw [mul_neg, mul_geom_sum]
  ring

/-- The binomial coefficients of rationals congruent modulo `p` are congruent, below `p`. -/
theorem exists_choose_sub_choose {r : ℚ} {a : ℕ} (hr : IsPIntegral p r) {e : ℚ}
    (he : IsPIntegral p e) (hra : r - a = p * e) :
    ∀ k < p, IsPIntegral p (Ring.choose r k) ∧
      ∃ e' : ℚ, IsPIntegral p e' ∧ Ring.choose r k - (a.choose k : ℚ) = p * e' := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨by simpa using isPIntegral_intCast (p := p) 1, 0,
      by simpa using isPIntegral_intCast (p := p) 0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨hint, e', he', hd⟩ := ih (by omega)
    have hk1 : IsPIntegral p ((k + 1 : ℕ) : ℚ)⁻¹ := isPIntegral_inv (by
      rw [Rat.num_natCast]
      exact_mod_cast Nat.not_dvd_of_pos_of_lt k.succ_pos hk)
    have hrec : ((k + 1 : ℕ) : ℚ) * Ring.choose r (k + 1) = Ring.choose r k * (r - k) := by
      have h := Ring.choose_smul_choose r (Nat.le_succ k)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, show k + 1 - k = 1 by omega,
        Ring.choose_one_right] at h
      simpa using h
    have hrec' : ((k + 1 : ℕ) : ℚ) * (a.choose (k + 1) : ℚ) = (a.choose k : ℚ) * ((a : ℚ) - k) := by
      rcases le_or_gt k a with hka | hka
      · rw [← Nat.cast_sub hka]
        exact_mod_cast (mul_comm _ _).trans (Nat.choose_succ_right_eq a k)
      · simp [Nat.choose_eq_zero_of_lt hka, Nat.choose_eq_zero_of_lt (hka.trans k.lt_succ_self)]
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    refine ⟨?_, ((k + 1 : ℕ) : ℚ)⁻¹ * (e' * (r - k) + (a.choose k : ℚ) * e), ?_, ?_⟩
    · rw [← inv_mul_cancel_left₀ hk0 (Ring.choose r (k + 1)), hrec]
      exact hk1.mul (hint.mul (hr.sub (isPIntegral_natCast k)))
    · exact hk1.mul ((he'.mul (hr.sub (isPIntegral_natCast k))).add
        ((isPIntegral_natCast _).mul he))
    · refine mul_left_cancel₀ hk0 ?_
      rw [mul_sub, hrec, hrec']
      field_simp
      linear_combination (r - (k : ℚ)) * hd + (a.choose k : ℚ) * hra

/-- For `r ≡ a` modulo `p`, the power `ζ ^ a` is congruent to the series `(1 + X)^r` to the order
`p - 1`. -/
theorem isCongr_binomialSeries (hζ : IsPrimitiveRoot ζ p) {r : ℚ} {a : ℕ}
    (hr : IsPIntegral p r) {e : ℚ} (he : IsPIntegral p e) (hra : r - a = p * e) :
    IsCongr p ζ (p - 1) (PowerSeries.binomialSeries ℚ r) (ζ ^ a) := by
  have hcoeff : ∀ k, PowerSeries.coeff k (PowerSeries.binomialSeries ℚ r) = Ring.choose r k :=
    fun k => by simp
  obtain ⟨u, hu, hpu⟩ := exists_natCast_eq_sub_one_pow_mul hζ
  have hpow : ζ ^ a = ∑ k ∈ range (a + 1), (a.choose k : ℂ) * (ζ - 1) ^ k := by
    conv_lhs => rw [← sub_add_cancel ζ 1, add_pow]
    exact sum_congr rfl fun k _ => by simp [mul_comm]
  have hh : (ζ ^ a - ∑ k ∈ range (p - 1), (a.choose k : ℂ) * (ζ - 1) ^ k) =
      (ζ - 1) ^ (p - 1) *
        ∑ k ∈ Ico (p - 1) (a + 1), (a.choose k : ℂ) * (ζ - 1) ^ (k - (p - 1)) := by
    rw [hpow, mul_sum]
    rcases le_or_gt (p - 1) (a + 1) with hle | hlt
    · rw [← sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
      refine sum_congr rfl fun k hk => ?_
      conv_lhs => rw [← Nat.add_sub_cancel' (mem_Ico.1 hk).1, pow_add]
      rw [Nat.add_sub_cancel' (mem_Ico.1 hk).1]
      ring
    · rw [Ico_eq_empty (by omega), sum_empty, sub_eq_zero]
      refine sum_subset (range_subset_range.2 hlt.le) fun k _ hk => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
      simp
  choose! hint e' he' hd using exists_choose_sub_choose hr he hra
  refine ⟨fun k hk => (hcoeff k).symm ▸ hint k (by omega),
    (∑ k ∈ Ico (p - 1) (a + 1), (a.choose k : ℂ) * (ζ - 1) ^ (k - (p - 1))) -
      u * ∑ k ∈ range (p - 1), (e' k : ℂ) * (ζ - 1) ^ k, ?_, ?_⟩
  · refine sub_mem (sum_mem fun k _ => mul_mem ?_ (pow_mem self_sub_one_mem _))
      (mul_mem (adjoin_le_localAdjoin hu) (sum_mem fun k hk =>
        mul_mem (ratCast_mem (he' k (by have := mem_range.1 hk; omega)))
          (pow_mem self_sub_one_mem k)))
    exact_mod_cast ratCast_mem (p := p) (ζ := ζ) (isPIntegral_natCast (a.choose k))
  · have hdiff : partialSum ζ (p - 1) (PowerSeries.binomialSeries ℚ r) -
        ∑ k ∈ range (p - 1), (a.choose k : ℂ) * (ζ - 1) ^ k =
        (p : ℂ) * ∑ k ∈ range (p - 1), (e' k : ℂ) * (ζ - 1) ^ k := by
      rw [partialSum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hcoeff, ← sub_mul, ← mul_assoc]
      congr 1
      exact_mod_cast hd k (by have := mem_range.1 hk; omega)
    rw [hpu] at hdiff
    linear_combination hh - hdiff

end CyclotomicAdic
