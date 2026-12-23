/-
Signs of the sine determinants: the sign at increasing exponents, and the sign change under
multiplication of the angle by nine.
-/
import Canon.Lemmas.TensorCat.SymplecticLevel.SineDet
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators

/-!
# Signs of sine determinants

* `TensorCat.SymplecticLevel.sineDet_mul_pos`: at the angles `π (a + 1) / (2 N + 1)` all
  increasing exponent vectors between `1` and `2 N` give determinants of one sign.
* `TensorCat.SymplecticLevel.sineDet_succ_ne_zero`: the determinant at the exponents `b + 1`
  does not vanish.
* `TensorCat.SymplecticLevel.sineDet_nine_mul_neg`: for `N = 18 m + 3` multiplying the angles by
  nine changes the sign of the determinant at the exponents `b + 1`.
-/

namespace TensorCat.SymplecticLevel

open Real Matrix Finset
open scoped Real

variable {N : ℕ}

/-- The determinant at the angles `π k (a + 1) / (2 N + 1)` as a product. -/
theorem sineDet_levelAngle_eq (k : ℝ) (c : Fin N → ℝ) :
    sineDet (levelAngle N k) c =
      (∏ b, sin (π * k * c b / (2 * N + 1))) * ∏ i, ∏ j ∈ Ioi i,
        (2 * cos (π * k * c j / (2 * N + 1)) - 2 * cos (π * k * c i / (2 * N + 1))) := by
  rw [← sineDet_succ_eq_prod, sineDet]
  congr 1
  ext a b
  simp only [Matrix.of_apply, levelAngle]
  congr 1
  ring

/-- Strictly increasing exponents in the open interval `(0, 2 N + 1)` give determinants of one
sign. -/
theorem sineDet_mul_pos {c c' : Fin N → ℝ} (hc : StrictMono c)
    (hmem : ∀ b, c b ∈ Set.Ioo (0 : ℝ) (2 * N + 1)) (hc' : StrictMono c')
    (hmem' : ∀ b, c' b ∈ Set.Ioo (0 : ℝ) (2 * N + 1)) :
    0 < sineDet (levelAngle N 1) c * sineDet (levelAngle N 1) c' := by
  have harg : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (2 * N + 1) →
      π * 1 * t / (2 * N + 1) ∈ Set.Ioo (0 : ℝ) π := by
    intro t ht
    have hl : (0 : ℝ) < 2 * N + 1 := by positivity
    refine ⟨by have := ht.1; positivity, ?_⟩
    rw [div_lt_iff₀ hl, mul_one]
    exact mul_lt_mul_of_pos_left ht.2 pi_pos
  have hneg : ∀ {d : Fin N → ℝ}, StrictMono d → (∀ b, d b ∈ Set.Ioo (0 : ℝ) (2 * N + 1)) →
      ∀ i j, i < j →
        2 * cos (π * 1 * d j / (2 * N + 1)) - 2 * cos (π * 1 * d i / (2 * N + 1)) < 0 := by
    intro d hd hdm i j hij
    have hlt : π * 1 * d i / (2 * (N : ℝ) + 1) < π * 1 * d j / (2 * N + 1) := by
      gcongr
      exact hd hij
    have := strictAntiOn_cos (Set.Ioo_subset_Icc_self (harg _ (hdm i)))
      (Set.Ioo_subset_Icc_self (harg _ (hdm j))) hlt
    linarith
  rw [sineDet_levelAngle_eq, sineDet_levelAngle_eq, mul_mul_mul_comm]
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun b _ => sin_pos_of_mem_Ioo (harg _ (hmem b))
  · exact Finset.prod_pos fun b _ => sin_pos_of_mem_Ioo (harg _ (hmem' b))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj => ?_
    exact mul_pos_of_neg_of_neg (hneg hc hmem i j (Finset.mem_Ioi.1 hj))
      (hneg hc' hmem' i j (Finset.mem_Ioi.1 hj))

/-- The determinant at the exponents `b + 1` does not vanish. -/
theorem sineDet_succ_ne_zero (N : ℕ) :
    sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) ≠ 0 := by
  intro h
  have hs : StrictMono fun b : Fin N => ((b : ℕ) : ℝ) + 1 := fun a b hab => by simpa using hab
  have hm : ∀ b : Fin N, ((b : ℕ) : ℝ) + 1 ∈ Set.Ioo (0 : ℝ) (2 * N + 1) := fun b => by
    have : ((b : ℕ) : ℝ) < N := by exact_mod_cast b.isLt
    constructor <;> linarith [(Nat.cast_nonneg (b : ℕ) : (0 : ℝ) ≤ (b : ℕ))]
  simpa [h] using sineDet_mul_pos hs hm hs hm

/-- The sine `sin (π k n / (2 l))` for `l = 2 N + 1`. -/
noncomputable def halfSine (N : ℕ) (k : ℝ) (n : ℕ) : ℝ :=
  sin (π * k * n / (2 * (2 * N + 1)))

/-- The determinant at the exponents `b + 1` as a product of half sines. -/
theorem sineDet_succ_levelAngle (k : ℝ) :
    sineDet (levelAngle N k) (fun b => ((b : ℕ) : ℝ) + 1) =
      (∏ j ∈ range N, halfSine N k (2 * (j + 1))) * ∏ j ∈ range N, ∏ i ∈ range j,
        (-4 * halfSine N k (j + 1 + (i + 1)) * halfSine N k (j - i)) := by
  rw [sineDet_levelAngle_eq]
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range (fun j => halfSine N k (2 * (j + 1)))]
    refine Finset.prod_congr rfl fun b _ => ?_
    unfold halfSine
    congr 1
    push_cast
    field_simp
  · rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ range j,
      (-4 * halfSine N k (j + 1 + (i + 1)) * halfSine N k (j - i))),
      Finset.prod_comm' (s := univ) (t := fun i => Ioi i) (t' := univ) (s' := fun j => Iio j)
        (by simp)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hmap : range (j : ℕ) = (Iio j).map Fin.valEmbedding := by
      rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
    rw [hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (i : ℕ) ≤ (j : ℕ) := (Fin.lt_def.1 (Finset.mem_Iio.1 hi)).le
    simp only [Fin.valEmbedding_apply]
    rw [← mul_sub, cos_sub_cos]
    unfold halfSine
    rw [Nat.cast_sub hij]
    push_cast
    have e1 : (π * k * ((j : ℕ) + 1 : ℝ) / (2 * N + 1) + π * k * ((i : ℕ) + 1 : ℝ) /
        (2 * N + 1)) / 2 = π * k * ((j : ℕ) + 1 + ((i : ℕ) + 1) : ℝ) / (2 * (2 * N + 1)) := by
      field_simp
    have e2 : (π * k * ((j : ℕ) + 1 : ℝ) / (2 * N + 1) - π * k * ((i : ℕ) + 1 : ℝ) /
        (2 * N + 1)) / 2 = π * k * ((j : ℕ) - (i : ℕ) : ℝ) / (2 * (2 * N + 1)) := by
      field_simp
      ring
    rw [e1, e2]
    ring

/-- For a fixed `j` the numbers `j + 1 + i + 1` and `j - i`, with `2 (j + 1)`, are all numbers
from `1` to `2 (j + 1)` except `j + 1`. -/
theorem mul_prod_halfSums {M : Type*} [CommMonoid M] (f : ℕ → M) (j : ℕ) :
    f (j + 1) * (f (2 * (j + 1)) * ∏ i ∈ range j, f (j + 1 + (i + 1)) * f (j - i)) =
      ∏ n ∈ Icc 1 (2 * (j + 1)), f n := by
  have hA : ∏ i ∈ range j, f (j - i) = ∏ n ∈ range j, f (n + 1) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    congr 1
    omega
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    show 2 * (j + 1) = j + 1 + (j + 1) by omega, Finset.prod_range_add, Finset.prod_range_succ,
    Finset.prod_range_succ (fun n => f (1 + (j + 1 + n))), Finset.prod_mul_distrib, hA]
  have e1 : ∏ x ∈ range j, f (1 + x) = ∏ x ∈ range j, f (x + 1) :=
    Finset.prod_congr rfl fun x _ => by rw [add_comm]
  have e2 : ∏ x ∈ range j, f (1 + (j + 1 + x)) = ∏ x ∈ range j, f (j + 1 + (x + 1)) :=
    Finset.prod_congr rfl fun x _ => by congr 1; omega
  rw [e1, e2, show 1 + j = j + 1 by omega, show 1 + (j + 1 + j) = j + 1 + (j + 1) by omega]
  ac_rfl

/-- For `2 N + 1 = 36 m + 7` the sine at nine times `π n / (2 (2 N + 1))` is negative exactly on
two intervals. -/
theorem halfSine_nine_mul_pos {m n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 36 * m + 6) :
    0 < (if (8 * m + 2 ≤ n ∧ n ≤ 16 * m + 3) ∨ (24 * m + 5 ≤ n ∧ n ≤ 32 * m + 6) then (-1 : ℝ)
        else 1) *
      (halfSine (18 * m + 3) 9 n * halfSine (18 * m + 3) 1 n) := by
  have hl : (0 : ℝ) < 2 * (2 * ((18 * m + 3 : ℕ) : ℝ) + 1) := by positivity
  have h1 : 0 < halfSine (18 * m + 3) 1 n := by
    refine sin_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      positivity
    · rw [div_lt_iff₀ hl, mul_one]
      have : (n : ℝ) ≤ 36 * m + 6 := by exact_mod_cast hn2
      refine mul_lt_mul_of_pos_left ?_ pi_pos
      push_cast
      linarith
  have key : ∀ q : ℕ, q * (72 * m + 14) < 9 * n → 9 * n < (q + 1) * (72 * m + 14) →
      0 < (-1 : ℝ) ^ q * halfSine (18 * m + 3) 9 n := by
    intro q hq hq'
    have e : π * 9 * n / (2 * (2 * ((18 * m + 3 : ℕ) : ℝ) + 1)) =
        π * ((9 * n : ℝ) / (72 * m + 14) - q) + q * π := by
      push_cast
      field_simp
      ring
    rw [halfSine, e, sin_add_nat_mul_pi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    have hq1 : (q : ℝ) * (72 * m + 14) < 9 * n := by exact_mod_cast hq
    have hq2 : (9 : ℝ) * n < (q + 1) * (72 * m + 14) := by exact_mod_cast hq'
    have hd : (0 : ℝ) < 72 * m + 14 := by positivity
    refine sin_pos_of_mem_Ioo ⟨mul_pos pi_pos ?_, ?_⟩
    · rw [sub_pos, lt_div_iff₀ hd]
      exact hq1
    · have : (9 * n : ℝ) / (72 * m + 14) - q < 1 := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
        linarith
      calc π * ((9 * n : ℝ) / (72 * m + 14) - q) < π * 1 := mul_lt_mul_of_pos_left this pi_pos
        _ = π := mul_one π
  rw [← mul_assoc]
  refine mul_pos ?_ h1
  split_ifs with h
  · rcases h with h | h
    · simpa using key 1 (by omega) (by omega)
    · simpa [pow_succ] using key 3 (by omega) (by omega)
  · rcases lt_or_ge n (8 * m + 2) with h' | h'
    · simpa using key 0 (by omega) (by omega)
    · rcases lt_or_ge n (24 * m + 5) with h'' | h''
      · simpa using key 2 (by omega) (by omega)
      · simpa [pow_succ] using key 4 (by omega) (by omega)

/-- The number of integers between `1` and `2 j` in the two intervals of negativity is odd
exactly for `4 m + 1 ≤ j ≤ 8 m + 1`. -/
theorem neg_one_pow_card_negative (m j : ℕ) :
    ∏ n ∈ Icc 1 (2 * j),
        (if (8 * m + 2 ≤ n ∧ n ≤ 16 * m + 3) ∨ (24 * m + 5 ≤ n ∧ n ≤ 32 * m + 6) then (-1 : ℝ)
          else 1) =
      if 4 * m + 1 ≤ j ∧ j ≤ 8 * m + 1 then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_or,
    Finset.card_union_of_disjoint]
  · have h1 : (Icc 1 (2 * j)).filter (fun n => 8 * m + 2 ≤ n ∧ n ≤ 16 * m + 3) =
        Icc (8 * m + 2) (min (2 * j) (16 * m + 3)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      omega
    have h2 : (Icc 1 (2 * j)).filter (fun n => 24 * m + 5 ≤ n ∧ n ≤ 32 * m + 6) =
        Icc (24 * m + 5) (min (2 * j) (32 * m + 6)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      omega
    rw [h1, h2, Nat.card_Icc, Nat.card_Icc]
    split_ifs with h
    · refine Odd.neg_one_pow ?_
      rw [Nat.odd_iff]
      omega
    · refine Even.neg_one_pow ?_
      rw [Nat.even_iff]
      omega
  · rw [Finset.disjoint_filter]
    intro n _ h
    omega

/-- **Sign change.** For `N = 18 m + 3` the determinant at the exponents `b + 1` changes sign
when the angles are multiplied by nine. -/
theorem sineDet_nine_mul_neg (m : ℕ) :
    sineDet (levelAngle (18 * m + 3) 9) (fun b => ((b : ℕ) : ℝ) + 1) *
      sineDet (levelAngle (18 * m + 3) 1) (fun b => ((b : ℕ) : ℝ) + 1) < 0 := by
  set N := 18 * m + 3 with hN
  set ε : ℕ → ℝ := fun n =>
    if (8 * m + 2 ≤ n ∧ n ≤ 16 * m + 3) ∨ (24 * m + 5 ≤ n ∧ n ≤ 32 * m + 6) then -1 else 1
    with hε
  set P : ℕ → ℝ := fun n => halfSine N 9 n * halfSine N 1 n with hP
  have hpos : ∀ n, 1 ≤ n → n ≤ 36 * m + 6 → 0 < ε n * P n := fun n h1 h2 =>
    halfSine_nine_mul_pos h1 h2
  have hW : sineDet (levelAngle N 9) (fun b => ((b : ℕ) : ℝ) + 1) *
      sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) =
      ∏ j ∈ range N, (P (2 * (j + 1)) * ∏ i ∈ range j, P (j + 1 + (i + 1)) * P (j - i)) *
        ∏ _i ∈ range j, (16 : ℝ) := by
    rw [sineDet_succ_levelAngle, sineDet_succ_levelAngle, mul_mul_mul_comm,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hP, mul_assoc, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hW, Finset.prod_mul_distrib]
  refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j _ => Finset.prod_pos fun _ _ => by
    norm_num)
  have hj : ∀ j ∈ range N, 0 < (ε (j + 1) * ∏ n ∈ Icc 1 (2 * (j + 1)), ε n) *
      (P (2 * (j + 1)) * ∏ i ∈ range j, P (j + 1 + (i + 1)) * P (j - i)) := by
    intro j hjN
    rw [Finset.mem_range] at hjN
    have hfull : 0 < ∏ n ∈ Icc 1 (2 * (j + 1)), ε n * P n :=
      Finset.prod_pos fun n hn => by
        rw [Finset.mem_Icc] at hn
        exact hpos n hn.1 (by omega)
    rw [Finset.prod_mul_distrib, ← mul_prod_halfSums P j] at hfull
    have hP1 := hpos (j + 1) (by omega) (by omega)
    have hε2 : ε (j + 1) * ε (j + 1) = 1 := by
      simp only [hε]
      split_ifs <;> norm_num
    have e : (ε (j + 1) * ∏ n ∈ Icc 1 (2 * (j + 1)), ε n) *
        (P (2 * (j + 1)) * ∏ i ∈ range j, P (j + 1 + (i + 1)) * P (j - i)) *
          (ε (j + 1) * P (j + 1)) =
        ε (j + 1) * ε (j + 1) * ((∏ n ∈ Icc 1 (2 * (j + 1)), ε n) *
          (P (j + 1) * (P (2 * (j + 1)) * ∏ i ∈ range j, P (j + 1 + (i + 1)) * P (j - i)))) := by
      ring
    rw [hε2, one_mul] at e
    exact pos_of_mul_pos_left (e ▸ hfull) hP1.le
  have htot := Finset.prod_pos hj
  rw [Finset.prod_mul_distrib] at htot
  have hsgn : ∏ j ∈ range N, (ε (j + 1) * ∏ n ∈ Icc 1 (2 * (j + 1)), ε n) = -1 := by
    have h1 : ∏ j ∈ range N, ε (j + 1) = 1 := by
      have : ∏ j ∈ range N, ε (j + 1) = ∏ n ∈ Icc 1 N, ε n := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
        exact Finset.prod_congr rfl fun x _ => by rw [add_comm]
      rw [this]
      simp only [hε]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have h : (Icc 1 N).filter (fun n =>
          (8 * m + 2 ≤ n ∧ n ≤ 16 * m + 3) ∨ (24 * m + 5 ≤ n ∧ n ≤ 32 * m + 6)) =
          Icc (8 * m + 2) (16 * m + 3) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [h, Nat.card_Icc]
      refine Even.neg_one_pow ?_
      rw [Nat.even_iff]
      omega
    rw [Finset.prod_mul_distrib, h1, one_mul]
    simp only [hε, neg_one_pow_card_negative]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have h : (range N).filter (fun j => 4 * m + 1 ≤ j + 1 ∧ j + 1 ≤ 8 * m + 1) =
        Icc (4 * m) (8 * m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [h, Nat.card_Icc]
    refine Odd.neg_one_pow ?_
    rw [Nat.odd_iff]
    omega
  rw [hsgn] at htot
  linarith

end TensorCat.SymplecticLevel
