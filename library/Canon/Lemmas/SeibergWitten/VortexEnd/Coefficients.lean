/-
The coefficients of polynomials that are small at the zeros of another one.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The coefficients of small polynomials

Let a polynomial of degree less than `m` be bounded by the product of the `1 + ‖z - a i‖`, where the
`m` points `a i` have at most the size of decreasing numbers `1 + D i`. Its coefficients are then
bounded by products of these numbers: we interpolate the polynomial at points close to the `a i`
that have distance one.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_coeff_le`: the estimate.
-/

open Finset Polynomial

namespace SeibergWitten.VortexEnd

/-- Points in the plane can be moved by bounded distances until they have distance one. -/
theorem exists_one_le_norm_sub {m : ℕ} (a : Fin m → ℂ) :
    ∃ b : Fin m → ℂ, (∀ i, ‖b i - a i‖ ≤ 2 * m) ∧ ∀ i j, i ≠ j → 1 ≤ ‖b i - b j‖ := by
  induction m with
  | zero => exact ⟨a, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨b, hb, hb1⟩ := ih (Fin.tail a)
    -- one of `m + 1` candidates is far from the `m` other points
    obtain ⟨t, ht⟩ : ∃ t : Fin (m + 1), ∀ j, 1 ≤ ‖a 0 + 2 * (t : ℕ) - b j‖ := by
      by_contra! h
      choose f hf using h
      obtain ⟨t, t', h1, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      have h3 := (norm_sub_le (a 0 + 2 * (t : ℕ) - b (f t))
        (a 0 + 2 * (t' : ℕ) - b (f t'))).trans_lt (add_lt_add (hf t) (hf t'))
      have h4 : a 0 + 2 * (t : ℕ) - b (f t) - (a 0 + 2 * (t' : ℕ) - b (f t')) =
          ((2 * ((t : ℤ) - (t' : ℤ)) : ℤ) : ℂ) := by
        rw [h2]
        push_cast
        ring
      rw [h4, Complex.norm_intCast] at h3
      have h5 : |2 * ((t : ℤ) - (t' : ℤ))| < 2 := by exact_mod_cast h3.trans_eq one_add_one_eq_two
      have h6 : (t : ℕ) ≠ t' := fun h => h1 (Fin.ext h)
      rw [abs_lt] at h5
      omega
    refine ⟨Fin.cons (a 0 + 2 * (t : ℕ)) b, fun i => ?_, fun i j h => ?_⟩
    · cases i using Fin.cases with
      | zero =>
        have h1 : ((t : ℕ) : ℝ) ≤ (m + 1 : ℕ) := mod_cast t.2.le
        simpa using h1
      | succ i => exact (hb i).trans (by simp)
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (h rfl).elim
        | succ j => simpa using ht j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa [norm_sub_rev] using ht i
        | succ j => simpa using hb1 i j (by simpa using h)

/-- A product of some of decreasing numbers is at most the product of the first ones. -/
theorem prod_le_prod_Iio {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f) (hf0 : ∀ i, 0 ≤ f i) (k : Fin m)
    {t : Finset (Fin m)} (ht : t.card = k) : ∏ i ∈ t, f i ≤ ∏ i ∈ Iio k, f i := by
  rw [← prod_inter_mul_prod_sdiff t (Iio k), ← prod_inter_mul_prod_sdiff (Iio k) t, inter_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hf0 i)
  calc ∏ i ∈ t \ Iio k, f i ≤ ∏ i ∈ t \ Iio k, f k :=
        prod_le_prod (fun i _ => hf0 i) fun i hi => hf (by simpa using (mem_sdiff.1 hi).2)
    _ = ∏ i ∈ Iio k \ t, f k := by
        rw [prod_const, prod_const, card_sdiff_comm (by simpa using ht)]
    _ ≤ ∏ i ∈ Iio k \ t, f i :=
        prod_le_prod (fun i _ => hf0 k) fun i hi => hf (mem_Iio.1 (mem_sdiff.1 hi).1).le

/-- The first of the decreasing numbers bound the distances from the points `a i`. -/
theorem exists_pow_mul_prod_le (K : ℝ) (m : ℕ) :
    ∃ M : ℝ, ∀ (a : Fin m → ℂ) (D : Fin m → ℝ), Antitone D → (∀ i, 0 ≤ D i) →
      (∀ i, ‖a i‖ ≤ K * (1 + D i)) → (∀ i j, i < j → D i ≤ K * (1 + ‖a i - a j‖)) →
        ∀ (k : Fin m) (z : ℂ),
          ‖z‖ ^ (m - 1 - k) * ∏ i ∈ Iio k, (1 + D i) ≤ M * ∏ i, (1 + ‖z - a i‖) := by
  refine ⟨(2 * (|K| + 1) ^ 2) ^ m, fun a D hD hD0 ha haD k z => ?_⟩
  -- the root nearest to `z` takes the place of `k`
  obtain ⟨j, -, hj⟩ := exists_min_image univ (fun i => ‖z - a i‖) ⟨k, mem_univ k⟩
  have hK := abs_nonneg K
  have h1 (i : Fin m) (hi : i ≠ j) :
      1 + D (min i j) ≤ 2 * (|K| + 1) * (1 + ‖z - a i‖) := by
    have h2 : ‖a i - a j‖ ≤ 2 * ‖z - a i‖ := by
      have := norm_sub_le (z - a j) (z - a i)
      rw [sub_sub_sub_cancel_left] at this
      linarith [hj i (mem_univ i)]
    have h3 : D (min i j) ≤ |K| * (1 + ‖a i - a j‖) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      rcases lt_or_gt_of_ne hi with h | h
      · simpa [min_eq_left h.le] using haD i j h
      · simpa [min_eq_right h.le, norm_sub_rev] using haD j i h
    nlinarith [norm_nonneg (z - a i)]
  have h2 (i : Fin m) (hi : i ≠ j) : 1 + D i ≤ 2 * (|K| + 1) ^ 2 * (1 + ‖z - a i‖) ∧
      ‖z‖ ≤ 2 * (|K| + 1) ^ 2 * (1 + ‖z - a i‖) := by
    have h3 := h1 i hi
    have h4 := norm_le_norm_sub_add z (a i)
    have h5 : ‖a i‖ ≤ |K| * (1 + D i) :=
      (ha i).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith [hD0 i]))
    have h6 := hD (min_le_left i j)
    have h7 := h5.trans (mul_le_mul_of_nonneg_left ((add_le_add_right h6 1).trans h3) hK)
    have h8 : 0 ≤ |K| * ‖z - a i‖ := by positivity
    have h9 : 0 ≤ |K| ^ 2 * ‖z - a i‖ := by positivity
    constructor <;> nlinarith [norm_nonneg (z - a i)]
  set v : Fin m → ℝ := fun i => (if i < k then 1 + D i else 1) * if k < i then ‖z‖ else 1 with hv
  have h3 : ‖z‖ ^ (m - 1 - k) * ∏ i ∈ Iio k, (1 + D i) = ∏ i, v i := by
    have h4 : univ.filter (k < ·) = Ioi k := by ext; simp
    have h5 : univ.filter (· < k) = Iio k := by ext; simp
    rw [hv, prod_mul_distrib, prod_ite, prod_ite, h4, h5]
    simp [mul_comm]
  have h4 : (2 * (|K| + 1) ^ 2) ^ m = ∏ i : Fin m, 2 * (|K| + 1) ^ 2 := by simp
  rw [h3, ← Equiv.prod_comp (Equiv.swap j k), h4, ← prod_mul_distrib]
  have h5 (i : Fin m) : 1 ≤ 2 * (|K| + 1) ^ 2 * (1 + ‖z - a i‖) := by
    have : 0 ≤ |K| ^ 2 * ‖z - a i‖ := by positivity
    have : 0 ≤ |K| * ‖z - a i‖ := by positivity
    nlinarith [norm_nonneg (z - a i)]
  refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · have := hD0 (Equiv.swap j k i)
    simp only [hv]
    positivity
  · rcases eq_or_ne i j with rfl | h6
    · simpa [hv] using h5 i
    rcases eq_or_ne i k with rfl | h7
    · rw [Equiv.swap_apply_right]
      rcases lt_or_gt_of_ne h6 with h8 | h8
      · simpa [hv, h8, h8.not_gt] using (h2 i h6).2
      · have h9 := h1 i h6
        rw [min_eq_right h8.le] at h9
        have h10 : 2 * (|K| + 1) * (1 + ‖z - a i‖) ≤ 2 * (|K| + 1) ^ 2 * (1 + ‖z - a i‖) := by
          gcongr
          nlinarith
        simpa [hv, h8, h8.not_gt] using h9.trans h10
    · rw [Equiv.swap_apply_of_ne_of_ne h6 h7]
      rcases lt_or_gt_of_ne h7 with h8 | h8
      · simpa [hv, h8, h8.not_gt] using (h2 i h6).1
      · simpa [hv, h8, h8.not_gt] using (h2 i h6).2

/-- The coefficients of a monic polynomial in terms of the sizes of its zeros. -/
theorem norm_coeff_prod_le {m : ℕ} {L : ℝ} {b : Fin m → ℂ} {f : Fin m → ℝ} (hf : Antitone f)
    (hf0 : ∀ i, 0 ≤ f i) (hL : 1 ≤ L) (hb : ∀ i, ‖b i‖ ≤ L * f i) (i k : Fin m) :
    ‖(∏ j ∈ univ.erase i, (X - C (b j))).coeff (m - 1 - k)‖ ≤
      (2 * L) ^ m * ∏ j ∈ Iio k, f j := by
  have h4 : m - 1 - k ≤ Multiset.card ((univ.erase i).val.map b) := by simp
  have h5 : ∏ j ∈ univ.erase i, (X - C (b j)) =
      (((univ.erase i).val.map b).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  have h6 : Multiset.card ((univ.erase i).val.map b) - (m - 1 - k) = k := by
    have := k.2
    simp
    omega
  have h7 (t : Finset (Fin m)) (ht : t ∈ powersetCard k (univ.erase i)) :
      ‖t.prod b‖ ≤ L ^ m * ∏ j ∈ Iio k, f j := by
    have ht1 : t.card = k := (mem_powersetCard.1 ht).2
    calc ‖t.prod b‖ ≤ ∏ j ∈ t, L * f j := by
          rw [norm_prod]
          exact prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hb j
      _ = L ^ (k : ℕ) * ∏ j ∈ t, f j := by rw [prod_mul_distrib, prod_const, ht1]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hL k.2.le) (prod_le_prod_Iio hf hf0 k ht1)
          (prod_nonneg fun j _ => hf0 j) (by positivity)
  have h8 : ((powersetCard k (univ.erase i)).card : ℝ) ≤ 2 ^ m := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    exact_mod_cast (Nat.choose_le_two_pow (m - 1) k).trans
      (Nat.pow_le_pow_right two_pos (Nat.sub_le m 1))
  rw [h5, Multiset.prod_X_sub_C_coeff _ h4, h6, Finset.esymm_map_val, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  refine (norm_sum_le_of_le _ h7).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right h8 (mul_nonneg (by positivity) (prod_nonneg fun j _ => hf0 j))

/-- Polynomials bounded by a product of `m` factors. -/
theorem exists_norm_coeff_le_prod (K : ℝ) (m : ℕ) :
    ∃ M : ℝ, ∀ (a : Fin m → ℂ) (D : Fin m → ℝ), Antitone D → (∀ i, 0 ≤ D i) →
      (∀ i, ‖a i‖ ≤ K * (1 + D i)) → ∀ R : ℂ[X], R.degree < m →
        (∀ z, ‖R.eval z‖ ≤ ∏ i, (1 + ‖z - a i‖)) → ∀ k : Fin m,
          ‖R.coeff (m - 1 - k)‖ ≤ M * ∏ i ∈ Iio k, (1 + D i) := by
  refine ⟨m * ((2 * m + 2) ^ m * (2 * (|K| + 2 * m + 1)) ^ m), fun a D hD hD0 ha R hR hRa k => ?_⟩
  -- interpolation at points that are far from each other
  obtain ⟨b, hb, hb1⟩ := exists_one_le_norm_sub a
  have hinj : Set.InjOn b (univ : Finset (Fin m)) := by
    intro i _ j _ hij
    by_contra h
    have := hb1 i j h
    rw [hij, sub_self, norm_zero] at this
    linarith
  have hprod (i : Fin m) : 0 < ∏ j ∈ univ.erase i, ‖b i - b j‖ :=
    prod_pos fun j hj => one_pos.trans_le (hb1 i j (ne_of_mem_erase hj).symm)
  have h1 (i : Fin m) : ‖R.eval (b i)‖ ≤ (2 * m + 2) ^ m * ∏ j ∈ univ.erase i, ‖b i - b j‖ := by
    have h4 : (2 * m + 2 : ℝ) ^ m = ∏ j : Fin m, (2 * m + 2 : ℝ) := by simp
    refine (hRa (b i)).trans ?_
    rw [h4, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun _ => (2 * m + 2 : ℝ)) (mem_univ i), mul_assoc, ← prod_mul_distrib]
    refine mul_le_mul (by linarith [hb i]) (prod_le_prod (fun j _ => by positivity) fun j hj => ?_)
      (prod_nonneg fun j _ => by positivity) (by positivity)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (b i) (b j) (a j)
    have h6 := hb1 i j (ne_of_mem_erase hj).symm
    have h7 := hb j
    have h8 : (m : ℝ) ≤ m * ‖b i - b j‖ := le_mul_of_one_le_right (by positivity) h6
    linarith
  have h2 (j : Fin m) : ‖b j‖ ≤ (|K| + 2 * m + 1) * (1 + D j) := by
    have h9 := norm_le_norm_sub_add (b j) (a j)
    have h10 : ‖a j‖ ≤ |K| * (1 + D j) :=
      (ha j).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith [hD0 j]))
    have h11 : 0 ≤ m * D j := mul_nonneg (by positivity) (hD0 j)
    nlinarith [hb j, hD0 j]
  have h3 := Lagrange.eq_interpolate hinj (f := R) (by simpa using hR)
  rw [h3, Lagrange.interpolate_eq_sum, finsetSum_coeff]
  refine (norm_sum_le_of_le _ (n := fun _ => (2 * m + 2) ^ m *
    ((2 * (|K| + 2 * m + 1)) ^ m * ∏ i ∈ Iio k, (1 + D i))) fun i _ => ?_).trans_eq ?_
  · rw [coeff_C_mul, norm_mul, norm_div, norm_prod]
    refine mul_le_mul ((div_le_iff₀ (hprod i)).2 (h1 i)) (norm_coeff_prod_le
      (fun i j hij => add_le_add_right (hD hij) 1) (fun j => ?_) ?_ h2 i k) (norm_nonneg _)
      (by positivity)
    · linarith [hD0 j]
    · linarith [abs_nonneg K, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **The coefficients of small polynomials.** Let decreasing numbers `D i` control the points `a i`
and their distances. Then a power of `‖z‖` times some of the `1 + D i` is bounded by the product of
the `1 + ‖z - a i‖`, and so are the coefficients of a polynomial that is bounded by this product. -/
theorem exists_norm_coeff_le (K : ℝ) (m : ℕ) :
    ∃ M : ℝ, ∀ (a : Fin m → ℂ) (D : Fin m → ℝ), Antitone D → (∀ i, 0 ≤ D i) →
      (∀ i, ‖a i‖ ≤ K * (1 + D i)) → (∀ i j, i < j → D i ≤ K * (1 + ‖a i - a j‖)) →
        (∀ (k : Fin m) (z : ℂ),
          ‖z‖ ^ (m - 1 - k) * ∏ i ∈ Iio k, (1 + D i) ≤ M * ∏ i, (1 + ‖z - a i‖)) ∧
        ∀ R : ℂ[X], R.degree < m → (∀ z, ‖R.eval z‖ ≤ ∏ i, (1 + ‖z - a i‖)) → ∀ k : Fin m,
          ‖R.coeff (m - 1 - k)‖ ≤ M * ∏ i ∈ Iio k, (1 + D i) := by
  obtain ⟨M, hM⟩ := exists_pow_mul_prod_le K m
  obtain ⟨N, hN⟩ := exists_norm_coeff_le_prod K m
  refine ⟨max M N, fun a D hD hD0 ha haD => ⟨fun k z => ?_, fun R hR hRa k => ?_⟩⟩
  · exact (hM a D hD hD0 ha haD k z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (prod_nonneg fun i _ => by positivity))
  · exact (hN a D hD hD0 ha R hR hRa k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (prod_nonneg fun i _ => by linarith [hD0 i]))

end SeibergWitten.VortexEnd
