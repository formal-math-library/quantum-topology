/-
The weights of the coefficients of polynomials on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize
import Canon.Lemmas.SeibergWitten.VortexEnd.Coefficients
import Canon.Lemmas.SeibergWitten.VortexEnd.CylinderWeight
import Canon.Lemmas.SeibergWitten.VortexEnd.Exponents
import Mathlib.NumberTheory.Real.Irrational

/-!
# Weights on an end with many sheets

The sheets of an end are of the size of exponential functions, or zero. So the coefficients of the
polynomials that are small in comparison with a vortex are bounded by products of exponential
functions. If the orbit is elliptic, then no product of these exponential functions lies in the
spectrum of the circle, and the Cauchy-Riemann operator is bounded below for these weights.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_weights`: the weights of the coefficients.
* `SeibergWitten.VortexEnd.exists_integral_prod_weight_le`: the inequality for products.
-/

open Complex Filter Finset Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The weighted inequality on the cylinder, for any set of exponents. -/
theorem exists_integral_prod_weight_le {ι : Type*} {T : Finset ι} {μ : ι → ℝ} {θ : ℝ} (hτ : 0 < τ)
    (hμ : ∀ i ∈ T, 0 < μ i) (h : ∀ A ⊆ T, ∀ N : ℤ, τ * ∑ i ∈ A, μ i ≠ θ + 2 * π * N) :
    ∃ K : ℝ, ∀ (ρ : ℝ) (f : ℂ → ℂ), 0 < ρ → ContDiff ℝ ∞ f →
      (∀ b, f (b + τ * I) = exp (-(θ * I)) * f b) → (∃ R : ℝ, ∀ b : ℂ, R ≤ |b.re| → f b = 0) →
        ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, ((∏ i ∈ T, (1 + ρ * Real.exp (-(μ i * s)))) * ‖f ⟨s, t⟩‖) ^ 2 ≤
          K * ∫ s : ℝ, ∫ t in (0 : ℝ)..τ,
            ((∏ i ∈ T, (1 + ρ * Real.exp (-(μ i * s)))) * ‖2 * wirtinger f ⟨s, t⟩‖) ^ 2 := by
  have h1 (g : ι → ℝ) : ∏ i ∈ T, g i = ∏ i, g (T.equivFin.symm i) := by
    rw [← Finset.prod_coe_sort]
    exact (Equiv.prod_comp T.equivFin.symm fun i => g i).symm
  simp only [h1]
  refine exists_integral_weight_le (μ := fun i => μ (T.equivFin.symm i)) hτ
    (fun i => hμ _ (T.equivFin.symm i).2) fun A N => ?_
  have h2 := h (A.map (T.equivFin.symm.toEmbedding.trans (.subtype _))) (fun i hi => ?_) N
  · simpa using h2
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact (T.equivFin.symm j).2

/-- The exponents of all sheets. -/
theorem IsSheets.exists_exponents (ha : IsSheets τ φ S a) (hτ : 0 < τ) :
    ∃ (Z : Finset (Fin m)) (μ : Fin m → ℝ) (K S' : ℝ), 0 ≤ S' ∧ S ≤ S' ∧ 0 ≤ K ∧
      (∀ i ∉ Z, ∀ b, S' < b.re → a i b = 0) ∧ ∀ i ∈ Z, 0 < μ i ∧
        (∃ (p : ℤ) (q : ℕ), 0 < q ∧ q * (μ i * τ - φ) = 2 * π * p) ∧ ∀ b : ℂ, S' < b.re →
          Real.exp (-(μ i * b.re)) ≤ K * ‖a i b‖ ∧ ‖a i b‖ ≤ K * Real.exp (-(μ i * b.re)) := by
  classical
  have h (i : Fin m) : ∃ μ K S' : ℝ, S ≤ S' ∧ 0 ≤ K ∧ ((∀ b, S' < b.re → a i b = 0) ∨ 0 < μ ∧
      (∃ (p : ℤ) (q : ℕ), 0 < q ∧ q * (μ * τ - φ) = 2 * π * p) ∧ ∀ b : ℂ, S' < b.re →
        Real.exp (-(μ * b.re)) ≤ K * ‖a i b‖ ∧ ‖a i b‖ ≤ K * Real.exp (-(μ * b.re))) := by
    obtain h | ⟨μ, K, S', p, q, hμ, hq, hpq, hS, h⟩ := ha.exists_exponent hτ i
    · exact ⟨0, 0, S, le_rfl, le_rfl, .inl h⟩
    · exact ⟨μ, |K|, S', hS, abs_nonneg K, .inr ⟨hμ, ⟨p, q, hq, hpq⟩, fun b hb =>
        ⟨(h b hb).1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)),
          (h b hb).2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)⟩⟩⟩
  choose μ K S' hS hK h using h
  obtain ⟨T, hT⟩ := (univ.image S').exists_le
  have hT' (i : Fin m) : S' i ≤ T := hT _ (mem_image_of_mem _ (mem_univ i))
  refine ⟨univ.filter fun i => ¬ ∀ b : ℂ, S' i < b.re → a i b = 0, μ, ∑ i, K i, max (max S 0) T,
    (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _),
    sum_nonneg fun i _ => hK i, fun i hi b hb => ?_, fun i hi => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, not_not] at hi
    exact hi b (((hT' i).trans (le_max_right _ _)).trans_lt hb)
  · simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨hμ, hpq, h1⟩ := (h i).resolve_left hi
    have hKi : K i ≤ ∑ i, K i := single_le_sum (fun i _ => hK i) (mem_univ i)
    refine ⟨hμ, hpq, fun b hb => ?_⟩
    obtain ⟨h2, h3⟩ := h1 b (((hT' i).trans (le_max_right _ _)).trans_lt hb)
    exact ⟨h2.trans (mul_le_mul_of_nonneg_right hKi (norm_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right hKi (Real.exp_pos _).le)⟩

/-- The coefficients of small polynomials, if decreasing numbers are comparable to the sheets. -/
theorem IsSheets.exists_coeff_le (ha : IsSheets τ φ S a) (hκ : 0 < κ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ M : ℝ, ∀ (ρ : ℝ) (b : ℂ) (σ : Equiv.Perm (Fin m)) (D : Fin m → ℝ), 0 < ρ → S < b.re →
      Antitone D → (∀ i, 0 ≤ D i) →
      (∀ i, D i ≤ K * ‖ρ * a (σ i) b‖ ∧ ‖ρ * a (σ i) b‖ ≤ K * D i) →
        (∀ (k : Fin m) (z : ℂ), (∏ i ∈ Iio k, (1 + D i)) *
          (‖z‖ ^ (m - 1 - k) * Real.exp (potential κ (sheetPolynomial ρ a b) z)) ≤ M) ∧
        ∀ R : ℂ[X], R.degree < m →
          (∀ z, ‖R.eval z‖ * Real.exp (potential κ (sheetPolynomial ρ a b) z) ≤ 1) → ∀ k : Fin m,
            ‖R.coeff (m - 1 - k)‖ ≤ M * ∏ i ∈ Iio k, (1 + D i) := by
  obtain ⟨c, hc, hle⟩ := ha.exists_le
  obtain ⟨L, hL⟩ := exists_exp_potential_le hκ m
  obtain ⟨M, hM⟩ := exists_norm_coeff_le (max K (K / c)) m
  refine ⟨|M| * L, fun ρ b σ D hρ hb hDa hD0 hDe => ?_⟩
  have hKc : 0 ≤ K / c := by positivity
  obtain ⟨h1, h2⟩ := hM (fun i => ρ * a (σ i) b) D hDa hD0
    (fun i => (hDe i).2.trans (mul_le_mul (le_max_left _ _) (by linarith) (hD0 i)
      (hK.trans (le_max_left _ _)))) fun i j hij => by
      have h1 := mul_le_mul_of_nonneg_left
        (hle (σ i) (σ j) (σ.injective.ne hij.ne) b hb) hρ.le
      have h2 : ‖ρ * a (σ i) b - ρ * a (σ j) b‖ = ρ * ‖a (σ i) b - a (σ j) b‖ := by
        rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      calc D i ≤ K * ‖ρ * a (σ i) b‖ := (hDe i).1
        _ = K / c * (ρ * (c * ‖a (σ i) b‖)) := by
            rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
            field_simp
        _ ≤ max K (K / c) * (1 + ‖ρ * a (σ i) b - ρ * a (σ j) b‖) :=
            mul_le_mul (le_max_right _ _) (by linarith) (by positivity)
              (hKc.trans (le_max_right _ _))
  have hQ (z : ℂ) : ∏ i, (1 + ‖z - ρ * a (σ i) b‖) = ∏ i, (1 + ‖z - ρ * a i b‖) :=
    Equiv.prod_comp σ fun i => 1 + ‖z - ρ * a i b‖
  simp only [hQ] at h1 h2
  have hL' (z : ℂ) : 1 ≤ L * (Real.exp (potential κ (sheetPolynomial ρ a b) z) *
      ∏ i, (1 + ‖z - ρ * a i b‖)) ∧ Real.exp (potential κ (sheetPolynomial ρ a b) z) *
      ∏ i, (1 + ‖z - ρ * a i b‖) ≤ L := hL (fun i => ρ * a i b) z
  have hL0 : 0 < L := pos_of_mul_pos_left (one_pos.trans_le (hL' 0).1) (by positivity)
  refine ⟨fun k z => ?_, fun R hR hR1 k => ?_⟩
  · calc _ = ‖z‖ ^ (m - 1 - k) * (∏ i ∈ Iio k, (1 + D i)) *
          Real.exp (potential κ (sheetPolynomial ρ a b) z) := by ring
      _ ≤ M * (∏ i, (1 + ‖z - ρ * a i b‖)) * Real.exp (potential κ (sheetPolynomial ρ a b) z) :=
          mul_le_mul_of_nonneg_right (h1 k z) (Real.exp_pos _).le
      _ = M * (Real.exp (potential κ (sheetPolynomial ρ a b) z) *
            ∏ i, (1 + ‖z - ρ * a i b‖)) := by ring
      _ ≤ |M| * L := mul_le_mul (le_abs_self M) (hL' z).2 (by positivity) (abs_nonneg M)
  · have h3 := h2 (C (L : ℂ)⁻¹ * R)
        ((degree_C_mul (by simpa using hL0.ne')).trans_lt hR) (fun z => by
      have h3 := (mul_le_mul_of_nonneg_left (hL' z).1 (norm_nonneg (R.eval z))).trans_eq
        (by ring : _ = ‖R.eval z‖ * Real.exp (potential κ (sheetPolynomial ρ a b) z) *
          (L * ∏ i, (1 + ‖z - ρ * a i b‖)))
      rw [eval_mul, eval_C, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hL0.le,
        inv_mul_le_iff₀ hL0]
      rw [mul_one] at h3
      exact h3.trans (mul_le_of_le_one_left (by positivity) (hR1 z))) k
    rw [coeff_C_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hL0.le,
      inv_mul_le_iff₀ hL0] at h3
    have h4 : 0 ≤ L * ∏ i ∈ Iio k, (1 + D i) :=
      mul_nonneg hL0.le (prod_nonneg fun i _ => by linarith [hD0 i])
    linarith [mul_le_mul_of_nonneg_right (le_abs_self M) h4]

/-- **The weights of the coefficients.** On an end with many sheets the coefficients of a small
polynomial are bounded by products of exponential functions, and conversely. -/
theorem IsSheets.exists_weights (ha : IsSheets τ φ S a) (hκ : 0 < κ) (hτ : 0 < τ)
    (hφ : Irrational (φ / (2 * π))) : ∃ (T : Fin m → Finset (Fin m)) (μ : Fin m → ℝ) (M S' : ℝ),
      S ≤ S' ∧ (∀ k, ∀ i ∈ T k, 0 < μ i) ∧
      (∀ k : Fin m, ∀ A ⊆ T k, ∀ N : ℤ, τ * ∑ i ∈ A, μ i ≠ (k + 1) * φ + 2 * π * N) ∧
      ∀ (ρ : ℝ) (b : ℂ), 0 < ρ → S' < b.re →
        (∀ (k : Fin m) (z : ℂ), (∏ i ∈ T k, (1 + ρ * Real.exp (-(μ i * b.re)))) *
          (‖z‖ ^ (m - 1 - k) * Real.exp (potential κ (sheetPolynomial ρ a b) z)) ≤ M) ∧
        ∀ R : ℂ[X], R.degree < m →
          (∀ z, ‖R.eval z‖ * Real.exp (potential κ (sheetPolynomial ρ a b) z) ≤ 1) → ∀ k : Fin m,
            ‖R.coeff (m - 1 - k)‖ ≤ M * ∏ i ∈ T k, (1 + ρ * Real.exp (-(μ i * b.re))) := by
  classical
  obtain ⟨Z, μ, K, S', hS0, hS, hK, hZ, h⟩ := ha.exists_exponents hτ
  obtain ⟨M, hM⟩ := ha.exists_coeff_le hκ hK
  -- the zero sheets come last
  obtain ⟨B, hB⟩ := (univ.image μ).exists_le
  set f : Fin m → ℝ := fun i => if i ∈ Z then μ i else B + 1
  set σ := Tuple.sort f
  have hσ : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hr : ∀ i, ∃ r : ℚ, i ∈ Z → τ * μ i = φ + 2 * π * r := fun i => by
    by_cases hi : i ∈ Z
    · obtain ⟨p, q, hq, hpq⟩ := (h i hi).2.1
      refine ⟨p / q, fun _ => ?_⟩
      push_cast
      field_simp
      linarith
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using hr
  refine ⟨fun k => (Iio k).filter fun i => σ i ∈ Z, fun i => μ (σ i), M, S', hS,
    fun k i hi => (h _ (mem_filter.1 hi).2).1, fun k A hA N hN => ?_, fun ρ b hρ hb => ?_⟩
  · have hc : A.card ≤ (k : ℕ) :=
      (card_le_card (hA.trans (filter_subset _ _))).trans_eq (Fin.card_Iio k)
    have h1 : τ * ∑ i ∈ A, μ (σ i) = A.card * φ + 2 * π * (∑ i ∈ A, r (σ i) : ℚ) := by
      push_cast
      rw [mul_sum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => hr _ (mem_filter.1 (hA hi)).2
    refine hφ ⟨((∑ i ∈ A, r (σ i)) - N) / (k + 1 - A.card), ?_⟩
    have h2 : (k + 1 - A.card : ℝ) ≠ 0 := by
      have : (A.card : ℝ) ≤ k := mod_cast hc
      linarith
    push_cast at h1 ⊢
    field_simp
    linarith
  · set D : Fin m → ℝ := fun i => if σ i ∈ Z then ρ * Real.exp (-(μ (σ i) * b.re)) else 0 with hD
    have hW (k : Fin m) : ∏ i ∈ (Iio k).filter fun i => σ i ∈ Z,
        (1 + ρ * Real.exp (-(μ (σ i) * b.re))) = ∏ i ∈ Iio k, (1 + D i) := by
      rw [prod_filter]
      refine prod_congr rfl fun i _ => ?_
      simp only [hD]
      split_ifs <;> simp
    have hD0 (i : Fin m) : 0 ≤ D i := by
      simp only [hD]
      split_ifs <;> positivity
    have hDa : Antitone D := fun i j hij => by
      by_cases hj : σ j ∈ Z
      · have h1 : f (σ i) ≤ μ (σ j) := (hσ hij).trans_eq (if_pos hj)
        have hi : σ i ∈ Z := by
          by_contra hi
          have h2 : f (σ i) = B + 1 := if_neg hi
          linarith [hB _ (mem_image_of_mem μ (mem_univ (σ j)))]
        rw [show f (σ i) = μ (σ i) from if_pos hi] at h1
        simp only [hD, hi, hj, if_true]
        gcongr
        exact hS0.trans hb.le
      · exact (if_neg hj).trans_le (hD0 i)
    have hDe (i : Fin m) : D i ≤ K * ‖ρ * a (σ i) b‖ ∧ ‖ρ * a (σ i) b‖ ≤ K * D i := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      by_cases hi : σ i ∈ Z
      · obtain ⟨h1, h2⟩ := (h _ hi).2.2 b hb
        rw [show D i = ρ * Real.exp (-(μ (σ i) * b.re)) from if_pos hi]
        constructor
        · linarith [mul_le_mul_of_nonneg_left h1 hρ.le]
        · linarith [mul_le_mul_of_nonneg_left h2 hρ.le]
      · simp [hD, hi, hZ _ hi b hb]
    simp only [hW]
    exact hM ρ b σ D hρ (hS.trans_lt hb) hDa hD0 hDe

end SeibergWitten.VortexEnd
