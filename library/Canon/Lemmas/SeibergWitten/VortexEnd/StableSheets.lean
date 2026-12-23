/-
Sheets that wind as often as possible are stable.
-/
import Canon.Lemmas.Analysis.HalfCylinder
import Canon.Lemmas.Analysis.MonicRoots.Displacement
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetCoefficients

/-!
# Stable sheets

The coefficients of a nearly holomorphic polynomial over a half-cylinder turn with the fibres, so
their distances from those of the polynomial of some sheets decay with the least possible rate.  For
the sheets of a curve of index one the roots of the polynomial stay near the sheets.

## Main results

* `SeibergWitten.VortexEnd.IsNearlyHolomorphic.exists_norm_coeff_sub_le`: the decay.
* `SeibergWitten.VortexEnd.IsSheets.exists_prod_X_sub_C_eq_of_lt`: the roots.
-/

open Complex Polynomial StableMappingClass.Moduli

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- There is a least positive rate. -/
theorem exists_least_rate (hτ : 0 < τ) (θ : ℝ) : ∃ μ : ℝ, 0 < μ ∧
    exp (μ * τ * I) = exp (θ * I) ∧
      ∀ ν : ℝ, 0 < ν → exp (ν * τ * I) = exp (θ * I) → μ ≤ ν := by
  have hπ := Real.two_pi_pos
  have h0 (n : ℤ) : 0 < θ + 2 * Real.pi * n ↔ ⌊-θ / (2 * Real.pi)⌋ + 1 ≤ n := by
    rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hπ, neg_lt_iff_pos_add, mul_comm (n : ℝ),
      add_comm]
  refine ⟨(θ + 2 * Real.pi * (⌊-θ / (2 * Real.pi)⌋ + 1 : ℤ)) / τ, div_pos ((h0 _).2 le_rfl) hτ,
    exp_eq_exp_iff_exists_int.2 ⟨⌊-θ / (2 * Real.pi)⌋ + 1, ?_⟩, fun ν hν h => ?_⟩
  · rw [← ofReal_mul, div_mul_cancel₀ _ hτ.ne']
    push_cast
    ring
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 : ν * τ = θ + 2 * Real.pi * n := by
      have := congrArg im hn
      simpa [mul_comm, mul_left_comm] using this
    have h2 : ((⌊-θ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ n :=
      Int.cast_le.2 ((h0 n).1 (h1 ▸ mul_pos hν hτ))
    rw [div_le_iff₀ hτ, h1]
    gcongr

/-- The differences of the coefficients of two polynomials decay with the least possible rate. -/
theorem IsNearlyHolomorphic.exists_norm_coeff_sub_le (hτ : 0 < τ) {P : ℂ → ℂ[X]}
    (hP : IsNearlyHolomorphic τ φ S 0 m P) {k : ℕ} (hkm : k ≤ m) (hφ : exp (k * φ * I) ≠ 1) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ exp (μ * τ * I) = exp (k * φ * I) ∧ ∀ (Q : ℂ → ℂ[X]) (δ η : ℝ),
      0 ≤ δ → 0 ≤ η → IsNearlyHolomorphic τ φ S η m Q →
      (∀ b : ℂ, S < b.re → b.re < S + 1 → ‖(Q b).coeff (m - k) - (P b).coeff (m - k)‖ ≤ δ) →
      ∀ b : ℂ, S < b.re → ‖(Q b).coeff (m - k) - (P b).coeff (m - k)‖ ≤
        C * (δ * Real.exp (-(μ * (b.re - S))) + η) := by
  have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have hk : ((k * φ : ℝ) : ℂ) = k * φ := by push_cast; rfl
  obtain ⟨μ, hμ, hμe, hle⟩ := exists_least_rate hτ (k * φ)
  rw [hk] at hμe hle
  obtain ⟨C, hC⟩ := exists_norm_le_exp hτ (φ := k * φ) (by rwa [hk]) hμ (by rwa [hk])
  have hturn {Q : ℂ → ℂ[X]} {η : ℝ} (hQ : IsNearlyHolomorphic τ φ S η m Q) (b : ℂ) (hb : S < b.re) :
      (Q (b + τ * I)).coeff (m - k) = exp (-((k * φ : ℝ) * I)) * (Q b).coeff (m - k) := by
    refine mul_right_cancel₀ (exp_ne_zero (m * φ * I)) ((hQ.coeff_add _ b hb).trans ?_)
    rw [mul_right_comm (exp _), ← exp_add, hk, Nat.cast_sub hkm]
    ring_nf
  refine ⟨|C|, μ, abs_nonneg _, hμ, hμe, fun Q δ η hδ hη hQ h b hb => ?_⟩
  refine (hC S δ η (fun b => (Q b).coeff (m - k) - (P b).coeff (m - k))
    ((hQ.contDiffOn _).sub (hP.contDiffOn _)) (fun b hb => ?_) (fun b hb => ?_) ?_ h b hb).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · rw [hturn hQ b hb, hturn hP b hb, mul_sub]
  · have h1 := ((hQ.contDiffOn (m - k)).differentiableOn one_ne_zero).differentiableAt
      (ho.mem_nhds hb)
    have h2 := ((hP.contDiffOn (m - k)).differentiableOn one_ne_zero).differentiableAt
      (ho.mem_nhds hb)
    have h3 : wirtingerBar (fun b => (Q b).coeff (m - k) - (P b).coeff (m - k)) b =
        wirtingerBar (fun b => (Q b).coeff (m - k)) b -
          wirtingerBar (fun b => (P b).coeff (m - k)) b := by
      rw [wirtingerBar, fderiv_fun_sub h1 h2, wirtingerBar, wirtingerBar]
      simp only [sub_apply]
      ring
    rw [h3, norm_le_zero_iff.1 (hP.norm_wirtingerBar_le _ b hb), sub_zero]
    exact hQ.norm_wirtingerBar_le _ b hb
  · obtain ⟨B, hB⟩ := hQ.exists_norm_le (m - k)
    obtain ⟨B', hB'⟩ := hP.exists_norm_le (m - k)
    exact ⟨B + B', fun b hb => norm_sub_le_of_le (hB b hb) (hB' b hb)⟩

/-- A coefficient of nearly holomorphic polynomials which are near those of the sheets where the
half-cylinder begins. -/
private theorem exists_norm_coeff_sub_le_prod {l : ℕ} {S' : ℝ} (hτ : 0 < τ) (ha : IsSheets τ φ S a)
    (hφ : ∀ k : ℕ, 0 < k → exp (k * φ * I) ≠ 1)
    (hμ : ∀ k < l, ∀ μ : ℝ, 0 < μ → exp (μ * τ * I) = exp ((k + 1) * φ * I) →
      ∃ J : Finset (Fin m), J.card = k ∧ ∃ c > 0, ∀ b : ℂ, S < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖)
    (hS : S < S') {j : ℕ} (hj : j < m) : ∃ K, 1 ≤ K ∧ ∀ (Q : ℂ → ℂ[X]) (δ η : ℝ), 0 ≤ δ → 0 ≤ η →
      IsNearlyHolomorphic τ φ S' η m Q →
      (j < m - l → ∀ b : ℂ, S' < b.re → ‖(Q b).coeff j - (sheetPolynomial 1 a b).coeff j‖ ≤ η) →
      (∀ b : ℂ, S' < b.re → b.re < S' + 1 →
        ‖(Q b).coeff j - (sheetPolynomial 1 a b).coeff j‖ ≤ δ) → ∀ b : ℂ, S' < b.re →
          ∃ J : Finset (Fin m), J.card + j + 1 = m ∧
            ‖(Q b).coeff j - (sheetPolynomial 1 a b).coeff j‖ ≤
              K * (δ * ∏ i ∈ J, ‖a i b‖ + η) := by
  by_cases hjl : j < m - l
  · obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (n := m - 1 - j) (by simp; omega)
    refine ⟨1, le_rfl, fun Q δ η hδ _ _ h _ b hb => ⟨J, by omega, ?_⟩⟩
    rw [one_mul]
    exact (h hjl b hb).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨k, hk⟩ : ∃ k, j + k + 1 = m := ⟨m - 1 - j, by omega⟩
  have hP := ha.isNearlyHolomorphic hτ hS
  obtain ⟨C, μ, hC, hμ0, hμe, h⟩ := hP.exists_norm_coeff_sub_le hτ (k := k + 1) (by omega)
    (hφ (k + 1) (Nat.succ_pos k))
  obtain ⟨J, hJ, c, hc, hJc⟩ := hμ k (by omega) μ hμ0 (by simpa using hμe)
  refine ⟨max 1 (C * (1 + Real.exp (μ * S') / c)), le_max_left _ _,
    fun Q δ η hδ hη hQ _ h' b hb => ⟨J, by omega, ?_⟩⟩
  obtain rfl : m - (k + 1) = j := by omega
  refine (h Q δ η hδ hη hQ h' b hb).trans ?_
  have h1 : Real.exp (-(μ * (b.re - S'))) ≤ Real.exp (μ * S') / c * ∏ i ∈ J, ‖a i b‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hJc b (hS.trans hb))
      (Real.exp_pos _).le)
    rw [mul_left_comm, ← Real.exp_add, mul_comm]
    ring_nf
  have h2 : 0 ≤ ∏ i ∈ J, ‖a i b‖ := by positivity
  have h3 : 0 ≤ Real.exp (μ * S') / c := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith [mul_le_mul_of_nonneg_left h1 hδ, mul_nonneg hδ h2, mul_nonneg h3 hη]

/-- **Sheets of curves of index one** are stable: polynomials that are near theirs where the end
begins have roots near them everywhere. -/
theorem IsSheets.exists_prod_X_sub_C_eq_of_lt {l : ℕ} {S' : ℝ} (hτ : 0 < τ)
    (ha : IsSheets τ φ S a) (hφ : ∀ k : ℕ, 0 < k → exp (k * φ * I) ≠ 1)
    (hμ : ∀ k < l, ∀ μ : ℝ, 0 < μ → exp (μ * τ * I) = exp ((k + 1) * φ * I) →
      ∃ J : Finset (Fin m), J.card = k ∧ ∃ c > 0, ∀ b : ℂ, S < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖)
    (hS : S < S') : ∃ K, 0 < K ∧ ∀ (Q : ℂ → ℂ[X]) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → K * η ≤ 1 →
      IsNearlyHolomorphic τ φ S' η m Q →
      (∀ j < m - l, ∀ b : ℂ, S' < b.re → ‖(Q b).coeff j - (sheetPolynomial 1 a b).coeff j‖ ≤ η) →
      (∀ j, ∀ b : ℂ, S' < b.re → b.re < S' + 1 →
        ‖(Q b).coeff j - (sheetPolynomial 1 a b).coeff j‖ ≤ δ) →
      ∀ b : ℂ, S' < b.re → ∃ y : Fin m → ℂ, Q b = ∏ i, (X - C (y i)) ∧
        ∀ i, ‖y i - a i b‖ ≤ K * (δ + η ^ (1 / (m : ℝ))) := by
  obtain ⟨R, hR⟩ := ha.exists_norm_le_const hτ hS
  obtain ⟨c, hc, hac⟩ := ha.exists_le
  obtain ⟨L, hL, hroots⟩ := MonicRoots.exists_prod_X_sub_C_eq_of_lt m hc R
  choose D hD1 hD using fun j : Fin m => exists_norm_coeff_sub_le_prod hτ ha hφ hμ hS j.2
  have hDM (j : Fin m) : D j ≤ 1 + ∑ i, D i := (Finset.single_le_sum (f := D)
    (fun i _ => zero_le_one.trans (hD1 i)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hM : 1 ≤ 1 + ∑ i, D i :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hD1 i))
  set M := 1 + ∑ i, D i
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  refine ⟨(L + 1) * M, by positivity, fun Q δ η hδ hη hKη hQ h h' b hb => ?_⟩
  have hP : sheetPolynomial 1 a b = ∏ i, (X - C (a i b)) := by simp [sheetPolynomial]
  have h0 : M * η ≤ 1 := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM0.le
    (le_add_of_nonneg_left hL.le)) hη).trans hKη
  obtain ⟨y, hy, hya⟩ := hroots (fun i => a i b) (Q b) (M * δ) (M * η) (fun i => hR i b hb)
    (fun i j hij => hac i j hij b (hS.trans hb)) (hQ.monic b hb).1 (hQ.monic b hb).2 (by positivity)
    (by positivity) h0 fun k hk => by
      obtain ⟨J, hJ, h1⟩ := hD ⟨k, hk⟩ Q δ η hδ hη hQ (h k) (h' k) b hb
      refine ⟨J, hJ, ?_⟩
      rw [← hP, mul_assoc, ← mul_add]
      exact h1.trans (mul_le_mul_of_nonneg_right (hDM _) (by positivity))
  refine ⟨y, hy, fun i => (hya i).trans ?_⟩
  have h1 : (M * η) ^ (1 / (m : ℝ)) ≤ M * η ^ (1 / (m : ℝ)) := by
    rw [Real.mul_rpow hM0.le hη]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le hM ?_).trans_eq (Real.rpow_one M)
    rw [one_div]
    exact Nat.cast_inv_le_one m
  calc L * (M * δ + (M * η) ^ (1 / (m : ℝ))) ≤ (L + 1) * (M * δ + M * η ^ (1 / (m : ℝ))) := by
        gcongr
        linarith
    _ = _ := by ring

end SeibergWitten.VortexEnd
