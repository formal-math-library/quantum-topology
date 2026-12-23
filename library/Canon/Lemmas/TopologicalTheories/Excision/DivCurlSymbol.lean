/-
The gain of one derivative by the divergence with the self-dual curl.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DivCurl
import Canon.Lemmas.Analysis.EllipticTorus.CubeNorm
import Mathlib.Algebra.Order.Chebyshev

/-!
# The operator `divCurl` on Fourier coefficients

The Fourier coefficients of a periodic quadruple off zero are bounded by those of its image, with a
gain of one power of the weight.

## Main results

* `EllipticTorus.weight_mul_norm_coeff_le`: the bound at one point.
* `EllipticTorus.sobNorm_coeff_le_divCurl`: the bound of the Sobolev norms.
-/

open scoped ContDiff ENNReal
open Set MeasureTheory

noncomputable section

namespace EllipticTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficients of a derivative along a coordinate. -/
private theorem coeff_partialAlong {f : (Fin 4 → ℝ) → E} (hf : IsPeriodic f) (hd : ContDiff ℝ 1 f)
    (i : Fin 4) (n : Fin 4 → ℤ) :
    coeff (partialAlong i f) n = (2 * Real.pi * Complex.I * (n i : ℂ)) • coeff f n := by
  have h : ∑ j, (n j : ℂ) * ((Pi.single i 1 : Fin 4 → ℝ) j : ℂ) = n i := by
    rw [Finset.sum_eq_single i (by simp +contextual) (by simp)]
    simp
  rw [← h]
  exact coeff_fderiv_apply hf hd _ n

/-- The algebra of the symbol. -/
private theorem norm_sum_sq_mul_le (ξ : Fin 4 → ℂ) (v b : Fin 4 → E)
    (b0 : b 0 = ξ 0 • v 0 + ξ 1 • v 1 + ξ 2 • v 2 + ξ 3 • v 3)
    (b1 : b 1 = ξ 0 • v 1 - ξ 1 • v 0 + ξ 2 • v 3 - ξ 3 • v 2)
    (b2 : b 2 = ξ 0 • v 2 - ξ 2 • v 0 + ξ 3 • v 1 - ξ 1 • v 3)
    (b3 : b 3 = ξ 0 • v 3 - ξ 3 • v 0 + ξ 1 • v 2 - ξ 2 • v 1) {A : ℝ} (hA : ∀ i, ‖ξ i‖ ≤ A)
    (k : Fin 4) : ‖∑ i, ξ i ^ 2‖ * ‖v k‖ ≤ A * ∑ j, ‖b j‖ := by
  have h (s : Fin 4 → ℂ) (hs : ∀ j, ‖s j‖ ≤ A) (e : (∑ i, ξ i ^ 2) • v k = ∑ j, s j • b j) :
      ‖∑ i, ξ i ^ 2‖ * ‖v k‖ ≤ A * ∑ j, ‖b j‖ := by
    rw [← norm_smul, e, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hs j) (norm_nonneg _)
  have h0 := hA 0
  have h1 := hA 1
  have h2 := hA 2
  have h3 := hA 3
  fin_cases k
  · refine h ![ξ 0, -ξ 1, -ξ 2, -ξ 3] (fun j => by fin_cases j <;> simpa) ?_
    simp only [Fin.sum_univ_four, b0, b1, b2, b3]
    simp
    module
  · refine h ![ξ 1, ξ 0, ξ 3, -ξ 2] (fun j => by fin_cases j <;> simpa) ?_
    simp only [Fin.sum_univ_four, b0, b1, b2, b3]
    simp
    module
  · refine h ![ξ 2, -ξ 3, ξ 0, ξ 1] (fun j => by fin_cases j <;> simpa) ?_
    simp only [Fin.sum_univ_four, b0, b1, b2, b3]
    simp
    module
  · refine h ![ξ 3, ξ 2, -ξ 1, ξ 0] (fun j => by fin_cases j <;> simpa) ?_
    simp only [Fin.sum_univ_four, b0, b1, b2, b3]
    simp
    module

/-- The coefficients off zero of a periodic quadruple gain one power over those of its image. -/
theorem weight_mul_norm_coeff_le {F : Fin 4 → (Fin 4 → ℝ) → E} (hF : ∀ k, IsPeriodic (F k))
    (hd : ∀ k, ContDiff ℝ 1 (F k)) {n : Fin 4 → ℤ} (hn : n ≠ 0) (k : Fin 4) :
    weight n * ‖coeff (F k) n‖ ≤ 2 * ∑ j, ‖coeff (divCurl F j) n‖ := by
  let ξ (i : Fin 4) : ℂ := 2 * Real.pi * Complex.I * (n i : ℂ)
  have hi (i j : Fin 4) : IntegrableOn (partialAlong i (F j)) (unitCube (Fin 4)) :=
    integrableOn_unitCube (((hd j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hc (i j : Fin 4) : coeff (partialAlong i (F j)) n = ξ i • coeff (F j) n :=
    coeff_partialAlong (hF j) (hd j) i n
  have hs (i j i' j' p q p' q' : Fin 4) :
      coeff (partialAlong i (F j) - partialAlong i' (F j') + partialAlong p (F q) -
        partialAlong p' (F q')) n = ξ i • coeff (F j) n - ξ i' • coeff (F j') n +
          ξ p • coeff (F q) n - ξ p' • coeff (F q') n := by
    rw [coeff_sub (((hi _ _).sub (hi _ _)).add (hi _ _)) (hi _ _),
      coeff_add ((hi _ _).sub (hi _ _)) (hi _ _), coeff_sub (hi _ _) (hi _ _)]
    simp only [Pi.add_apply, Pi.sub_apply, hc]
  set A : ℝ := ∑ i, |(n i : ℝ)| with hA
  have h1 (i : Fin 4) : |(n i : ℝ)| ≤ A :=
    Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := norm_sum_sq_mul_le ξ (fun j => coeff (F j) n) (fun j => coeff (divCurl F j) n) (by
    show coeff (partialAlong 0 (F 0) + partialAlong 1 (F 1) + partialAlong 2 (F 2) +
      partialAlong 3 (F 3)) n = _
    rw [coeff_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _),
      coeff_add ((hi _ _).add (hi _ _)) (hi _ _), coeff_add (hi _ _) (hi _ _)]
    simp only [Pi.add_apply, hc]) (hs 0 1 1 0 2 3 3 2) (hs 0 2 2 0 3 1 1 3) (hs 0 3 3 0 1 2 2 1)
    (A := 2 * Real.pi * A) (fun i => by
      have : ‖ξ i‖ = 2 * Real.pi * |(n i : ℝ)| := by simp [ξ, abs_of_pos Real.pi_pos]
      rw [this]
      gcongr
      exact h1 i) k
  have h3 : A ^ 2 ≤ 4 * ∑ i, (n i : ℝ) ^ 2 := by
    simpa [A] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(n i : ℝ)|)
  have h4 : 1 ≤ A := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    exact (mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(n i : ℝ)|).trans (h1 i)
  have h5 : ‖∑ i, ξ i ^ 2‖ = 4 * Real.pi ^ 2 * ∑ i, (n i : ℝ) ^ 2 := by
    rw [show ∑ i, ξ i ^ 2 = laplaceFactor n from rfl, laplaceFactor_eq, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by positivity)]
  rw [h5] at h2
  set B := ∑ j, ‖coeff (divCurl F j) n‖
  set c := ‖coeff (F k) n‖
  have hc0 : 0 ≤ c := norm_nonneg _
  have h6 : Real.pi * A * (Real.pi * A * c) ≤ Real.pi * A * (2 * B) := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Real.pi ^ 2 * c)
    nlinarith
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  have h8 : 2 * (A * c) ≤ Real.pi * A * c := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right Real.two_le_pi (by positivity)
  have h9 : weight n * c ≤ 2 * A * c := by
    gcongr
    rw [weight]
    linarith
  linarith

/-- A periodic quadruple of mean zero gains one derivative over its image, up to constants. -/
theorem sobNorm_coeff_le_divCurl [CompleteSpace E] {F g : Fin 4 → (Fin 4 → ℝ) → E}
    (hF : ∀ k, IsPeriodic (F k)) (hd : ∀ k, ContDiff ℝ 1 (F k)) (h0 : ∀ k, coeff (F k) 0 = 0)
    (hg : ∀ k, Continuous (g k)) {m : Fin 4 → E} (h : ∀ k x, divCurl F k x = g k x - m k) (s : ℤ)
    (k : Fin 4) : sobNorm (s + 1) (coeff (F k)) ≤ 2 * ∑ j, sobNorm s (coeff (g j)) := by
  have hn (j : Fin 4) (n : Fin 4 → ℤ) (hn : n ≠ 0) :
      coeff (divCurl F j) n = coeff (g j) n := by
    rw [show divCurl F j = g j - fun _ => m j from funext (h j),
      coeff_sub (integrableOn_unitCube (hg j)) (integrableOn_unitCube continuous_const)]
    simp [coeff_const, hn]
  have h1 : sobNorm (s + 1) (coeff (F k)) ≤
      2 * sobNorm s (∑ j, fun n => ‖coeff (g j) n‖ : (Fin 4 → ℤ) → ℝ) := by
    refine sobNorm_le_of_le 2 fun n => ?_
    by_cases hz : n = 0
    · simp [hz, h0]
    · have h2 := weight_mul_norm_coeff_le hF hd hz k
      have h3 := weight_pos n
      simp only [hn _ n hz] at h2
      rw [Finset.sum_apply, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [zpow_add_one₀ h3.ne', mul_assoc, mul_left_comm 2]
      gcongr
  refine h1.trans ?_
  gcongr
  refine (sobNorm_sum_le _ _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  simp [sobNorm]

end EllipticTorus
