/-
Real Fourier series of functions with support in a given compact set.
-/
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.TrigSeries
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Series of functions supported in a compact set

For a compact set in a finite-dimensional space there are countably many smooth functions, bounded
by one, in which each smooth function supported in the set has there an absolutely convergent
series; its coefficients are multiples of integrals.

## Main results

* `StatementNotions.BVBFV.exists_trigSeries`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set EllipticTorus
open scoped ContDiff

noncomputable section

namespace StatementNotions.BVBFV

/-- **Series of functions supported in a compact set**, in functions bounded by one. -/
theorem exists_trigSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hn : finrank ℝ E = n)
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K) :
    ∃ (t : (Fin n → ℤ) × Bool → E → ℝ) (κ : ℝ), (∀ e, ContDiff ℝ ∞ (t e)) ∧
      (∀ e x, |t e x| ≤ 1) ∧ ∀ f : E → ℝ, ContDiff ℝ ∞ f → (∀ x ∉ K, f x = 0) →
        (Summable fun e => |κ * ∫ x, t e x * f x ∂μ|) ∧
          ∀ x ∈ K, HasSum (fun e => (κ * ∫ y, t e y * f y ∂μ) * t e x) (f x) := by
  let L : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  obtain ⟨r, hr⟩ := (hK.image L.continuous).isBounded.exists_norm_le
  set R : ℝ := max r 0 + 1
  have hR : 0 < R := by positivity
  let v : Fin n → ℝ := fun _ => 1 / 2
  let A : E → Fin n → ℝ := fun x => (2 * R)⁻¹ • L x + v
  let B : (Fin n → ℝ) → E := fun y => L.symm ((2 * R) • (y - v))
  have h2R : 2 * R ≠ 0 := by positivity
  have hBA : ∀ x, B (A x) = x := fun x => by
    simp only [A, B, add_sub_cancel_right, smul_inv_smul₀ h2R, L.symm_apply_apply]
  have hAB : ∀ y, A (B y) = y := fun y => by
    simp only [A, B, L.apply_symm_apply, inv_smul_smul₀ h2R, sub_add_cancel]
  have hA : ContDiff ℝ ∞ A := (L.contDiff.const_smul _).add contDiff_const
  have hB : ContDiff ℝ ∞ B := L.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hAK : ∀ x ∈ K, A x ∈ openCube (Fin n) := fun x hx i _ => by
    have h1 := (norm_le_pi_norm (L x) i).trans (hr _ ⟨x, hx, rfl⟩)
    have h2 : |L x i| < R := (Real.norm_eq_abs _).symm.trans_lt
      (h1.trans_lt ((le_max_left r 0).trans_lt (lt_add_one _)))
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    have h5 : A x i = (L x i + R) / (2 * R) := by
      simp only [A, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [h5]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  -- the measure in the new coordinates
  obtain ⟨c, hc, hκ⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ h : (Fin n → ℝ) → ℝ,
      ∫ x, h (A x) ∂μ = c * ∫ y, h y := by
    have h1 := Measure.isAddLeftInvariant_eq_smul (μ.map L) volume
    have h2 := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map L) volume
    set c := Measure.addHaarScalarFactor (μ.map L) volume
    refine ⟨c * |((2 * R)⁻¹ ^ finrank ℝ (Fin n → ℝ))⁻¹|, by positivity, fun h => ?_⟩
    have h3 : ∫ x, h (A x) ∂μ = ∫ y, h ((2 * R)⁻¹ • y + v) ∂(μ.map L) :=
      (L.toHomeomorph.measurableEmbedding.integral_map fun y => h ((2 * R)⁻¹ • y + v)).symm
    rw [h3, h1, integral_smul_nnreal_measure,
      Measure.integral_comp_smul volume (fun y => h (y + v)), integral_add_right_eq_self, mul_assoc]
    rfl
  refine ⟨fun e x => trig e (A x), c⁻¹, fun e => (contDiff_trig e).comp hA, fun e x =>
    abs_trig_le e _, fun f hf h0 => ?_⟩
  have hg : ContDiff ℝ ∞ fun y => f (B y) := hf.comp hB
  have hsupp : tsupport (fun y => f (B y)) ⊆ openCube (Fin n) := by
    refine (closure_minimal (fun y hy => ?_) (hK.image hA.continuous).isClosed).trans
      (image_subset_iff.2 hAK)
    exact ⟨B y, by_contra fun h => hy (h0 _ h), hAB y⟩
  have hcoef : ∀ e, c⁻¹ * ∫ x, trig e (A x) * f x ∂μ = ∫ y, trig e y * f (B y) := fun e => by
    have h := hκ fun y => trig e y * f (B y)
    simp only [hBA] at h
    rw [h, inv_mul_cancel_left₀ hc]
  simp only [hcoef]
  refine ⟨summable_integral_trig_mul hsupp hg, fun x hx => ?_⟩
  have h := hasSum_trig hsupp hg (hAK x hx)
  rwa [hBA] at h

end StatementNotions.BVBFV
