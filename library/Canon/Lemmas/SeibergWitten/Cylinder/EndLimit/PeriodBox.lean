/-
Square means over periods of a neck in oblique coordinates.
-/
import Canon.Lemmas.Analysis.SquareMeanCauchy
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayGap
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.PhaseField
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Periods of a neck

A linear equivalence `A` carries the unit box of an interval to a period of a neck.  Square means
there are those of the composition with `A` times the determinant; the square of the energy
bounds that of the values and of the differential; products with a fixed smooth function keep
convergence in square mean of a function and of its differential; periodicity under the images
of two unit vectors is periodicity under their lattice.

## Main results

* `SeibergWitten.Cylinder.squareMeanCauchy_image`: convergence on a period.
* `SeibergWitten.Cylinder.squareMeanCauchy_fderiv_bilin`: the products.
-/

open scoped ContDiff Quaternion Topology
open Set Filter Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The integral over the image of a set. -/
theorem setIntegral_linearImage (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {S : Set (Fin 3 → ℝ)}
    (hS : MeasurableSet S) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ y in A '' S, g y =
      |LinearMap.det (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| * ∫ y in S, g (A y) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => A.hasFDerivAt.hasFDerivWithinAt) A.injective.injOn]
  simp only [smul_eq_mul]
  exact integral_const_mul _ _

/-- **Convergence on a period** from that of the compositions with the equivalence. -/
theorem squareMeanCauchy_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {a b : ℝ} {f : ℕ → (Fin 3 → ℝ) → V}
    (hc : ∀ n, ContinuousOn (f n) (A '' neckBox a b))
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∫ y in neckBox a b, ‖f n (A y) - f k (A y)‖ ^ 2 ≤ ε) :
    SquareMeanCauchy (volume.restrict (A '' neckBox a b)) f := by
  refine ⟨fun n => (memLp_restrict_of_continuousOn (isCompact_Icc.image A.continuous) (hc n)).1,
    fun ε hε => ?_⟩
  set d := |LinearMap.det (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))|
  obtain ⟨N, hN⟩ := h (ε / (d + 1)) (by positivity)
  refine ⟨N, fun n hn k hk => ?_⟩
  rw [setIntegral_linearImage A (S := neckBox a b) measurableSet_Icc]
  refine (mul_le_mul_of_nonneg_left (hN n hn k hk) (abs_nonneg _)).trans ?_
  rw [mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The square of the energy bounds the squares of the value and of the differential. -/
theorem exists_norm_sq_le_energyDensity : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : (Fin 3 → ℝ) → C₇) y,
    ‖w y‖ ^ 2 ≤ C * energyDensity w y ∧ ‖fderiv ℝ w y‖ ^ 2 ≤ C * energyDensity w y := by
  refine ⟨3, by norm_num, fun w y => ?_⟩
  have h0 := norm_sq_le_pairing (w y)
  have hk := fun k => norm_sq_le_pairing (fderiv ℝ w y (Pi.single k 1))
  have hp := pairing_self_nonneg (w y)
  have hop : ‖fderiv ℝ w y‖ ≤ ∑ k, ‖fderiv ℝ w y (Pi.single k 1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun v => ?_
    rw [Finset.sum_mul]
    calc ‖fderiv ℝ w y v‖ = ‖∑ k, v k • fderiv ℝ w y (Pi.single k 1)‖ := by
          congr 1
          simp only [← map_smul, ← map_sum]
          congr 1
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
      _ ≤ ∑ k, ‖fderiv ℝ w y (Pi.single k 1)‖ * ‖v‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (norm_nonneg _))
  have hn : 0 ≤ ‖fderiv ℝ w y‖ := norm_nonneg (fderiv ℝ w y)
  have hsq := (pow_le_pow_left₀ hn hop 2).trans sq_sum_le_card_mul_sum_sq
  simp only [energyDensity, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    Fin.sum_univ_three] at hsq ⊢
  constructor <;> linarith [hk 0, hk 1, hk 2, sq_nonneg ‖fderiv ℝ w y (Pi.single 0 1)‖,
    sq_nonneg ‖fderiv ℝ w y (Pi.single 1 1)‖, sq_nonneg ‖fderiv ℝ w y (Pi.single 2 1)‖]

/-- **Products with a fixed function** of converging functions and their differentials converge
with their differentials. -/
theorem squareMeanCauchy_fderiv_bilin {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K O : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (B : U →L[ℝ] V →L[ℝ] W) {β : (Fin 3 → ℝ) → U} (hβ : ContDiffOn ℝ ∞ β O)
    {f : ℕ → (Fin 3 → ℝ) → V} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O)
    (h0 : SquareMeanCauchy (volume.restrict K) f)
    (h1 : SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ (f n)) :
    SquareMeanCauchy (volume.restrict K) (fun n y => B (β y) (f n y)) ∧
      SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ fun y => B (β y) (f n y) := by
  have hdβ : ContinuousOn (fderiv ℝ β) O := hβ.continuousOn_fderiv_of_isOpen hO (by simp)
  have hdf : ∀ n, ContinuousOn (fderiv ℝ (f n)) O := fun n =>
    (hf n).continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨S, hS⟩ := (memLp_restrict_of_continuousOn hK (hβ.continuousOn.mono hKO)).2
  obtain ⟨S', hS'⟩ := (memLp_restrict_of_continuousOn hK (hdβ.mono hKO)).2
  have hβ0 : SquareMeanCauchy (volume.restrict K) fun _ => β :=
    .const (memLp_restrict_of_continuousOn hK (hβ.continuousOn.mono hKO)).1
  have hβ1 : SquareMeanCauchy (volume.restrict K) fun _ => fderiv ℝ β :=
    .const (memLp_restrict_of_continuousOn hK (hdβ.mono hKO)).1
  have hfb := fun n =>
    (memLp_restrict_of_continuousOn hK ((hf n).continuousOn.mono hKO)).2
  have hfd := fun n => (memLp_restrict_of_continuousOn hK ((hdf n).mono hKO)).2
  refine ⟨hβ0.bilin h0 B (fun _ => hS) hfb, ?_⟩
  refine ((hβ0.bilin h1 (B.precompR (Fin 3 → ℝ)) (fun _ => hS) hfd).add
    (hβ1.bilin h0 (B.precompL (Fin 3 → ℝ)) (fun _ => hS') hfb)).congr fun n =>
    ae_restrict_of_forall_mem hK.measurableSet fun y hy => ?_
  exact (B.fderiv_of_bilinear ((hβ.differentiableOn (by simp)).differentiableAt
    (hO.mem_nhds (hKO hy))) (((hf n).differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hKO hy)))).symm

/-- A function with two periods has all periods of their lattice. -/
theorem apply_add_of_periods {W : Type*} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {f : (Fin 3 → ℝ) → W} (h : ∀ i : Fin 3, i ≠ 2 → ∀ y, f (y + A (Pi.single i 1)) = f y)
    (k : Fin 2 → ℤ) (y : Fin 3 → ℝ) :
    f (y + A ((k 0 : ℝ) • Pi.single 0 1 + (k 1 : ℝ) • Pi.single 1 1)) = f y := by
  have hp : ∀ i : Fin 3, i ≠ 2 → ∀ j : ℤ, Function.Periodic f (j • A (Pi.single i 1)) :=
    fun i hi j => Function.Periodic.zsmul (h i hi) j
  rw [map_add, map_smul, map_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← add_assoc,
    hp 1 (by decide) (k 1) _, hp 0 (by decide) (k 0) y]

end SeibergWitten.Cylinder

end
