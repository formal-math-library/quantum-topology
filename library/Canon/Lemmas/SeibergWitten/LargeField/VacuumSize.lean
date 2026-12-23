/-
The size of the curvature of the vacua of a field near its zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.LargeField.VacuumExcess

/-!
# The size of the curvature of vacua

Let `v` be a field without divergence. The curvature of its vacua is given by the derivatives of `v`
up to the second order. Near the zeros of `v` it is at most of the order of `|v|⁻²`.

## Main results

* `SeibergWitten.LargeField.IsVacuumAt.abs_starCurvature_le`: the curvature at a point.
* `SeibergWitten.LargeField.exists_norm_mul_dotProduct_self_le`: the bound.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The curvature of a vacuum, from bounds of the derivatives of the field. -/
theorem IsVacuumAt.abs_starCurvature_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : Y → Fin 3 → ℝ}
    {x : MonopoleFloer.Field Y} {y : Y} (hx : IsVacuumAt he u v x y) (hy : v y ≠ 0) {P Q R : ℝ}
    (hP : ‖fun k => frameCurl he (fun i => frameCurl he (fun i y => v y i) i) k y‖ ≤ P)
    (hQ : ∀ j, ‖vectorJet he v j y‖ ≤ Q)
    (hR : ∀ k, ‖leftCurvature (fun i j m => structureFunction he i j m y)
      (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k‖ ≤ R)
    (k : Fin 3) :
    |starCurvature he u x.1 y k| * (v y ⬝ᵥ v y) ≤
      P * √(v y ⬝ᵥ v y) + 18 * Q ^ 2 + 2 * R * (v y ⬝ᵥ v y) := by
  have h1 := hx.mul_dotProduct_starCurvature hdir hn hy (fun _ => Pi.single k 1) (B := fun j _ =>
    -(√(v y ⬝ᵥ v y))⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y))) fun j => rfl
  have h2 : 0 ≤ v y ⬝ᵥ v y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 := norm_imQ_eq (v y)
  have h4 : ‖imQ (Pi.single k (1 : ℝ))‖ = 1 := norm_imQ (by simp)
  have hs : 0 < √(v y ⬝ᵥ v y) := (sqrt_dotProduct_spec hy rfl).1
  have hs2 := Real.mul_self_sqrt h2
  set s := √(v y ⬝ᵥ v y)
  have hB (j : Fin 3) : ‖-s⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y))‖ ≤ s⁻¹ * Q := by
    rw [norm_smul, norm_mul, h3, norm_neg, norm_pow, norm_inv, Real.norm_of_nonneg hs.le]
    calc _ = s⁻¹ * ‖vectorJet he v j y‖ := by field_simp
      _ ≤ _ := by gcongr; exact hQ j
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  set B : Fin 3 → ℍ[ℝ] := fun j => -s⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y))
  set q := imQ (Pi.single k (1 : ℝ))
  have e1 : |∑ i, (Pi.single k 1 : Fin 3 → ℝ) i *
      frameCurl he (fun i => frameCurl he (fun i y => v y i) i) i y| ≤ P := by
    simpa [Pi.single_apply] using (norm_le_pi_norm (fun k => frameCurl he
      (fun i => frameCurl he (fun i y => v y i) i) k y) k).trans hP
  have e2 : |∑ j, ⟪(4 : ℝ) • (q * B j), vectorJet he v j y⟫| ≤ 3 * (4 * (s⁻¹ * Q) * Q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (4 * (s⁻¹ * Q) * Q) fun j _ => (abs_real_inner_le_norm _ _).trans ?_).trans (by simp))
    rw [norm_smul, norm_mul, h4, one_mul, Real.norm_of_nonneg zero_le_four]
    have := hB j
    have := hQ j
    gcongr
  have e3 : |⟪(2 : ℝ) • (∑ j, star (B j) * (q * B j) + ∑ i, (Pi.single k 1 : Fin 3 → ℝ) i •
      leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
        (fun i j => frameDeriv e i (spinCoeff he j) y) i), imQ (v y)⟫| ≤
      2 * (3 * (s⁻¹ * Q * (s⁻¹ * Q)) + R) * s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h3, norm_smul, Real.norm_of_nonneg zero_le_two]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (s⁻¹ * Q * (s⁻¹ * Q)) fun j _ => ?_).trans (by simp))) ?_)
    · rw [norm_mul, norm_star, norm_mul, h4, one_mul]
      have := hB j
      gcongr
    · simpa [Pi.single_apply] using hR k
  have h5 : |s * starCurvature he u x.1 y k| ≤
      P + 3 * (4 * (s⁻¹ * Q) * Q) + 2 * (3 * (s⁻¹ * Q * (s⁻¹ * Q)) + R) * s := by
    rw [single_one_dotProduct] at h1
    rw [h1, abs_neg]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
  rw [abs_mul, abs_of_pos hs] at h5
  rw [← hs2]
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h5 hs.le).trans (le_of_eq ?_))
  field_simp
  ring

variable [CompactSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
  (hv : IsSmoothFunctionFamily v)
  (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0) (hM : IsCompact M)

include hE hdir hn hv hv0 hM

/-- **The curvature of the vacua** is at most of the order of the inverse square of the field. -/
theorem exists_norm_mul_dotProduct_self_le : ∃ C, ∀ w ∈ M, ∀ A τ,
    IsVacuumData (he w) (u w) (v w) A τ → ∀ y, ‖A y‖ * (v w y ⬝ᵥ v w y) ≤ C := by
  obtain ⟨P, hP0, hP⟩ := exists_norm_le_of_isCompact hM fun _ : Unit =>
    hE.frameCurl (he := he) (hE.frameCurl (he := he) hv)
  obtain ⟨Q, -, hQ⟩ := exists_norm_le_of_isCompact hM fun j => hE.vectorJet he hv j
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_isCompact hM fun k =>
    isSmoothFunctionFamily_leftCurvature (he := he) hE k
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hv
  refine ⟨P * √(3 * S ^ 2) + 18 * Q ^ 2 + 2 * R * (3 * S ^ 2), fun w hw A τ hA y => ?_⟩
  have h1 : v w y ⬝ᵥ v w y ≤ 3 * S ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (S ^ 2) fun i _ => ?_).trans (by simp)
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (v w y) i).trans (hS () w hw y)) 2
  have h2 : 0 ≤ v w y ⬝ᵥ v w y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases hy : v w y = 0
  · rw [hy, zero_dotProduct, mul_zero]
    positivity
  obtain ⟨a, φ, -, -, h3⟩ := exists_isVacuumAt hE hdir hn hv hv0 hy
  have h4 := h3.self_of_nhds
  have h5 := h4.abs_starCurvature_le (hdir.contMDiff w) (hn w) hy (hP () w hw y)
    (fun j => hQ j w hw y) fun k => hR k w hw y
  rw [hA.starCurvature_eq hy h4] at h5
  have h6 : P * √(v w y ⬝ᵥ v w y) + 18 * Q ^ 2 + 2 * R * (v w y ⬝ᵥ v w y) ≤
      P * √(3 * S ^ 2) + 18 * Q ^ 2 + 2 * R * (3 * S ^ 2) := by gcongr
  have h7 : 0 < v w y ⬝ᵥ v w y := h2.lt_of_ne' fun h => hy (dotProduct_self_eq_zero.1 h)
  rw [← le_div_iff₀ h7]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
    (le_div_iff₀ h7).2 ((h5 k).trans h6)

end SeibergWitten.LargeField
