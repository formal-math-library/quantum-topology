/-
Slowly small variations of a pair and its linearised equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators

/-!
# Slowly small variations and the linearised equations

A variation that moves vortices by less than their width changes the linearised Seiberg-Witten
equations by a product.  In the slow directions this product is a product with a fast part, so that
it is small in comparison with the equations and with their adjoint.

## Main result

* `SeibergWitten.VortexSurface.exists_isSmallTerm`: **slowly small variations** are small terms.
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Numbers

variable {a b ε P Q w : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
  (hw : w ^ 2 ≤ a * (b ^ 4 * P * (P + Q) + Q ^ 2)) (hε : 0 < ε) (hab : 96 * a ^ 6 ≤ ε ^ 2 * b)
include ha hb hP hQ hw

private theorem le_mul_of_sq_le (hw0 : 0 ≤ w) : w ≤ a * b ^ 2 * (P + Q) := by
  have ha0 := one_pos.trans_le ha
  have hb0 := one_pos.trans_le hb
  refine (sq_le_sq₀ hw0 (by positivity)).1 (hw.trans ?_)
  have h1 : b ^ 4 * P * (P + Q) + Q ^ 2 ≤ b ^ 4 * (P + Q) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 4)) (sq_nonneg Q)
    have h3 : 0 ≤ b ^ 4 * (P * Q) := by positivity
    linarith
  have h4 : a * (b ^ 4 * (P + Q) ^ 2) ≤ a * (a * (b ^ 4 * (P + Q) ^ 2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ha) ha0.le
  linarith [mul_le_mul_of_nonneg_left h1 ha0.le]

include hε hab

/-- Products are small up to a multiple of the field. -/
private theorem product_le (hε1 : ε ≤ 1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 4 * (a / b ^ 2) * w) :
    x ≤ ε * Q + 8 * a ^ 3 / ε * P := by
  have ha0 := one_pos.trans_le ha
  have hb0 := one_pos.trans_le hb
  have h1 : 0 ≤ ε ^ 2 * b ^ 4 - 16 * a ^ 3 := by
    have h1 : a ^ 3 ≤ a ^ 6 := pow_le_pow_right₀ ha (by norm_num)
    have h2 : ε ^ 2 * b ≤ ε ^ 2 * b ^ 4 := by
      gcongr
      exact le_self_pow₀ hb (by norm_num)
    linarith [pow_pos ha0 6]
  have h2 : 0 ≤ (8 * a ^ 3) ^ 2 - 16 * a ^ 3 * ε ^ 2 := by
    have h2 : 16 * a ^ 3 * ε ^ 2 ≤ 16 * a ^ 3 * 1 := by
      gcongr
      exact pow_le_one₀ hε.le hε1
    nlinarith [one_le_pow₀ ha (n := 3)]
  refine (sq_le_sq₀ hx0 (by positivity)).1 ?_
  have h3 : x ^ 2 ≤ 16 * a ^ 2 / b ^ 4 * (a * (b ^ 4 * P * (P + Q) + Q ^ 2)) :=
    calc x ^ 2 ≤ (4 * (a / b ^ 2) * w) ^ 2 := by gcongr
      _ = 16 * a ^ 2 / b ^ 4 * w ^ 2 := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  refine h3.trans (sub_nonneg.1 ?_)
  have h4 : (ε * Q + 8 * a ^ 3 / ε * P) ^ 2 -
      16 * a ^ 2 / b ^ 4 * (a * (b ^ 4 * P * (P + Q) + Q ^ 2)) =
        (ε ^ 2 * b ^ 4 - 16 * a ^ 3) * Q ^ 2 / b ^ 4 +
          ((8 * a ^ 3) ^ 2 - 16 * a ^ 3 * ε ^ 2) * P ^ 2 / ε ^ 2 := by
    field_simp
    ring
  rw [h4]
  positivity

/-- Slow parts of products are small. -/
private theorem slow_le (hw0 : 0 ≤ w) {f s t : ℝ} (hf : f ≤ a * (P + Q))
    (hs : s ≤ 4 * (a / b ^ 2) * w) (ht : t ≤ 4 * (a / b ^ 2 * f + a / b ^ 4 * w)) :
    8 * a ^ 3 / ε * (a * (t + b⁻¹ * s)) ≤ ε * (P + Q) := by
  have ha0 := one_pos.trans_le ha
  have hb0 := one_pos.trans_le hb
  have h1 := le_mul_of_sq_le ha hb hP hQ hw hw0
  have h2 : t + b⁻¹ * s ≤ 12 * a ^ 2 / b * (P + Q) := by
    have h5 : a ^ 2 / b ^ 2 ≤ a ^ 2 / b := by
      gcongr
      exact le_self_pow₀ hb (by norm_num)
    calc t + b⁻¹ * s ≤ 4 * (a / b ^ 2 * (a * (P + Q)) + a / b ^ 4 * (a * b ^ 2 * (P + Q))) +
          b⁻¹ * (4 * (a / b ^ 2) * (a * b ^ 2 * (P + Q))) := by
            gcongr
            · exact ht.trans (by gcongr)
            · exact hs.trans (by gcongr)
      _ = 8 * (a ^ 2 / b ^ 2) * (P + Q) + 4 * (a ^ 2 / b) * (P + Q) := by
        field_simp
        ring
      _ ≤ 8 * (a ^ 2 / b) * (P + Q) + 4 * (a ^ 2 / b) * (P + Q) := by gcongr
      _ = _ := by ring
  calc 8 * a ^ 3 / ε * (a * (t + b⁻¹ * s)) ≤ 8 * a ^ 3 / ε * (a * (12 * a ^ 2 / b * (P + Q))) := by
        gcongr
    _ = 96 * a ^ 6 / (ε * b) * (P + Q) := by
      field_simp
      ring
    _ ≤ ε * (P + Q) := by
      gcongr
      rw [div_le_iff₀ (by positivity)]
      linarith

end Numbers

/-- The numbers of the estimates. -/
private theorem exists_rpow {τ δ : ℝ} (hτ : 64 * τ ≤ 1) (hδ : 0 < δ) {ρ : ℝ}
    (hρ : max 1 ((96 / δ ^ 2) ^ 8) ≤ ρ) : ∃ b : ℝ, 1 ≤ b ∧ ρ = b ^ 4 ∧
      ρ ^ (τ - 1 / 2) = ρ ^ τ / b ^ 2 ∧ ρ ^ (τ - 1) = ρ ^ τ / b ^ 4 ∧ ρ ^ (-1 / 4 : ℝ) = b⁻¹ ∧
        96 * (ρ ^ τ) ^ 6 ≤ δ ^ 2 * b := by
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h4 : ρ = (ρ ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  refine ⟨ρ ^ (1 / 4 : ℝ), Real.one_le_rpow hρ1 (by norm_num), h4, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  · rw [Real.rpow_sub_one hρ0.ne', ← h4]
  · rw [← Real.rpow_neg hρ0.le]
    norm_num
  · have h1 : 96 / δ ^ 2 ≤ ρ ^ (1 / 8 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hρ)
        (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((8 : ℕ) : ℝ) * (1 / 8) = 1
        by norm_num, Real.rpow_one] at h2
    have h2 : (ρ ^ τ) ^ 6 ≤ ρ ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith)
    rw [div_le_iff₀ (by positivity)] at h1
    calc 96 * (ρ ^ τ) ^ 6 ≤ ρ ^ (1 / 8 : ℝ) * δ ^ 2 * ρ ^ (1 / 8 : ℝ) := by gcongr
      _ = δ ^ 2 * ρ ^ (1 / 4 : ℝ) := by
        rw [mul_right_comm, ← Real.rpow_add hρ0, mul_comm]
        norm_num

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

include he in
/-- Maps that keep products are linear on test fields. -/
private theorem apply_eq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → H} (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V V' W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V')
    (hW : IsTestField univ W) (h : ∀ t y, V' t y = V t y + W t y) : ι W = ι V' - ι V := by
  have h1 {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) : ⟪ι W - (ι V' - ι V), ι U⟫ = 0 := by
    rw [inner_sub_left, inner_sub_left, hι _ _ hW hU, hι _ _ hV' hU, hι _ _ hV hU]
    simp only [h, inner_add_left]
    rw [integral_add (hV.isCompactPath.integrable_inner he hU.isCompactPath)
      (hW.isCompactPath.integrable_inner he hU.isCompactPath)]
    ring
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  conv_lhs => rw [inner_sub_right, inner_sub_right]
  rw [h1 hW, h1 hV', h1 hV]
  simp

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Slowly small variations** of a pair are small in comparison with its linearised equations,
with a number `M` that only depends on `ρ`. -/
theorem exists_isSmallTerm {τ ε : ℝ} (hτ : 0 ≤ τ) (hτ' : 64 * τ ≤ 1) (hε : 0 < ε) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
      {V : ℝ → Y → SpinorPair} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {R : SquarePaths H →L[ℝ] SquarePaths H} {b c : ℝ →ᵇ H →L[ℝ] H}, ρ₀ ≤ ρ →
      (Continuous fun p : ℝ × Y => v p.1 p.2) → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      IsUniformlyOnto he u v m τ ρ χ A φ → IsSlowlySmall he u v m τ ρ χ V →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b A φ →
      IsPairOperator he u ι R (b + c) (fun t y => A t y - 2 * star (V t y).fst)
        (fun t y => φ t y + (V t y).snd) →
      IsSmallTermWith ε (8 * (ρ ^ τ) ^ 3 / min ε 1) R (fibreMul volume 2 b)
        (fibreMul volume 2 c) := by
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  refine ⟨max 1 ((96 / δ ^ 2) ^ 8), ?_⟩
  intro ρ v m χ A φ V H _ _ _ ι R b c hρ hv hv1 hA hφ hV h hVs hι hb hbc
  obtain ⟨z, hz, hz4, h12, h11, h14, h6⟩ := exists_rpow hτ' hδ hρ
  have ha : 1 ≤ ρ ^ τ := Real.one_le_rpow ((le_max_left _ _).trans hρ) hτ
  -- test fields
  let S (W : ℝ → Y → SpinorPair) t y := shiftTerm (direction he u y) (V t y) (W t y)
  have hL {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) (s : ℝ) :=
    hW.pathHessian (he := he) hu hu0 hA hφ s
  have hS {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : IsTestField univ (S W) ∧
      ∀ {f}, R f = ι W → fibreMul volume 2 c (R f) = ι (S W) := by
    have hA' := contMDiff_sub_two_mul_star_fst hA hV
    have hφ' := contMDiff_add_snd hφ hV
    have h1 := hessianMap_sub_apply (he := he) hu hu0 hA hφ hA' hφ' ⟨W, hW⟩
    have h2 : IsTestField univ (S W) := (funext₂ h1 : _ = S W) ▸ isTestField_coe _
    refine ⟨h2, fun {f} hf => ?_⟩
    rw [apply_eq_sub (he := he) hι (hL hW 1) (hW.pathHessian (he := he) hu hu0 hA' hφ' 1) h2
      fun t y => sub_eq_iff_eq_add'.1 (h1 t y), ← hbc.apply_eq hW hf, ← hb.apply_eq hW hf]
    change _ = f + fibreMul volume 2 (b + c) (R f) - (f + fibreMul volume 2 b (R f))
    rw [map_add, add_apply]
    abel
  have key {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) := by
    have h1 := h.pathMean_shiftTerm_le hu hu0 hv hv1 hV.continuous hVs ⟨W, hW⟩
    rw [h12, h11] at h1
    have h3 : pathFour e W ^ 2 ≤ ρ ^ τ * (z ^ 4 * pathMean e W * (pathMean e W +
        pathMean e (pathHessian he u 1 A φ W)) + pathMean e (pathHessian he u 1 A φ W) ^ 2) :=
      hz4 ▸ h.pathFour_sq_le W hW
    exact And.intro (product_le ha hz (pathMean_nonneg _) (pathMean_nonneg _) h3 hδ h6
      (min_le_right _ _) (pathMean_nonneg _) h1.1) (slow_le ha hz (pathMean_nonneg _)
        (pathMean_nonneg _) h3 hδ h6 (Real.sqrt_nonneg _) (h.pathFour_fastVariation_le W hW) h1.1
          h1.2)
  set M := 8 * (ρ ^ τ) ^ 3 / δ
  have hM : 1 ≤ M := by
    rw [one_le_div hδ]
    linarith [one_le_pow₀ ha (n := 3), min_le_right ε 1]
  suffices h : IsSmallTermWith δ M R (fibreMul volume 2 b) (fibreMul volume 2 c) from
    ⟨hM, fun f => ⟨(h.2 f).1.trans (by gcongr; exact min_le_left ε 1),
      fun g => ((h.2 f).2 g).trans (by gcongr; exact min_le_left ε 1)⟩⟩
  refine ⟨hM, fun f => ⟨?_, fun g => ?_⟩⟩
  · refine hb.dense.induction (P := fun f => ‖fibreMul volume 2 c (R f)‖ ≤
      δ * ‖greenOperator R b f‖ + M * ‖R f‖) ?_ (isClosed_le (by fun_prop) (by fun_prop)) f
    rintro f ⟨W, hW, hf⟩
    rw [(hS hW).2 hf, hb.apply_eq hW hf, hf, norm_eq_pathMean_of_inner hι (hS hW).1,
      norm_eq_pathMean_of_inner hι (hL hW 1), norm_eq_pathMean_of_inner hι hW]
    exact (key hW).1
  · rw [adjoint_fibreMul]
    refine hb.dense.induction (P := fun f => M * |⟪fibreMul volume 2 c (R f), adjoint R g⟫| ≤
      δ * ((‖R f‖ + ‖greenOperator R b f‖) *
        (‖adjoint R g‖ + ‖greenOperator (adjoint R) (adjointTerm b) g‖))) ?_
          (isClosed_le (by fun_prop) (by fun_prop)) f
    rintro f ⟨W, hW, hf⟩
    refine hb.dense_adjoint.induction (P := fun g => M * |⟪_, adjoint R g⟫| ≤ _ * (_ *
      (‖adjoint R g‖ + ‖greenOperator (adjoint R) (adjointTerm b) g‖))) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) g
    rintro g ⟨U, hU, hg⟩
    rw [(hS hW).2 hf, hb.apply_eq hW hf, hb.adjoint_apply_eq hU hg, hf, hg, hι _ _ (hS hW).1 hU,
      norm_eq_pathMean_of_inner hι (hL hW 1), norm_eq_pathMean_of_inner hι hW,
      norm_eq_pathMean_of_inner hι hU, norm_eq_pathMean_of_inner hι (hL hU (-1)), ← mul_assoc]
    have h2 := h.abs_inner_le (S W) U (hS hW).1 hU
    rw [h14] at h2
    refine (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hM)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (key hW).2 (le_add_of_nonneg_left (pathMean_nonneg _)) (pathMean_nonneg _)
      (mul_nonneg hδ.le (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))

end SeibergWitten.VortexSurface
