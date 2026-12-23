/-
Masses of functions and of variations on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# The inequality of Kato

The length of a vector valued function changes at most as fast as the function itself, for any
connection that preserves lengths. So inequalities for functions hold for variations and their
covariant derivatives too.

## Main result

* `SeibergWitten.VortexSurface.HasMass.sq_mul_pathMean_sq_le`: the mass of a variation.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth function that is close to the length. -/
def smoothLength (ε : ℝ) (x : E) : ℝ := √(‖x‖ ^ 2 + ε ^ 2) - ε

variable {ε : ℝ} (hε : 0 < ε)

include hε

theorem contDiff_smoothLength : ContDiff ℝ ∞ (smoothLength ε : E → ℝ) :=
  (((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x => by positivity).sub contDiff_const

omit [InnerProductSpace ℝ E] in
theorem smoothLength_mem (x : E) : smoothLength ε x ∈ Set.Icc 0 ‖x‖ := by
  constructor
  · rw [smoothLength, sub_nonneg]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  · rw [smoothLength, sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg x) hε.le]

omit [InnerProductSpace ℝ E] in
theorem norm_sq_le_smoothLength (x : E) : ‖x‖ ^ 2 ≤ smoothLength ε x ^ 2 + 2 * ε * ‖x‖ := by
  have h1 := (smoothLength_mem hε x).2
  have h2 := Real.sq_sqrt (show 0 ≤ ‖x‖ ^ 2 + ε ^ 2 by positivity)
  rw [smoothLength] at h1 ⊢
  nlinarith

theorem abs_fderiv_smoothLength_le {x w z : E} (h : ⟪x, w⟫ = ⟪x, z⟫) :
    |fderiv ℝ (smoothLength ε) x w| ≤ ‖z‖ := by
  have h0 : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : fderiv ℝ (smoothLength ε) x = _ :=
    ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).sqrt h0.ne').sub_const ε).fderiv
  have h2 : ‖x‖ ≤ √(‖x‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have h3 : fderiv ℝ (smoothLength ε) x w = ⟪x, z⟫ / √(‖x‖ ^ 2 + ε ^ 2) := by
    rw [h1, ← h]
    simp
    field_simp
  rw [h3, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 h0), mul_comm]
  exact (abs_real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))

omit hε

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  {Ω : Set (ℝ × Y)} {K ρ : ℝ} {φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → E} {D : Fin 4 → ℝ → Y → E}

include he

/-- **The mass of a variation**, with covariant derivatives `D`. -/
theorem HasMass.sq_mul_pathMean_sq_le (hm : HasMass Ω K ρ φ e) (hK : 0 ≤ K)
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (hV : IsTestField Ω V)
    (hD : ∀ k, IsTestField Ω (D k))
    (h : ∀ k t y, ⟪V t y, pathDeriv e V t y (unit k)⟫ = ⟪V t y, D k t y⟫) :
    ρ ^ 2 * pathMean e V ^ 2 ≤ K * ((∑ k, pathMean e (D k) ^ 2) +
      pathMean e (fun t y => ‖φ t y‖ • V t y) ^ 2) := by
  set I := ∫ p : ℝ × Y, ‖V p.1 p.2‖ ∂(volume.prod (frameVolume e))
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have h1 (ε : ℝ) (hε : 0 < ε) : ρ ^ 2 * pathMean e V ^ 2 ≤ K * ((∑ k, pathMean e (D k) ^ 2) +
      pathMean e (fun t y => ‖φ t y‖ • V t y) ^ 2) + ε * (2 * ρ ^ 2 * I) := by
    have h0 : smoothLength ε (0 : E) = 0 := by
      simpa using smoothLength_mem hε (0 : E)
    have hs : Function.support (fun p : ℝ × Y => smoothLength ε (V p.1 p.2)) ⊆
        Function.support fun p : ℝ × Y => V p.1 p.2 := fun p hp h2 =>
      hp ((congrArg (smoothLength ε) h2).trans h0)
    have hf : IsTestField Ω fun t y => smoothLength ε (V t y) :=
      ⟨(contDiff_smoothLength hε).comp_contMDiff hV.1, hV.2.1.mono hs,
        (closure_mono hs).trans hV.2.2⟩
    have h2 := hm _ hf
    have h3 (k : Fin 4) : pathMean e (fun t y =>
        pathDeriv e (fun t y => smoothLength ε (V t y)) t y (unit k)) ≤ 1 * pathMean e (D k) := by
      refine pathMean_le_mul he zero_le_one (hD k) fun t y => ?_
      rw [pathDeriv_comp (hV.1.mdifferentiableAt (by simp))
        ((contDiff_smoothLength hε).differentiable (by simp) _), one_mul]
      exact abs_fderiv_smoothLength_le hε (h k t y)
    have h4 : pathMean e (fun t y => ‖φ t y‖ * smoothLength ε (V t y)) ≤
        1 * pathMean e (fun t y => ‖φ t y‖ • V t y) := by
      refine IsCompactPath.pathMean_le_mul he (hV.isCompactPath.of_eq_zero
        (hφ.norm.smul hV.1.continuous) fun t y h => by rw [h, smul_zero]) zero_le_one fun t y => ?_
      obtain ⟨h5, h6⟩ := smoothLength_mem hε (V t y)
      rw [norm_mul, norm_smul, one_mul, Real.norm_of_nonneg h5]
      exact mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
    have h5 : pathMean e V ^ 2 ≤
        pathMean e (fun t y => smoothLength ε (V t y)) ^ 2 + 2 * ε * I := by
      rw [pathMean_sq, pathMean_sq, ← integral_const_mul, ← integral_add (hf.integrable_norm_sq he)
        ((hV.integrable he).norm.const_mul _)]
      refine integral_mono (hV.integrable_norm_sq he) ((hf.integrable_norm_sq he).add
        ((hV.integrable he).norm.const_mul _)) fun p => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      exact norm_sq_le_smoothLength hε _
    have h6 (k : Fin 4) := pow_le_pow_left₀ (pathMean_nonneg _) (h3 k) 2
    have h7 := pow_le_pow_left₀ (pathMean_nonneg _) h4 2
    simp only [one_mul] at h6 h7
    linarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg ρ), mul_le_mul_of_nonneg_left
      (add_le_add (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h6 k) h7) hK]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h2 : 0 ≤ 2 * ρ ^ 2 * I := by positivity
  refine (h1 (δ / (2 * ρ ^ 2 * I + 1)) (by positivity)).trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end SeibergWitten.VortexSurface
