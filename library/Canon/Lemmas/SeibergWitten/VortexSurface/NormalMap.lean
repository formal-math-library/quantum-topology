/-
The projection to a line bundle of spinors, and the transpose of the derivative of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathBound
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# The projection to the line bundle and the normal vectors

The spinors `φ` with `v φ = φ n` are the image of an orthogonal projection. The map `normalVector`
of a section is the transpose of its derivative; both are smooth maps to the linear maps of spinors.

## Main definitions

* `SeibergWitten.VortexSurface.alphaCLM`: the projection to the line bundle.
* `SeibergWitten.VortexSurface.normalCLM`: the transpose of the derivative.

## Main results

* `SeibergWitten.VortexSurface.le_norm_normalVector`: transverse sections have a derivative that is
  onto the line bundle.
* `SeibergWitten.VortexSurface.hasPathBound_normalCLM`: bounds for all derivatives.
-/

open Manifold Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine LargeField

variable {v n : Fin 3 → ℝ} {φ : ℍ[ℝ]}

/-- The projection of spinors to the line bundle `v σ = σ n`. -/
def alphaCLM (v n : Fin 3 → ℝ) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (1 / 2 : ℝ) • (.id ℝ ℍ[ℝ] - .mul ℝ ℍ[ℝ] (imQ v) ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ n))

/-- The projection in terms of `alphaPart`. -/
theorem alphaCLM_apply (v n : Fin 3 → ℝ) (φ : ℍ[ℝ]) : alphaCLM v n φ = alphaPart v n φ := by
  simp [alphaCLM, alphaPart, mul_assoc]

/-- Its values are in the line bundle. -/
theorem imQ_mul_alphaCLM (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    imQ v * alphaCLM v n φ = alphaCLM v n φ * imQ n := by
  rw [alphaCLM_apply, imQ_mul_alphaPart hv hn]

/-- It is the identity on the line bundle. -/
theorem alphaCLM_eq_self (hn : n ⬝ᵥ n = 1) (h : imQ v * φ = φ * imQ n) : alphaCLM v n φ = φ := by
  rw [alphaCLM_apply, alphaPart, h, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg, mul_one]
  module

/-- It is orthogonal. -/
theorem inner_alphaCLM (v n : Fin 3 → ℝ) (a b : ℍ[ℝ]) :
    ⟪alphaCLM v n a, b⟫ = ⟪a, alphaCLM v n b⟫ := by
  rw [alphaCLM_apply, alphaCLM_apply]
  simp only [alphaPart, Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, smul_eq_mul]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]}

/-- The map `normalVector` is the transpose of the derivative. -/
theorem inner_pathDeriv (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h w : ℍ[ℝ]) :
    ⟪pathDeriv e σ t y h, w⟫ = ⟪h, normalVector e σ t y w⟫ := by
  simp only [pathDeriv_eq_sum σ t y h, normalVector, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm h, mul_comm]

/-- The linear maps `w ↦ ⟪a, w⟫ b`. -/
def innerSMul : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] ∘L
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap

theorem innerSMul_apply (a b w : ℍ[ℝ]) : innerSMul a b w = ⟪a, w⟫ • b := rfl

/-- The map `normalVector` as a linear map. -/
def normalCLM (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ k, innerSMul (pathDeriv e σ t y (unit k)) (unit k)

/-- This linear map in terms of `normalVector`. -/
theorem normalCLM_apply (t : ℝ) (y : Y) (w : ℍ[ℝ]) :
    normalCLM e σ t y w = normalVector e σ t y w := by
  rw [normalCLM, sum_apply]
  rfl

/-- The linearised equation for the point of the curve below a given point. -/
theorem le_norm_normalVector (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {c t : ℝ} {y : Y} (hc : 0 ≤ c)
    (h : ∀ w : ℍ[ℝ], imQ v * w = w * imQ n → c * ‖w‖ ≤ ‖normalVector e σ t y w‖) (w : ℍ[ℝ]) :
    min (c ^ 2) 1 * ‖w‖ ≤ ‖alphaCLM v n (pathDeriv e σ t y
      (normalVector e σ t y (alphaCLM v n w))) + (w - alphaCLM v n w)‖ := by
  set P := alphaCLM v n
  have h1 := imQ_mul_alphaCLM hv hn w
  have h2 : P (P w) = P w := alphaCLM_eq_self hn h1
  have hP (a b : ℍ[ℝ]) : ⟪P a, b⟫ = ⟪a, P b⟫ := inner_alphaCLM _ _ a b
  have h3 : ⟪w - P w, P w⟫ = 0 := by rw [← hP, map_sub, h2, sub_self, inner_zero_left]
  have h4 : ‖w‖ ^ 2 = ‖P w‖ ^ 2 + ‖w - P w‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel w (P w), norm_add_sq_real, h3]
    ring
  set a := pathDeriv e σ t y (normalVector e σ t y (P w))
  have h5 : ⟪P a + (w - P w), w⟫ = ‖normalVector e σ t y (P w)‖ ^ 2 + ‖w - P w‖ ^ 2 := by
    have h6 : ⟪w - P w, w⟫ = ‖w - P w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right (w - P w) w, h3, sub_zero]
    rw [inner_add_left, hP, inner_pathDeriv, real_inner_self_eq_norm_sq, h6]
  have h6 : min (c ^ 2) 1 * ‖w‖ ^ 2 ≤ ‖P a + (w - P w)‖ * ‖w‖ := by
    refine le_trans ?_ (real_inner_le_norm _ _)
    have h7 := pow_le_pow_left₀ (by positivity) (h _ h1) 2
    rw [mul_pow] at h7
    rw [h5, h4, mul_add]
    nlinarith [min_le_left (c ^ 2) 1, min_le_right (c ^ 2) 1, sq_nonneg ‖P w‖,
      sq_nonneg ‖w - P w‖]
  rcases (norm_nonneg w).eq_or_lt with h7 | h7
  · rw [← h7, mul_zero]
    exact norm_nonneg _
  · rw [pow_two ‖w‖, ← mul_assoc] at h6
    exact le_of_mul_le_mul_right h6 h7

/-- The projection to the line bundle depends smoothly on the fields. -/
theorem contDiff_alphaCLM :
    ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaCLM p.1 p.2 := by
  have h1 := ((ContinuousLinearMap.mul ℝ ℍ[ℝ]) ∘L imQCLM ∘L .fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).contDiff
    (n := ∞)
  have h2 := ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ∘L imQCLM ∘L
    .snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).contDiff (n := ∞)
  exact (contDiff_const.sub (h1.clm_comp h2)).const_smul (1 / 2 : ℝ)

/-- The map `normalVector` of a section with bounded derivatives is smooth with bounded
derivatives. -/
theorem hasPathBound_normalCLM [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {w : ℝ → ℝ} {S : Set (ℝ × Y)}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hw : ∀ t, 0 ≤ w t) (h : HasPathBound e w σ S) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun p : ℝ × Y => normalCLM e σ p.1 p.2) ∧ HasPathBound e w (normalCLM e σ) S := by
  set B : Fin 4 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun k =>
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ]).flip (unit k) ∘L
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap
  have h1 := hasPathBound_sum_pathDeriv (G := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he hσ hw h
  have h2 : normalCLM e σ = fun t y => ∑ k, B k (pathDeriv e σ t y (unit k)) :=
    funext₂ fun t y => Finset.sum_congr rfl fun k _ => ContinuousLinearMap.ext fun w => rfl
  rw [h2]
  exact h1 B

end SeibergWitten.VortexSurface
