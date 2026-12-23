/-
Modes near zeros of sections in terms of tangent vectors of the zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveFrame

/-!
# Modes in terms of tangent vectors

A tangent vector of the zeros of a normal section is a quaternion `h` with derivative zero. It gives
formulas for the one-forms of the modes of the second type and for the projection to the normal
vectors.

## Main results

* `SeibergWitten.VortexSurface.comodeForm_inv_mul`: the one-forms of the modes.
* `SeibergWitten.VortexSurface.normalVector_derivMap`: the projection to the normal vectors.
-/

open SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} {h : ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω)
  (hh : derivMap e σ p h = 0) (hh0 : h ≠ 0)
include hσ hn hn1 hv hv1 h0 hp hh

/-- Tangent vectors are orthogonal to normal vectors. -/
theorem inner_normalVector_eq_zero (w : ℍ[ℝ]) : ⟪h, normalVector e σ p.1 p.2 w⟫ = 0 ∧
    ⟪imQ (v p.1 p.2) * h, normalVector e σ p.1 p.2 w⟫ = 0 := by
  constructor
  · rw [real_inner_comm, inner_normalVector, hh, inner_zero_right]
  · rw [real_inner_comm, inner_normalVector, hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp, hh, mul_zero,
      neg_zero, inner_zero_right]

include hh0

/-- The one-forms of the modes of the second type, in terms of a tangent vector. -/
theorem comodeForm_inv_mul {d : ℍ[ℝ]}
    (hd : imQ (v p.1 p.2) * d = d * imQ (direction he u p.2)) :
    comodeForm e (direction he u p.2) σ p.1 p.2 (h⁻¹ * (imQ (v p.1 p.2) * d)) =
      normalVector e σ p.1 p.2 d * h⁻¹ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [comodeForm, normalVector]
  have h1 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  obtain ⟨w, hw⟩ : ∃ w, w = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖h‖⁻¹ • h := ⟨_, rfl⟩
  have h2 : d = ‖d‖ • w := by rw [hw, smul_inv_smul₀ h1]
  have h3 : h⁻¹ = ‖h‖⁻¹ • star τ := by
    rw [hτ, Quaternion.star_smul, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, smul_smul,
      mul_inv]
  have h4 := inner_normalVector_eq_zero hσ hn hn1 hv hv1 h0 hp hh w
  have hwv : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) := by
    rw [hw, mul_smul_comm, hd, smul_mul_assoc]
  have h5 := hσ.comodeForm_eq hn hn1 hv hv1 h0 hp hwv (hw ▸ norm_smul_inv_norm (𝕜 := ℝ) hd0)
    (hτ ▸ norm_smul_inv_norm (𝕜 := ℝ) hh0) (by rw [hτ, real_inner_smul_left, h4.1, mul_zero])
    (by rw [hτ, mul_smul_comm, real_inner_smul_left, h4.2, mul_zero]) ⟨0, ‖d‖ * ‖h‖⁻¹⟩
  have h6 : normalVector e σ p.1 p.2 d = ‖d‖ • normalVector e σ p.1 p.2 w := by
    conv_lhs => rw [h2]
    simp only [normalVector_eq_adjoint, map_smul]
  have h7 : h⁻¹ * (imQ (v p.1 p.2) * d) =
      (‖d‖ * ‖h‖⁻¹) • (star τ * w * imQ (direction he u p.2)) := by
    rw [hd, h3]
    conv_lhs => rw [h2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm ‖d‖]
  simp only [zero_smul, zero_add] at h5
  rw [h7, h5, h6, h3, smul_mul_smul_comm]

/-- The projection to the normal plane, in terms of a tangent vector. -/
theorem normalVector_derivMap (x : ℍ[ℝ]) : normalVector e σ p.1 p.2 (derivMap e σ p x) =
    (1 / 2 : ℝ) • ((x * h⁻¹ + imQ (v p.1 p.2) * (x * h⁻¹) * imQ (v p.1 p.2)) * h) := by
  obtain ⟨w, hw, hw1⟩ : ∃ w : ℍ[ℝ], imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) ∧
      ‖w‖ = 1 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    exact ⟨‖alphaPart (v p.1 p.2) (direction he u p.2) q‖⁻¹ •
      alphaPart (v p.1 p.2) (direction he u p.2) q, by
      rw [mul_smul_comm, imQ_mul_alphaPart (hv1 _ _) (hn1 _), smul_mul_assoc],
      norm_smul_inv_norm hq⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖h‖⁻¹ • h := ⟨_, rfl⟩
  have h2 := inner_normalVector_eq_zero hσ hn hn1 hv hv1 h0 hp hh w
  have hF := hσ.isFlatFrame hn1 hv1 h0 hp hw hw1 (hτ ▸ norm_smul_inv_norm (𝕜 := ℝ) hh0)
    (by rw [hτ, real_inner_smul_left, h2.1, mul_zero])
    (by rw [hτ, mul_smul_comm, real_inner_smul_left, h2.2, mul_zero])
  have h3 := hσ.derivMap_normalVector hn hv h0 hp hw
  have h4 := hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp hw
  have h5 := hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp
  have hV := imQ_mul_self_of_dotProduct_self (hv1 p.1 p.2)
  obtain ⟨-, -, -, h6, -⟩ := hF.rules
  set ν := normalVector e σ p.1 p.2 w
  set V := imQ (v p.1 p.2)
  have h7 : h⁻¹ = ‖h‖⁻¹ • star τ := by
    rw [hτ, Quaternion.star_smul, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, smul_smul,
      mul_inv]
  have h8 : V * (ν * h⁻¹) * V = ν * h⁻¹ := by
    have h8 := h6 V
    rw [hV, mul_neg_one, neg_neg, ← mul_assoc V] at h8
    rw [h7, mul_smul_comm, mul_smul_comm, smul_mul_assoc, h8]
  let T : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • (LinearMap.mulRight ℝ h ∘ₗ (LinearMap.mulRight ℝ h⁻¹ +
    LinearMap.mulRight ℝ V ∘ₗ LinearMap.mulLeft ℝ V ∘ₗ LinearMap.mulRight ℝ h⁻¹))
  have key (x : ℍ[ℝ]) (hx : (derivMap e σ p).adjoint (derivMap e σ p x) =
      (1 / 2 : ℝ) • ((x * h⁻¹ + V * (x * h⁻¹) * V) * h)) :
    ((derivMap e σ p).adjoint ∘L derivMap e σ p : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).toLinearMap x = T x := hx
  have h12 : ((derivMap e σ p).adjoint ∘L derivMap e σ p : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).toLinearMap = T := by
    refine hF.basis.toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis, hF.coe_basis]
    have h9 : derivMap e σ p τ = 0 := by rw [hτ, map_smul, hh, smul_zero]
    have h10 : τ * h⁻¹ = (‖h‖⁻¹ : ℝ) • (1 : ℍ[ℝ]) := by
      rw [hτ, smul_mul_assoc, mul_inv_cancel₀ hh0]
    have h11 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    fin_cases i
    · refine key τ ?_
      rw [h9, map_zero, h10, mul_smul_comm, smul_mul_assoc, mul_one, hV, smul_neg, add_neg_cancel,
        zero_mul, smul_zero]
    · refine key (V * τ) ?_
      rw [h5, h9, mul_zero, neg_zero, map_zero, mul_assoc V, h10, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, mul_one, hV, neg_one_mul, smul_neg, add_neg_cancel, zero_mul, smul_zero]
    · refine key ν ?_
      rw [h3, h8, ← normalVector_eq_adjoint, ← two_smul ℝ, smul_mul_assoc, mul_assoc, h11, mul_one,
        smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
    · refine key (V * ν) ?_
      rw [h5, h3, hw, map_neg, ← normalVector_eq_adjoint, h4, neg_neg, mul_assoc V ν, mul_assoc V,
        h8, ← two_smul ℝ, smul_mul_assoc, mul_assoc, mul_assoc, h11, mul_one, smul_smul, one_div,
        inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [normalVector_eq_adjoint]
  exact DFunLike.congr_fun h12 x

end SeibergWitten.VortexSurface
