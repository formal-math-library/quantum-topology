/-
Products with conormal spinors.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal

/-!
# Products with conormal spinors

Tangent vectors of a surface take its conormal spinors to the line bundle.
-/

open SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

universe u

namespace SeibergWitten.VortexSurface

/-- Imaginary quaternions that are orthogonal anticommute. -/
private theorem imQ_mul_eq_neg {v : Fin 3 → ℝ} {c : ℍ[ℝ]} (h0 : c.re = 0) (h1 : ⟪imQ v, c⟫ = 0) :
    imQ v * c = -(c * imQ v) := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK, h0]
  · linarith
  all_goals ring

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hn hn1 hv hv1 hσ

/-- Tangent vectors of the curve take conormal spinors to the line bundle. -/
theorem IsConormal.mul_mem_lineSpace {w : ℝ → Y → ℍ[ℝ]}
    (hw : IsConormal he u v σ w) (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) {h : ℍ[ℝ]}
    (hh : derivMap e σ p h = 0) : h * w p.1 p.2 ∈ lineSpace (v p.1 p.2) (direction he u p.2) := by
  have hv2 := imQ_mul_self_of_dotProduct_self (hv1 p.1 p.2)
  obtain ⟨a, ha, ha1⟩ : ∃ a : ℍ[ℝ], imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) ∧
      ‖a‖ = 1 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    exact ⟨‖alphaPart (v p.1 p.2) (direction he u p.2) q‖⁻¹ •
      alphaPart (v p.1 p.2) (direction he u p.2) q, by
      rw [mul_smul_comm, imQ_mul_alphaPart (hv1 _ _) (hn1 _), smul_mul_assoc],
      norm_smul_inv_norm hq⟩
  set n := normalVector e σ p.1 p.2 a
  have hn2 : ‖n‖ = 1 := (hσ.norm_normalVector h0 hp ha).trans ha1
  have hnn : star n * n = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn2]
    simp
  -- the quotient of the tangent vector and a normal vector anticommutes with `v`
  have h1 : imQ (v p.1 p.2) * (h * star n) = -(h * star n * imQ (v p.1 p.2)) := by
    refine imQ_mul_eq_neg ?_ ?_
    · rw [← Quaternion.inner_def, real_inner_comm, inner_normalVector, hh, inner_zero_right]
    · have h3 : ⟪imQ (v p.1 p.2), h * star n⟫ = ⟪imQ (v p.1 p.2) * n, h⟫ := by
        simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]
      rw [h3, inner_imQ_mul, inner_normalVector, hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp, hh,
        mul_zero, neg_zero, inner_zero_right, neg_zero]
  -- the normal vector takes the spinor to the other line bundle
  have h2 : imQ (v p.1 p.2) * (n * w p.1 p.2) = -(n * w p.1 p.2 * imQ (direction he u p.2)) := by
    set φ := n * w p.1 p.2
    have hP := isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)
    set x := alphaMap (v p.1 p.2) (direction he u p.2) φ
    have h3 : ⟪φ, x⟫ = 0 := by
      have h4 : ⟪φ, x⟫ = ⟪w p.1 p.2, star n * x⟫ := by
        simp only [φ, Quaternion.inner_def, star_mul, star_star, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
        ring
      rw [h4]
      exact hw _ _ h0 a x ha (hP.map_mem φ)
    have h4 : x = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      refine Eq.trans ?_ h3
      rw [inner_alphaMap]
      exact congrArg (inner ℝ φ) (hP.map_id x (hP.map_mem φ))
    have h5 : φ = imQ (v p.1 p.2) * φ * imQ (direction he u p.2) := by
      have h6 : (1 / 2 : ℝ) • (φ - imQ (v p.1 p.2) * φ * imQ (direction he u p.2)) = 0 := h4
      exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left (by norm_num))
    conv_lhs => rw [h5]
    rw [← mul_assoc, ← mul_assoc, hv2, neg_one_mul, neg_mul]
  have h3 : h * w p.1 p.2 = h * star n * (n * w p.1 p.2) := by
    rw [mul_assoc, ← mul_assoc (star n), hnn, one_mul]
  show imQ (v p.1 p.2) * (h * w p.1 p.2) = h * w p.1 p.2 * imQ (direction he u p.2)
  rw [h3, ← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg]
  simp only [mul_assoc]

end SeibergWitten.VortexSurface
