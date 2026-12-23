/-
Frames for a flat vortex at the points of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFrame

/-!
# Frames at a holomorphic curve

At a zero of a normal section the derivative is complex linear, and it is an isometry on the normal
plane. So a unit spinor of the line bundle gives a normal vector, and a frame for a flat vortex.

## Main results

* `SeibergWitten.VortexSurface.IsFlatFrame.basis`: the orthonormal basis of a frame.
* `SeibergWitten.VortexSurface.exists_isFlatFrame`: frames with a given normal vector.
* `SeibergWitten.VortexSurface.IsNormalSection.pathDeriv_eq_sub`: the derivative in a frame.
* `SeibergWitten.VortexSurface.IsNormalSection.isFlatFrame`: the frames for a flat vortex.
* `SeibergWitten.VortexSurface.IsNormalSection.comodeForm_eq`: the modes of the second type.
-/

open Complex Manifold Module MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

/-- The one-form of the mode of the second type with the spinor `w` at a point, without its
profile. -/
def comodeForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (n : Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ])
    (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ℍ[ℝ] :=
  -(1 / 2 : ℝ) • (∑ k, unit k * w * imQ n * star (pathDeriv e σ t y (unit k))).im

/-- The one-form of a mode of the second type, in a frame for a flat vortex. -/
private theorem IsFlatFrame.comodeForm_eq {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}
    (h : IsFlatFrame v n τ ν w) (c : ℂ) :
    -(1 / 2 : ℝ) • (ν * ((c.re • (star τ * w) + c.im • (star τ * w * imQ n)) * imQ n * star w) +
      imQ v * ν * ((c.re • (star τ * w) + c.im • (star τ * w * imQ n)) * imQ n * imQ n *
        star w)).im = c.re • (imQ v * (ν * star τ)) + c.im • (ν * star τ) := by
  obtain ⟨h3, -, -, h6, h7, -, -, h8⟩ := h.rules
  have h9 : w * star w = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h.norm_spinor]
    simp
  have h11 : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self h.direction
  have h12 (q : ℍ[ℝ]) : w * (imQ n * q) = imQ v * (w * q) := (h7 q).symm
  obtain ⟨J, hJ⟩ : ∃ J, J = ν * star τ := ⟨_, rfl⟩
  have h13 (q : ℍ[ℝ]) : ν * (star τ * q) = J * q := by rw [hJ, mul_assoc]
  rw [← hJ] at h3 h6 ⊢
  have h14 : J * imQ v = -(imQ v * J) := by
    have := h6 1
    rw [mul_one, mul_one] at this
    rw [this, neg_neg]
  have h16 : J.im = J := by
    have := congrArg (fun q : ℍ[ℝ] => q.re) h3
    simp only [Quaternion.re_star, Quaternion.re_neg] at this
    ext <;> simp
    linarith
  have h17 : (imQ v * J).im = imQ v * J := by
    have := congrArg (fun q : ℍ[ℝ] => q.re) (show star (imQ v * J) = -(imQ v * J) by
      rw [star_mul, h3, h8, neg_mul_neg, h14])
    simp only [Quaternion.re_star, Quaternion.re_neg] at this
    ext <;> simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
    linarith
  have h18 : ν * ((c.re • (star τ * w) + c.im • (star τ * w * imQ n)) * imQ n * star w) +
      imQ v * ν * ((c.re • (star τ * w) + c.im • (star τ * w * imQ n)) * imQ n * imQ n *
        star w) = (-2 : ℝ) • (c.re • (imQ v * J) + c.im • J) := by
    have h20 (q : ℍ[ℝ]) : imQ v * (imQ v * q) = -q := by rw [← mul_assoc, h11, neg_one_mul]
    have h21 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self h.spinorDirection
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, h12, h13, h9, mul_neg,
      neg_mul, mul_one, h14, h20, h21, hJ.symm]
    module
  rw [h18]
  have h19 (q r : ℍ[ℝ]) (a b : ℝ) : ((-2 : ℝ) • (a • q + b • r)).im =
      (-2 : ℝ) • (a • q.im + b • r.im) := by
    ext <;> simp
  rw [h19, h16, h17]
  module

/-- The vectors `τ`, `v τ`, `ν`, `v ν` are orthonormal. -/
theorem IsFlatFrame.orthonormal {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]} (h : IsFlatFrame v n τ ν w) :
    Orthonormal ℝ ![τ, imQ v * τ, ν, imQ v * ν] := by
  have h2 (a : ℍ[ℝ]) : imQ v * (imQ v * a) = -a := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self h.direction, neg_one_mul]
  have h3 (a : ℍ[ℝ]) : ⟪imQ v * a, a⟫ = 0 := by
    have h4 := inner_imQ_mul v a a
    have h5 := real_inner_comm a (imQ v * a)
    linarith
  have h5 : ⟪imQ v * ν, τ⟫ = 0 := by
    rw [inner_imQ_mul, real_inner_comm, h.inner_mul_eq, neg_zero]
  have h6 : ⟪imQ v * τ, imQ v * ν⟫ = 0 := by
    rw [inner_imQ_mul, h2, inner_neg_right, neg_neg, h.inner_eq]
  have h7 (a : ℍ[ℝ]) (ha : ‖a‖ = 1) : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have h8 (a : ℍ[ℝ]) (ha : ‖a‖ = 1) : ⟪imQ v * a, imQ v * a⟫ = 1 :=
    h7 _ (by rw [norm_mul, norm_imQ h.direction, ha, one_mul])
  have h9 {a b : ℍ[ℝ]} (hab : ⟪a, b⟫ = 0) : ⟪b, a⟫ = 0 := (real_inner_comm _ _).trans hab
  refine orthonormal_iff_ite.2 fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [h7 _ h.norm_base, h9 (h3 τ), h.inner_eq, h9 h5, h3 τ, h8 _ h.norm_base, h.inner_mul_eq,
    h6, h9 h.inner_eq, h9 h.inner_mul_eq, h7 _ h.norm_normal, h9 (h3 ν), h5, h9 h6, h3 ν,
    h8 _ h.norm_normal]

/-- The frame `τ`, `v τ`, `ν`, `v ν`. -/
def IsFlatFrame.basis {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]} (h : IsFlatFrame v n τ ν w) :
    OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
  (basisOfOrthonormalOfCardEqFinrank h.orthonormal
    (by simp [Quaternion.finrank_eq_four])).toOrthonormalBasis
      (by simpa using h.orthonormal)

theorem IsFlatFrame.coe_basis {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]} (h : IsFlatFrame v n τ ν w) :
    ⇑h.basis = ![τ, imQ v * τ, ν, imQ v * ν] := by
  simp [IsFlatFrame.basis]

/-- Unit vectors that are orthogonal to a complex line. -/
theorem exists_isFlatFrame {v n : Fin 3 → ℝ} {ν w : ℍ[ℝ]} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hν : ‖ν‖ = 1) (hw1 : ‖w‖ = 1) (hw : imQ v * w = w * imQ n) : ∃ τ, IsFlatFrame v n τ ν w := by
  have h1 : Submodule.span ℝ (Set.range ![ν, imQ v * ν]) ≠ ⊤ := by
    intro h2
    have h3 := finrank_range_le_card (R := ℝ) ![ν, imQ v * ν]
    rw [Set.finrank, h2, finrank_top, Quaternion.finrank_eq_four] at h3
    simp at h3
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 h1)
  have h2 (i : Fin 2) : ⟪![ν, imQ v * ν] i, x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨‖x‖⁻¹ • x, hv, hn, ?_, hν, hw1, ?_, ?_, hw⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  · rw [real_inner_smul_left, real_inner_comm, show ⟪ν, x⟫ = 0 from h2 0, mul_zero]
  · rw [mul_smul_comm, real_inner_smul_left, inner_imQ_mul, real_inner_comm,
      show ⟪imQ v * ν, x⟫ = 0 from h2 1, neg_zero, mul_zero]

/-- The complex lines of a frame are orthogonal. -/
theorem IsFlatFrame.inner_star_mul_eq_zero {v n : Fin 3 → ℝ} {τ ν w a b : ℍ[ℝ]}
    (h : IsFlatFrame v n τ ν w) (ha : imQ v * a = a * imQ n) (hb : imQ v * b = b * imQ n) :
    ⟪star τ * a, star ν * b⟫ = 0 := by
  have h1 := eq_of_mul_imQ_comm h.direction (q := a * star b)
    (by rw [← mul_assoc, ha, mul_assoc, ← star_mul_imQ hb, mul_assoc])
  have h2 : ⟪star τ * a, star ν * b⟫ = ⟪star (a * star b) * τ, ν⟫ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    ring
  have h3 : star (imQ v) = -imQ v := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [h2, h1, star_add, Quaternion.star_smul, h3, Quaternion.star_coe, add_mul, inner_add_left,
    Quaternion.coe_mul_eq_smul, real_inner_smul_left, h.inner_eq, smul_neg, neg_mul, inner_neg_left,
    smul_mul_assoc, real_inner_smul_left, h.inner_mul_eq]
  simp

namespace IsNormalSection

variable (hσ : IsNormalSection he u v Ω σ P B)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) {w : ℍ[ℝ]}
  (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2))
include hσ hn1 hv1 h0 hp hw

include hn hv in
/-- At a zero the normal vectors are complex linear. -/
theorem normalVector_mul_imQ : normalVector e σ p.1 p.2 (w * imQ (direction he u p.2)) =
    -(imQ (v p.1 p.2) * normalVector e σ p.1 p.2 w) := by
  refine ext_inner_right ℝ fun h => ?_
  rw [inner_neg_left, inner_imQ_mul, inner_normalVector, inner_normalVector,
    hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp, inner_neg_right, neg_neg, ← hw, inner_imQ_mul]

variable (hw1 : ‖w‖ = 1)
include hw1

include hn hv in
/-- The derivative at a zero, in a frame. -/
theorem pathDeriv_eq_sub (h : ℍ[ℝ]) : pathDeriv e σ p.1 p.2 h =
    ⟪normalVector e σ p.1 p.2 w, h⟫ • w -
      ⟪imQ (v p.1 p.2) * normalVector e σ p.1 p.2 w, h⟫ • (w * imQ (direction he u p.2)) := by
  have h1 := eq_inner_smul_sub (hn1 p.2) hw1 hw (hσ.imQ_mul_derivMap hn hv h0 h)
  have h3 := hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp hw
  have h4 : ⟪derivMap e σ p h * imQ (direction he u p.2), w⟫ =
      ⟪imQ (v p.1 p.2) * normalVector e σ p.1 p.2 w, h⟫ := by
    rw [← neg_inj, ← inner_neg_left, ← inner_neg_left, ← h3, inner_normalVector, real_inner_comm,
      inner_neg_right, ← inner_mul_imQ]
  rwa [h4, real_inner_comm, ← inner_normalVector, derivMap_apply] at h1

variable {τ : ℍ[ℝ]} (hτ : ‖τ‖ = 1) (hτ1 : ⟪τ, normalVector e σ p.1 p.2 w⟫ = 0)
  (hτ2 : ⟪imQ (v p.1 p.2) * τ, normalVector e σ p.1 p.2 w⟫ = 0)
include hτ hτ1 hτ2

/-- A frame for a flat vortex. -/
theorem isFlatFrame :
    IsFlatFrame (v p.1 p.2) (direction he u p.2) τ (normalVector e σ p.1 p.2 w) w :=
  ⟨hv1 _ _, hn1 p.2, hτ, (hσ.norm_normalVector h0 hp hw).trans hw1, hw1, hτ1, hτ2, hw⟩

include hn hv

/-- The one-forms of the modes of the second type, in a frame. -/
theorem comodeForm_eq (h : ℂ) : comodeForm e (direction he u p.2) σ p.1 p.2
    (h.re • (star τ * w) + h.im • (star τ * w * imQ (direction he u p.2))) =
      h.re • (imQ (v p.1 p.2) * (normalVector e σ p.1 p.2 w * star τ)) +
        h.im • (normalVector e σ p.1 p.2 w * star τ) := by
  have h1 := hσ.isFlatFrame hn1 hv1 h0 hp hw hw1 hτ hτ1 hτ2
  have h2 := hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hp hw hw1
  have h12 : star (imQ (direction he u p.2)) = -imQ (direction he u p.2) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h13 (x : ℍ[ℝ]) : ∑ k, unit k * x * star (pathDeriv e σ p.1 p.2 (unit k)) =
      normalVector e σ p.1 p.2 w * (x * star w) +
        imQ (v p.1 p.2) * normalVector e σ p.1 p.2 w * (x * imQ (direction he u p.2) * star w) := by
    have h14 (k : Fin 4) : unit k * x * star (pathDeriv e σ p.1 p.2 (unit k)) =
        ⟪normalVector e σ p.1 p.2 w, unit k⟫ • unit k * (x * star w) +
          ⟪imQ (v p.1 p.2) * normalVector e σ p.1 p.2 w, unit k⟫ • unit k *
            (x * imQ (direction he u p.2) * star w) := by
      rw [h2 (unit k), star_sub, Quaternion.star_smul, Quaternion.star_smul, star_mul, h12]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, smul_neg, sub_neg_eq_add,
        mul_add]
    simp only [h14, Finset.sum_add_distrib, ← Finset.sum_mul, real_inner_comm (unit _),
      sum_inner_unit_smul]
  simp only [comodeForm, mul_assoc (unit _) _ (imQ (direction he u p.2))]
  rw [h13]
  exact h1.comodeForm_eq h

/-- The spinors of the modes of the second type are conormal. -/
theorem inner_star_normalVector_mul {x a b : ℍ[ℝ]}
    (hx : imQ (v p.1 p.2) * x = x * imQ (direction he u p.2))
    (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2))
    (hb : imQ (v p.1 p.2) * b = b * imQ (direction he u p.2)) :
    ⟪star τ * x, star (normalVector e σ p.1 p.2 a) * b⟫ = 0 := by
  have h1 := hσ.isFlatFrame hn1 hv1 h0 hp hw hw1 hτ hτ1 hτ2
  have h2 (r s : ℝ) : normalVector e σ p.1 p.2 (r • w - s • (w * imQ (direction he u p.2))) =
      r • normalVector e σ p.1 p.2 w -
        s • normalVector e σ p.1 p.2 (w * imQ (direction he u p.2)) := by
    simp only [normalVector, inner_sub_right, real_inner_smul_right, sub_smul,
      Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
  have h3 : star (imQ (v p.1 p.2)) = -imQ (v p.1 p.2) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h4 : imQ (v p.1 p.2) * (b * imQ (direction he u p.2)) =
      b * imQ (direction he u p.2) * imQ (direction he u p.2) := by rw [← mul_assoc, hb]
  rw [eq_inner_smul_sub (hn1 p.2) hw1 hw ha, h2, hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp hw,
    star_sub, Quaternion.star_smul, Quaternion.star_smul, star_neg, star_mul, h3, mul_neg, neg_neg,
    sub_mul, inner_sub_right, smul_mul_assoc, smul_mul_assoc, mul_assoc, hb, real_inner_smul_right,
    real_inner_smul_right, h1.inner_star_mul_eq_zero hx hb, h1.inner_star_mul_eq_zero hx h4]
  simp

end IsNormalSection

end SeibergWitten.VortexSurface
