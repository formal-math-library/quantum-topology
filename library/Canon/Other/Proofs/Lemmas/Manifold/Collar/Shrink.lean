import Canon.Other.Proofs.Lemmas.Manifold.Cylinder

/-!
# Shrinking collars

For `δ > 0` the half line maps by a local diffeomorphism onto `[0, δ)`, by a map which is the
identity near `0`. Precomposing a collar with it moves the collar into any neighbourhood of its
zero section without changing its germ.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology

noncomputable section

namespace Canon.Manifold

/-- The shrinking map `[0, ∞) → [0, δ)`. -/
def shrinkCoord (δ : ℝ) (z : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk (2 * δ * collarProfile (halfLineCoord z / (2 * δ)))

variable {δ : ℝ}

theorem halfLineCoord_shrinkCoord (hδ : 0 < δ) (z : EuclideanHalfSpace 1) :
    halfLineCoord (shrinkCoord δ z) = 2 * δ * collarProfile (halfLineCoord z / (2 * δ)) := by
  rw [shrinkCoord, halfLineCoord_mk, max_eq_left]
  exact mul_nonneg (by linarith)
    (collarProfile_nonneg (div_nonneg (halfLineCoord_nonneg z) (by linarith)))

theorem halfLineCoord_shrinkCoord_lt (hδ : 0 < δ) (z : EuclideanHalfSpace 1) :
    halfLineCoord (shrinkCoord δ z) < δ := by
  rw [halfLineCoord_shrinkCoord hδ]
  calc 2 * δ * collarProfile (halfLineCoord z / (2 * δ)) < 2 * δ * (1 / 2) :=
        mul_lt_mul_of_pos_left (collarProfile_lt_half _) (by linarith)
    _ = δ := by ring

/-- Shrinking is the identity near zero. -/
theorem shrinkCoord_of_le (hδ : 0 < δ) {z : EuclideanHalfSpace 1}
    (hz : halfLineCoord z ≤ δ / 8) : shrinkCoord δ z = z := by
  apply halfLineCoord_injective
  rw [halfLineCoord_shrinkCoord hδ, collarProfile_of_le]
  · field_simp
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem shrinkCoord_zero (hδ : 0 < δ) : shrinkCoord δ 0 = 0 :=
  shrinkCoord_of_le hδ (by simp [halfLineCoord_zero]; linarith)

theorem shrinkCoord_injective (hδ : 0 < δ) : Injective (shrinkCoord δ) := fun a b h ↦ by
  have h := congrArg halfLineCoord h
  rw [halfLineCoord_shrinkCoord hδ, halfLineCoord_shrinkCoord hδ] at h
  have h := strictMono_collarProfile.injective (mul_left_cancel₀ (by linarith) h)
  exact halfLineCoord_injective ((div_left_inj' (by linarith)).1 h)

/-- The shrinking map as a partial diffeomorphism onto `[0, δ)`. -/
def shrinkPartialDiffeomorph (hδ : 0 < δ) :
    PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) ∞ where
  toFun := shrinkCoord δ
  invFun z := halfLineMk (2 * δ * collarProfileInv (halfLineCoord z / (2 * δ)))
  source := univ
  target := {z | halfLineCoord z < δ}
  map_source' z _ := halfLineCoord_shrinkCoord_lt hδ z
  map_target' _ _ := mem_univ _
  left_inv' z _ := by
    rw [halfLineCoord_shrinkCoord hδ, mul_div_cancel_left₀ _ (by linarith),
      collarProfileInv_profile, mul_div_cancel₀ _ (by linarith), halfLineMk_coord]
  right_inv' z hz := by
    have h₀ : 0 ≤ halfLineCoord z / (2 * δ) := div_nonneg (halfLineCoord_nonneg z) (by linarith)
    have h₁ : halfLineCoord z / (2 * δ) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have : halfLineCoord z < δ := hz
      linarith
    apply halfLineCoord_injective
    rw [halfLineCoord_shrinkCoord hδ, halfLineCoord_mk,
      max_eq_left (mul_nonneg (by linarith) (collarProfileInv_nonneg h₀ h₁)),
      mul_div_cancel_left₀ _ (by linarith), collarProfile_profileInv h₁,
      mul_div_cancel₀ _ (by linarith)]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_halfLineCoord continuous_const
  contMDiffOn_toFun := by
    have h : ContDiff ℝ ∞ fun s : ℝ ↦ 2 * δ * collarProfile (s / (2 * δ)) :=
      contDiff_const.mul (contDiff_collarProfile.comp (contDiff_id.div_const _))
    exact contMDiffOn_halfLineMk.comp (h.contMDiff.comp contMDiff_halfLineCoord).contMDiffOn
      fun z _ ↦ mul_nonneg (by linarith)
        (collarProfile_nonneg (div_nonneg (halfLineCoord_nonneg z) (by linarith)))
  contMDiffOn_invFun := by
    have hlt : ∀ z : EuclideanHalfSpace 1, halfLineCoord z < δ →
        halfLineCoord z / (2 * δ) < 1 / 2 := fun z hz ↦ by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 2 * δ * collarProfileInv (s / (2 * δ))) (Iio δ) :=
      contDiffOn_const.mul (contDiffOn_collarProfileInv.comp (contDiff_id.div_const _).contDiffOn
        fun s hs ↦ show s / (2 * δ) < 1 / 2 by
          rw [div_lt_iff₀ (by linarith)]; linarith [show s < δ from hs])
    exact contMDiffOn_halfLineMk.comp
      (h.contMDiffOn.comp contMDiff_halfLineCoord.contMDiffOn fun z hz ↦ hz)
      fun z hz ↦ mul_nonneg (by linarith) (collarProfileInv_nonneg
        (div_nonneg (halfLineCoord_nonneg z) (by linarith)) (hlt z hz))

theorem isLocalDiffeomorph_shrinkCoord (hδ : 0 < δ) :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (shrinkCoord δ) :=
  fun z ↦ ⟨shrinkPartialDiffeomorph hδ, mem_univ z, fun _ _ ↦ rfl⟩

end Canon.Manifold
