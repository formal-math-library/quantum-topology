import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Radial extension of homeomorphisms of the sphere

A homeomorphism of the unit sphere of a real normed space extends along rays to a homeomorphism
of the space which preserves norms.
-/

noncomputable section

open Metric Filter Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The map which is homogeneous along rays and agrees with `φ` on the unit sphere. -/
def radialMap (φ : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) : E :=
  if h : x = 0 then 0 else
    ‖x‖ • (φ ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩ : E)

/-- The radial extension keeps the norm. -/
lemma norm_radialMap (φ : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    ‖radialMap φ x‖ = ‖x‖ := by
  unfold radialMap
  split_ifs with h
  · simp [h]
  · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (φ _).2, mul_one]

/-- The radial extension agrees with the map on the sphere. -/
lemma radialMap_coe (φ : sphere (0 : E) 1 → sphere (0 : E) 1) (y : sphere (0 : E) 1) :
    radialMap φ y = φ y := by
  have hy := mem_sphere_zero_iff_norm.1 y.2
  have h0 : (y : E) ≠ 0 := norm_pos_iff.1 (by rw [hy]; exact one_pos)
  rw [radialMap, dif_neg h0]
  simp only [hy, inv_one, one_smul]

/-- The radial extension commutes with non-negative scalars. -/
lemma radialMap_smul (φ : sphere (0 : E) 1 → sphere (0 : E) 1) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    radialMap φ (c • x) = c • radialMap φ x := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp [radialMap]
  by_cases hx : x = 0
  · simp [radialMap, hx]
  have h : c • x ≠ 0 := smul_ne_zero hc'.ne' hx
  have hn : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
  have hv : ‖c • x‖⁻¹ • c • x = ‖x‖⁻¹ • x := by
    rw [hn, smul_smul]
    congr 1
    field_simp
  rw [radialMap, dif_neg h, radialMap, dif_neg hx]
  simp only [hv]
  simp only [hn, mul_smul]

/-- The radial extension of a continuous map is continuous. -/
lemma continuous_radialMap {φ : sphere (0 : E) 1 → sphere (0 : E) 1} (hφ : Continuous φ) :
    Continuous (radialMap φ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have h0 : radialMap φ 0 = 0 := by simp [radialMap]
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm (fun y => (norm_radialMap φ y).le) tendsto_norm_zero
  · refine ContinuousOn.continuousAt ?_ (isOpen_ne.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict {y : E | y ≠ 0} (radialMap φ) = fun y : {y : E | y ≠ 0} =>
        ‖(y : E)‖ • (φ ⟨‖(y : E)‖⁻¹ • (y : E),
          mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm y.2)⟩ : E) := by
      funext y
      exact dif_neg y.2
    rw [heq]
    refine continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (hφ.comp (Continuous.subtype_mk ?_ _)))
    exact (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
      continuous_subtype_val

/-- Radial extensions of inverse maps are inverse. -/
lemma radialMap_radialMap {φ ψ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (h : ∀ y, ψ (φ y) = y) (x : E) : radialMap ψ (radialMap φ x) = x := by
  by_cases hx : x = 0
  · simp [radialMap, hx]
  · conv_lhs => rw [radialMap.eq_1 φ x, dif_neg hx]
    rw [radialMap_smul _ (norm_nonneg x), radialMap_coe, h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x

/-- The radial extension of a homeomorphism of the unit sphere to the whole space. -/
def radialHomeomorph (φ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : E ≃ₜ E where
  toFun := radialMap φ
  invFun := radialMap φ.symm
  left_inv := radialMap_radialMap φ.symm_apply_apply
  right_inv := radialMap_radialMap φ.apply_symm_apply
  continuous_toFun := continuous_radialMap φ.continuous
  continuous_invFun := continuous_radialMap φ.symm.continuous

/-- The radial homeomorphism keeps the norm. -/
@[simp] lemma norm_radialHomeomorph (φ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) :
    ‖radialHomeomorph φ x‖ = ‖x‖ :=
  norm_radialMap φ x

/-- The radial homeomorphism agrees with the map on the sphere. -/
lemma radialHomeomorph_coe (φ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (y : sphere (0 : E) 1) :
    radialHomeomorph φ y = φ y :=
  radialMap_coe φ y

end Port

end
