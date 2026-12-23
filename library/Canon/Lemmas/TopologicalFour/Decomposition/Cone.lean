import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Coning

A homeomorphism of unit spheres extends along the rays to a homeomorphism of the normed spaces
that keeps every norm, so also of the closed unit balls.

* `TopologicalFour.exists_homeomorph_cone`: the extension to the spaces;
* `TopologicalFour.exists_homeomorph_closedBall_of_sphere`: the extension to the unit balls.
-/

open Metric Set Filter
open scoped Topology

namespace TopologicalFour

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

open Classical in
/-- The radial extension of a map of unit spheres, zero at the origin. -/
noncomputable def coneMap (h : sphere (0 : E) 1 → sphere (0 : F) 1) (x : E) : F :=
  if hx : x = 0 then 0 else
    ‖x‖ • (h ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩ : F)

/-- The radial extension keeps norms. -/
theorem norm_coneMap (h : sphere (0 : E) 1 → sphere (0 : F) 1) (x : E) :
    ‖coneMap h x‖ = ‖x‖ := by
  unfold coneMap
  split_ifs with hx
  · simp [hx]
  · simp [norm_smul, mem_sphere_zero_iff_norm.1 (h _).2]

/-- The radial extension extends. -/
theorem coneMap_coe (h : sphere (0 : E) 1 → sphere (0 : F) 1) (x : sphere (0 : E) 1) :
    coneMap h x = h x := by
  have hn : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hx : (x : E) ≠ 0 := fun e => by simp [e] at hn
  simp [coneMap, hx, hn]

/-- The radial extension of a continuous map is continuous. -/
theorem continuous_coneMap {h : sphere (0 : E) 1 → sphere (0 : F) 1} (hh : Continuous h) :
    Continuous (coneMap h) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, show coneMap h 0 = 0 by simp [coneMap]]
    exact squeeze_zero_norm (fun y => (norm_coneMap h y).le) (by
      simpa using (continuous_norm.tendsto (0 : E)))
  · rw [← continuousWithinAt_univ]
    refine (ContinuousOn.continuousWithinAt (s := {0}ᶜ) ?_ hx).mono_of_mem_nhdsWithin
      (by simpa [nhdsWithin_univ] using isOpen_compl_singleton.mem_nhds hx)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hdir : Continuous fun z : ({0}ᶜ : Set E) =>
        (⟨‖(z : E)‖⁻¹ • (z : E), mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) z.2)⟩ :
          sphere (0 : E) 1) := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
        continuous_subtype_val
    refine (continuous_subtype_val.norm.smul (continuous_subtype_val.comp (hh.comp hdir))).congr ?_
    intro z
    simp [coneMap, show (z : E) ≠ 0 from z.2]

/-- The extensions of inverse maps are inverse. -/
theorem coneMap_leftInverse {h : sphere (0 : E) 1 → sphere (0 : F) 1}
    {g : sphere (0 : F) 1 → sphere (0 : E) 1} (hg : Function.LeftInverse g h) :
    Function.LeftInverse (coneMap g) (coneMap h) := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coneMap]
  set u : sphere (0 : E) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩ with hu
  have hne : coneMap h x ≠ 0 := norm_ne_zero_iff.1 (by simpa [norm_coneMap] using hx)
  have hval : coneMap h x = ‖x‖ • (h u : F) := by simp [coneMap, hx, hu]
  have hdir : (⟨‖coneMap h x‖⁻¹ • coneMap h x,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hne)⟩ : sphere (0 : F) 1) = h u := by
    refine Subtype.ext ?_
    show ‖coneMap h x‖⁻¹ • coneMap h x = (h u : F)
    rw [norm_coneMap, hval, inv_smul_smul₀ (norm_ne_zero_iff.2 hx)]
  rw [coneMap, dif_neg hne, hdir, hg, norm_coneMap]
  exact smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x

/-- A homeomorphism of unit spheres extends to one of the spaces that keeps every norm. -/
theorem exists_homeomorph_cone (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    ∃ H : E ≃ₜ F, (∀ x : sphere (0 : E) 1, H x = h x) ∧ ∀ x, ‖H x‖ = ‖x‖ :=
  ⟨{ toFun := coneMap h
     invFun := coneMap h.symm
     left_inv := coneMap_leftInverse h.left_inv
     right_inv := coneMap_leftInverse h.right_inv
     continuous_toFun := continuous_coneMap h.continuous
     continuous_invFun := continuous_coneMap h.symm.continuous },
    coneMap_coe h, norm_coneMap h⟩

/-- A homeomorphism of unit spheres extends to the closed unit balls. -/
theorem exists_homeomorph_closedBall_of_sphere (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    ∃ H : closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1,
      ∀ x : sphere (0 : E) 1, (H ⟨x, sphere_subset_closedBall x.2⟩ : F) = h x := by
  obtain ⟨H, hH, hn⟩ := exists_homeomorph_cone h
  exact ⟨H.subtype fun x => by simp [mem_closedBall, hn], fun x => hH x⟩

end TopologicalFour
