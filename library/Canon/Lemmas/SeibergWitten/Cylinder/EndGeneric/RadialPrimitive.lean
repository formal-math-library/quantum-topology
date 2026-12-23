/-
Radial primitives.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial primitives

A one-form on a convex set has a primitive along the rays from a point.
-/

open Set
open scoped ContDiff

namespace ConvexPrimitive

/-- A function with prescribed derivative along the rays from a point of a convex open set. -/
theorem exists_radial_primitive {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F}
    (hS : Convex ℝ S) (hSo : IsOpen S) {q : F} (hq : q ∈ S) {α : F → F →L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ∞ α S) (c₀ : ℝ) :
    ∃ k : F → ℝ, ContDiffOn ℝ ∞ k S ∧ k q = c₀ ∧
      ∀ y ∈ S, fderiv ℝ k y (y - q) = α y (y - q) := by
  set g : F × ℝ → ℝ := fun z => α (q + z.2 • (z.1 - q)) (z.1 - q)
  have hg : ContDiffOn ℝ ∞ g (S ×ˢ Icc (0 : ℝ) 1) :=
    (hα.comp (by fun_prop : ContDiff ℝ ∞ fun z : F × ℝ => q + z.2 • (z.1 - q)).contDiffOn
      fun z hz => hS.add_smul_sub_mem hq hz.1 hz.2).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  set k : F → ℝ := fun y => c₀ + ∫ t in (0 : ℝ)..1, g (y, t)
  have hk : ContDiffOn ℝ ∞ k S :=
    contDiffOn_const.add (contDiffOn_parametric_integral hS hSo.uniqueDiffOn hg)
  refine ⟨k, hk, by simp [k, g], fun y hy => ?_⟩
  set h : ℝ → ℝ := fun t => α (q + t • (y - q)) (y - q)
  set T : Set ℝ := {t | q + t • (y - q) ∈ S}
  have hT : IsOpen T := hSo.preimage (by fun_prop)
  have hIcc : Icc (0 : ℝ) 1 ⊆ T := fun t ht => hS.add_smul_sub_mem hq hy ht
  have hc : ContinuousOn h T := (hα.continuousOn.comp
    (by fun_prop : Continuous fun t : ℝ => q + t • (y - q)).continuousOn fun t ht => ht).clm_apply
      continuousOn_const
  have h1 : HasDerivAt (fun σ => ∫ t in (0 : ℝ)..σ, h t) (h 1) 1 :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc.mono hIcc).intervalIntegrable_of_Icc zero_le_one)
      (hc.stronglyMeasurableAtFilter hT 1 (hIcc ⟨zero_le_one, le_rfl⟩))
      (hc.continuousAt (hT.mem_nhds (hIcc ⟨zero_le_one, le_rfl⟩)))
  have hkσ : (fun σ : ℝ => k (q + σ • (y - q))) = fun σ => c₀ + ∫ t in (0 : ℝ)..σ, h t := by
    funext σ
    simp only [k, g, h, add_sub_cancel_left, smul_smul, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
    simp only [mul_comm _ σ]
    rw [intervalIntegral.mul_integral_comp_mul_left
      (f := fun t => α (q + t • (y - q)) (y - q)) σ]
    simp
  have hline : HasDerivAt (fun σ : ℝ => q + σ • (y - q)) (y - q) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (y - q)).const_add q
  have h2 : HasDerivAt (fun σ : ℝ => k (q + σ • (y - q))) (fderiv ℝ k y (y - q)) 1 := by
    refine HasFDerivAt.comp_hasDerivAt (l := k) (1 : ℝ) ?_ hline
    simpa using ((hk.contDiffAt (hSo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  rw [hkσ] at h2
  simpa [h] using h2.unique (h1.const_add c₀)

end ConvexPrimitive
