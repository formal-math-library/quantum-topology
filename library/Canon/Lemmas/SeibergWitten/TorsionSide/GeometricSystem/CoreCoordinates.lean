/-
Polar coordinates around the core of an open solid torus.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic
import Canon.Lemmas.Port.Manifold.Cylinder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coordinates of a torus end around a circle

The open solid torus less its core is the thickened torus, by `((a, z), t) ↦ (a, e⁻ᵗ z)`: the
coordinate grows towards the core.

## Main definitions

* `SeibergWitten.TorsionSide.coreCoordinates`

## Main results

* `SeibergWitten.TorsionSide.isLocalDiffeomorph_coreCoordinates`
* `SeibergWitten.TorsionSide.range_coreCoordinates`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- Coordinates of the solid torus less its core, the last one growing towards the core. -/
def coreCoordinates : C(Torus × ℝ, Circle × ℂ) :=
  ⟨fun p => (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ)), by fun_prop⟩

theorem norm_snd_coreCoordinates (p : Torus × ℝ) :
    ‖(coreCoordinates p).2‖ = Real.exp (-p.2) := by
  simp [coreCoordinates, Circle.norm_coe, Complex.norm_exp]

theorem snd_coreCoordinates_ne_zero (p : Torus × ℝ) : (coreCoordinates p).2 ≠ 0 := fun h =>
  (Real.exp_pos (-p.2)).ne' (by rw [← norm_snd_coreCoordinates, h, norm_zero])

open Classical in
/-- The direction of a complex number. -/
private def direction (w : ℂ) : Circle :=
  if h : w = 0 then 1 else
    ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h)⟩

private theorem coe_direction {w : ℂ} (h : w ≠ 0) : (direction w : ℂ) = ‖w‖⁻¹ • w := by
  simp [direction, h]

private theorem contMDiffAt_direction {w : ℂ} (h : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ direction w := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hs : ∀ u : U, ‖(u : ℂ)‖⁻¹ • (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) u.2)
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun u : U => ‖(u : ℂ)‖⁻¹ • (u : ℂ) := by
    intro u
    refine (contMDiffAt_subtype_iff (f := fun v : ℂ => ‖v‖⁻¹ • v) (x := u)).2 ?_
    exact (((contDiffAt_norm ℝ u.2).inv (norm_ne_zero_iff.2 u.2)).smul
      contDiffAt_id).contMDiffAt
  have h' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ fun u : U => direction u := by
    refine (hsm.codRestrict_sphere hs).congr fun u => Subtype.ext ?_
    exact coe_direction u.2
  exact (contMDiffAt_subtype_iff (U := U) (f := direction) (x := ⟨w, h⟩)).1 (h' ⟨w, h⟩)

private theorem direction_smul (z : Circle) {r : ℝ} (hr : 0 < r) :
    direction (r • (z : ℂ)) = z := by
  refine Subtype.ext ?_
  rw [coe_direction (smul_ne_zero hr.ne' z.coe_ne_zero), norm_smul, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The thickened torus and the solid torus less its core. -/
private def coreDiffeomorph :
    PartialDiffeomorph endModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Torus × ℝ) (Circle × ℂ) ∞ where
  toFun := coreCoordinates
  invFun q := ((q.1, direction q.2), -Real.log ‖q.2‖)
  source := univ
  target := {q | q.2 ≠ 0}
  map_source' p _ := snd_coreCoordinates_ne_zero p
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · exact direction_smul p.1.2 (Real.exp_pos _)
    · show -Real.log ‖(coreCoordinates p).2‖ = p.2
      rw [norm_snd_coreCoordinates, Real.log_exp, neg_neg]
  right_inv' q hq := by
    refine Prod.ext rfl ?_
    show Real.exp (- -Real.log ‖q.2‖) • (direction q.2 : ℂ) = q.2
    rw [neg_neg, Real.exp_log (norm_pos_iff.2 hq), coe_direction hq, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
  open_source := isOpen_univ
  open_target := isOpen_ne_fun continuous_snd continuous_const
  contMDiffOn_toFun := by
    refine ContMDiff.contMDiffOn (ContMDiff.prodMk ?_ ?_)
    · exact contMDiff_fst.comp contMDiff_fst
    · have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => Real.exp (-q.1) • q.2 :=
        (Real.contDiff_exp.comp contDiff_fst.neg).smul contDiff_snd
      exact h.contMDiff.comp
        (contMDiff_snd.prodMk_space
          (contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)))
  contMDiffOn_invFun q hq := by
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk (contMDiffAt_fst.prodMk ?_) ?_)
    · exact (contMDiffAt_direction hq).comp q contMDiffAt_snd
    · have h : ContDiffAt ℝ ∞ (fun v : ℂ => -Real.log ‖v‖) q.2 :=
        ((contDiffAt_norm ℝ hq).log (norm_ne_zero_iff.2 hq)).neg
      exact h.contMDiffAt.comp q contMDiffAt_snd

theorem isLocalDiffeomorph_coreCoordinates :
    IsLocalDiffeomorph endModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ coreCoordinates :=
  fun p => ⟨coreDiffeomorph, mem_univ p, fun _ _ => rfl⟩

theorem injective_coreCoordinates : Function.Injective coreCoordinates := fun _ _ h =>
  coreDiffeomorph.toPartialEquiv.injOn (mem_univ _) (mem_univ _) h

theorem isOpenEmbedding_coreCoordinates : Topology.IsOpenEmbedding coreCoordinates :=
  isLocalDiffeomorph_coreCoordinates.isOpenEmbedding' injective_coreCoordinates

/-- The range is the solid torus less its core. -/
theorem range_coreCoordinates : range coreCoordinates = {q | q.2 ≠ 0} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact snd_coreCoordinates_ne_zero p
  · intro hq
    exact ⟨_, coreDiffeomorph.toPartialEquiv.right_inv hq⟩

/-- The closed half goes onto the unit disc bundle less the core. -/
theorem image_coreCoordinates_nonneg :
    coreCoordinates '' {p | 0 ≤ p.2} = {q | q.2 ≠ 0 ∧ ‖q.2‖ ≤ 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨snd_coreCoordinates_ne_zero p, ?_⟩
    rw [norm_snd_coreCoordinates]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hp)
  · rintro ⟨hq, hle⟩
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
    rw [norm_snd_coreCoordinates, Real.exp_le_one_iff, neg_nonpos] at hle
    exact ⟨p, hle, rfl⟩

/-- The open half goes onto the open unit disc bundle less the core. -/
theorem image_coreCoordinates_pos :
    coreCoordinates '' {p | 0 < p.2} = {q | q.2 ≠ 0 ∧ ‖q.2‖ < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨snd_coreCoordinates_ne_zero p, ?_⟩
    rw [norm_snd_coreCoordinates]
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hp)
  · rintro ⟨hq, hlt⟩
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
    rw [norm_snd_coreCoordinates, Real.exp_lt_one_iff, neg_lt_zero] at hlt
    exact ⟨p, hlt, rfl⟩

end SeibergWitten.TorsionSide

end
