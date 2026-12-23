/-
The Alexander trick: radial extension of a homeomorphism of the unit sphere.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Radial extension of homeomorphisms of the unit sphere (Alexander trick)

Let `E` be a real normed space. A homeomorphism `f` of the unit sphere of `E` extends to a
homeomorphism `Homeomorph.radialExtension f` of the whole space `E` by coning:
`x ↦ ‖x‖ • f (‖x‖⁻¹ • x)` for `x ≠ 0`, and `0 ↦ 0`. The extension preserves the norm, so it
restricts to a homeomorphism `Homeomorph.radialExtensionClosedBall f` of the closed unit ball.

Since the closed unit ball of `ℂ × ℝ` (with the sup norm) is the cylinder `D² × [-1, 1]`, the same
statement serves discs, balls and cylinders.
-/

open Metric Set Topology
open scoped Classical

noncomputable section

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit vector in the direction of a nonzero vector `x`, as a point of the unit sphere. -/
def unitDir (x : E) (hx : x ≠ 0) : sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

/-- The radial (cone) extension to the whole space of a self-map `f` of the unit sphere:
`x ↦ ‖x‖ • f (‖x‖⁻¹ • x)`, and `0 ↦ 0`. -/
def radialFun (f : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) : E :=
  if hx : x = 0 then 0 else ‖x‖ • (f (unitDir x hx) : E)

/-- The radial extension fixes the origin. -/
theorem radialFun_zero (f : sphere (0 : E) 1 → sphere (0 : E) 1) : radialFun f 0 = 0 := by
  simp [radialFun]

/-- The radial extension preserves the norm. -/
theorem norm_radialFun (f : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    ‖radialFun f x‖ = ‖x‖ := by
  unfold radialFun
  split_ifs with hx
  · simp [hx]
  · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (f (unitDir x hx)).2, mul_one]

/-- On the unit sphere the radial extension of `f` is `f`. -/
theorem radialFun_of_mem_sphere (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : sphere (0 : E) 1) : radialFun f (x : E) = f x := by
  have hx : (x : E) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.1 x.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  unfold radialFun
  rw [dif_neg hx, h1, one_smul]
  congr 2
  apply Subtype.ext
  simp [unitDir, h1]

/-- The radial extension of a continuous self-map of the unit sphere is continuous. -/
theorem continuous_radialFun {f : sphere (0 : E) 1 → sphere (0 : E) 1} (hf : Continuous f) :
    Continuous (radialFun f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, radialFun_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_radialFun]
    exact tendsto_norm_zero
  · have hopen : IsOpen {y : E | y ≠ 0} := isOpen_ne
    have hcont : ContinuousOn (fun y : E => ‖y‖⁻¹ • y) {y : E | y ≠ 0} := by
      apply ContinuousOn.smul
      · exact (continuous_norm.continuousOn).inv₀ (fun y hy => norm_ne_zero_iff.2 hy)
      · exact continuousOn_id
    have key : ContinuousOn (radialFun f) {y : E | y ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h2 : Continuous (fun y : {y : E | y ≠ 0} => unitDir (y : E) y.2) := by
        apply Continuous.subtype_mk
        exact continuousOn_iff_continuous_domRestrict.1 hcont
      have h3 : Continuous
          (fun y : {y : E | y ≠ 0} => ‖(y : E)‖ • (f (unitDir (y : E) y.2) : E)) :=
        (continuous_norm.comp continuous_subtype_val).smul
          (continuous_subtype_val.comp (hf.comp h2))
      convert h3 using 1
      ext y
      have hy : (y : E) ≠ 0 := y.2
      simp [Set.domRestrict, radialFun, hy]
    exact key.continuousAt (hopen.mem_nhds hx)

/-- Radial extension is compatible with composition. -/
theorem radialFun_comp (f g : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    radialFun f (radialFun g x) = radialFun (f ∘ g) x := by
  by_cases hx : x = 0
  · simp [hx, radialFun_zero]
  · have hgx : radialFun g x ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_radialFun]
      exact norm_ne_zero_iff.2 hx
    have hn : ‖radialFun g x‖ = ‖x‖ := norm_radialFun g x
    have hu : unitDir (radialFun g x) hgx = g (unitDir x hx) := by
      apply Subtype.ext
      simp only [unitDir]
      rw [hn]
      simp only [radialFun, dif_neg hx]
      rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
      rfl
    conv_lhs => rw [radialFun, dif_neg hgx, hu, hn]
    simp [radialFun, hx]

/-- The radial extension of the identity is the identity. -/
theorem radialFun_id (x : E) : radialFun (id : sphere (0 : E) 1 → sphere (0 : E) 1) x = x := by
  by_cases hx : x = 0
  · simp [hx, radialFun_zero]
  · simp only [radialFun, dif_neg hx, id, unitDir]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- **Alexander trick.** A homeomorphism of the unit sphere of a real normed space extends, by
coning, to a homeomorphism of the whole space which preserves the norm. -/
def radialExtension (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : E ≃ₜ E where
  toFun := radialFun f
  invFun := radialFun f.symm
  left_inv x := by
    rw [radialFun_comp]
    have : (f.symm ∘ f : sphere (0 : E) 1 → sphere (0 : E) 1) = id := by
      ext y; simp
    rw [this, radialFun_id]
  right_inv x := by
    rw [radialFun_comp]
    have : (f ∘ f.symm : sphere (0 : E) 1 → sphere (0 : E) 1) = id := by
      ext y; simp
    rw [this, radialFun_id]
  continuous_toFun := continuous_radialFun f.continuous
  continuous_invFun := continuous_radialFun f.symm.continuous

/-- The radial extension of a homeomorphism of the unit sphere preserves the norm. -/
theorem norm_radialExtension (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) :
    ‖radialExtension f x‖ = ‖x‖ :=
  norm_radialFun f x

/-- On the unit sphere the radial extension of `f` is `f`. -/
theorem radialExtension_of_mem_sphere (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : sphere (0 : E) 1) : radialExtension f (x : E) = f x :=
  radialFun_of_mem_sphere f x

/-- **Alexander trick** for the closed unit ball: a homeomorphism of the unit sphere extends to
a homeomorphism of the closed unit ball. -/
def radialExtensionClosedBall (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
  (radialExtension f).subtype (fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_radialExtension])

/-- The underlying point of the image under the extension to the closed ball. -/
theorem coe_radialExtensionClosedBall (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) :
    (radialExtensionClosedBall f x : E) = radialExtension f (x : E) :=
  rfl

end Homeomorph
