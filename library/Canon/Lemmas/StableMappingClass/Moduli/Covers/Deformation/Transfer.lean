/-
Reading a map through holomorphic coordinates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Dilatation of a map read in holomorphic coordinates

If a map is, through holomorphic coordinates, a map of small dilatation, it has that dilatation.

## Main results

* `mdifferentiableOn_symm_of_holomorphic`.
* `contMDiffAt_hasDilatationLE_of_coordinates`.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y X' Y' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X']
  [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [RiemannSurface Y']

/-- A holomorphic open partial homeomorphism of Riemann surfaces has a holomorphic inverse. -/
theorem mdifferentiableOn_symm_of_holomorphic {π : OpenPartialHomeomorph X Y}
    (hπ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π π.source) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π.symm π.target :=
  RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn π.open_source π.open_target hπ
    π.bijOn ⟨fun _ hx => π.left_inv hx, fun _ hy => π.right_inv hy⟩ π.continuousOn_symm

/-- A holomorphic map is continuously differentiable over the reals at each point. -/
theorem contMDiffAt_real_of_holomorphic {φ : X → Y} {S : Set X} (hS : IsOpen S)
    (hφ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ S) {x : X} (hx : x ∈ S) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ x :=
  ((contMDiffOn_real_of_mdifferentiableOn hS hφ).of_le (by exact_mod_cast le_top)).contMDiffAt
    (hS.mem_nhds hx)

/-- A map that is, through holomorphic coordinates, a continuously differentiable map of small
dilatation is one. -/
theorem contMDiffAt_hasDilatationLE_of_coordinates {π : OpenPartialHomeomorph X Y}
    {π' : OpenPartialHomeomorph X' Y'} (hπ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π π.source)
    (hπ' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π' π'.source) {A : X → X'} {h : Y → Y'} {x : X}
    (hx : x ∈ π.source) (hAx : A x ∈ π'.source)
    (hA : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 A x) (he : h ∘ π =ᶠ[𝓝 x] π' ∘ A) {ε : ℝ}
    (hdil : HasDilatationLE A {x} ε) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h (π x) ∧ HasDilatationLE h {π x} ε := by
  have hε : 0 ≤ ε := hdil.nonneg (singleton_nonempty x)
  have hπs := mdifferentiableOn_symm_of_holomorphic hπ
  have hπs' := mdifferentiableOn_symm_of_holomorphic hπ'
  have hy : π x ∈ π.target := π.map_source hx
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π.symm (π x) :=
    contMDiffAt_real_of_holomorphic π.open_target hπs hy
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π' (A x) :=
    contMDiffAt_real_of_holomorphic π'.open_source hπ' hAx
  have hA' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 A (π.symm (π x)) := by rwa [π.left_inv hx]
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (A ∘ π.symm) (π x) := hA'.comp _ h1
  have hev : h =ᶠ[𝓝 (π x)] π' ∘ A ∘ π.symm := by
    have ht : Tendsto π.symm (𝓝 (π x)) (𝓝 x) := by
      simpa [π.left_inv hx] using (π.continuousAt_symm hy).tendsto
    filter_upwards [ht.eventually he, π.open_target.mem_nhds hy] with y hy' hyt
    simpa [π.right_inv hyt] using hy'
  refine ⟨(ContMDiffAt.comp _ (by simpa [π.left_inv hx] using h2) hcomp).congr_of_eventuallyEq
    hev, fun y hy' L hL => ?_⟩
  rw [mem_singleton_iff] at hy'
  subst hy'
  have k1 : HasDilatationLE π.symm {π x} 0 :=
    hasDilatationLE_of_leftInverse (g := π) le_rfl
      (fun y hy' => by
        obtain rfl := mem_singleton_iff.1 hy'
        exact hπs.mdifferentiableAt (π.open_target.mem_nhds hy))
      (fun y hy' => by
        obtain rfl := mem_singleton_iff.1 hy'
        rw [π.left_inv hx]
        exact hπ.mdifferentiableAt (π.open_source.mem_nhds hx))
      fun y hy' => by
        obtain rfl := mem_singleton_iff.1 hy'
        filter_upwards [π.open_target.mem_nhds hy] with z hz using π.right_inv hz
  have k2 : HasDilatationLE π' {A x} 0 :=
    hasDilatationLE_of_leftInverse (g := π'.symm) le_rfl
      (fun y hy' => by
        obtain rfl := mem_singleton_iff.1 hy'
        exact hπ'.mdifferentiableAt (π'.open_source.mem_nhds hAx))
      (fun y hy' => by
        obtain rfl := mem_singleton_iff.1 hy'
        exact hπs'.mdifferentiableAt (π'.open_target.mem_nhds (π'.map_source hAx)))
      fun y hy' => by
        obtain rfl := mem_singleton_iff.1 hy'
        filter_upwards [π'.open_source.mem_nhds hAx] with z hz using π'.left_inv hz
  have k3 := HasDilatationLE.comp (k := A) (h := π.symm) (K := {π x}) (δ := ε) (ε := 0)
    (by rwa [image_singleton, π.left_inv hx]) k1
    (fun y hy' => by
      obtain rfl := mem_singleton_iff.1 hy'
      exact h1.mdifferentiableAt one_ne_zero)
    (fun y hy' => by
      obtain rfl := mem_singleton_iff.1 hy'
      exact hA'.mdifferentiableAt one_ne_zero) (by simp)
  have k4 := HasDilatationLE.comp (k := π') (h := A ∘ π.symm) (K := {π x})
    (δ := 0) (ε := (0 + ε) / (1 - 0 * ε))
    (by rwa [image_singleton, comp_apply, π.left_inv hx]) k3
    (fun y hy' => by
      obtain rfl := mem_singleton_iff.1 hy'
      exact hcomp.mdifferentiableAt one_ne_zero)
    (fun y hy' => by
      obtain rfl := mem_singleton_iff.1 hy'
      rw [comp_apply, π.left_inv hx]
      exact h2.mdifferentiableAt one_ne_zero) (by simp)
  have k5 := (k4.mono Subset.rfl (ε' := ε) (by simp)) (π x) rfl L (hL.trans hev.mfderiv_eq)
  exact k5

end StableMappingClass.Moduli
