/-
Charts of open pieces and almost conformal maps on them.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Open pieces of a surface

A coordinate of an open piece of a surface is one of the surface, and a map which is almost
conformal on the piece is so there on the surface.

## Main results

* `StableMappingClass.Recon.lift_openEmbedding_mem_maximalAtlas`.
* `StableMappingClass.Recon.contMDiffAt_and_hasDilatationLE_of_comp_embedding`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {A Z M : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] [RiemannSurface A]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] [TopologicalSpace M]
  [ChartedSpace ℂ M] [RiemannSurface M]

/-- A coordinate of an open piece is a coordinate of the surface. -/
theorem lift_openEmbedding_mem_maximalAtlas [Nonempty A] {f : A → Z}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (he : IsOpenEmbedding f)
    {φ : OpenPartialHomeomorph A ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω A) :
    φ.lift_openEmbedding he ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Z := by
  set ψ := φ.lift_openEmbedding he
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ ψ.source := by
    refine (((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).comp
      ((mdifferentiableOn_invFun hf he).mono (image_subset_range f φ.source)) ?_).congr ?_
    · rintro _ ⟨a, ha, rfl⟩
      rwa [mem_preimage, leftInverse_invFun he.injective a]
    · rintro _ ⟨a, ha, rfl⟩
      rw [comp_apply, leftInverse_invFun he.injective a]
      simp only [ψ, OpenPartialHomeomorph.lift_openEmbedding_toFun, he.injective.extend_apply]
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn ψ.open_source hd)
    (contMDiffOn_omega_of_mdifferentiableOn ψ.open_target
      (hf.comp_mdifferentiableOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp))))

omit [RiemannSurface M] in
/-- A map which is almost conformal on an open piece is so at its points in the surface. -/
theorem contMDiffAt_and_hasDilatationLE_of_comp_embedding {f : A → Z} {h : Z → M} {a : A}
    {ε : ℝ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (he : IsOpenEmbedding f)
    (hh : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h ∘ f) a) (hd : HasDilatationLE (h ∘ f) {a} ε) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h (f a) ∧ HasDilatationLE h {f a} ε := by
  have : Nonempty A := ⟨a⟩
  set q := invFun f
  have hn : range f ∈ 𝓝 (f a) := he.isOpen_range.mem_nhds (mem_range_self a)
  have hq : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q (f a) :=
    (mdifferentiableOn_invFun hf he).mdifferentiableAt hn
  have hqa : q (f a) = a := leftInverse_invFun he.injective a
  have hqR : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 q (f a) :=
    (((contMDiffOn_real_of_mdifferentiableOn he.isOpen_range (mdifferentiableOn_invFun hf he))
      ).of_le (by exact_mod_cast le_top)).contMDiffAt hn
  have heq : h =ᶠ[𝓝 (f a)] (h ∘ f) ∘ q := by
    filter_upwards [hn] with y ⟨b, hb⟩
    simp only [q, comp_apply, ← hb, leftInverse_invFun he.injective b]
  rw [← hqa] at hh
  refine ⟨(hh.comp (f a) hqR).congr_of_eventuallyEq heq, fun y hy L hL => ?_⟩
  obtain rfl : y = f a := hy
  have hdq : HasDilatationLE q {f a} 0 := hasDilatationLE_of_leftInverse (g := f) le_rfl
    (fun z hz => by rw [hz]; exact hq) (fun z _ => hf _) fun z hz => by
      rw [hz]
      filter_upwards [hn] with y ⟨b, hb⟩
      simp only [q, comp_apply, ← hb, leftInverse_invFun he.injective b, id_eq]
  have h2 := HasDilatationLE.comp (k := h ∘ f) (δ := ε)
    (by rw [image_singleton, hqa]; exact hd) hdq
    (fun z hz => by rw [hz]; exact hqR.mdifferentiableAt one_ne_zero)
    (fun z hz => by rw [hz]; exact hh.mdifferentiableAt one_ne_zero) (by simp)
  rw [heq.mfderiv_eq] at hL
  simpa using h2 (f a) rfl L hL

end StableMappingClass.Recon
