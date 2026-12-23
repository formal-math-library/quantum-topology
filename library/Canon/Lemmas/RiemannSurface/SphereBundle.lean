/-
The trivial family of Riemann spheres over a complex parameter space.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The Riemann sphere times a parameter space

For a complex normed space `E` the projection of `OnePoint ℂ × E` to `E`, read as a map to the
open set of all parameters, is a proper holomorphic submersion with spheres as fibres, and a
holomorphic function of the parameters gives a holomorphic section.

## Main results

* `SphereBundle.isManifold`, `isProperMap_proj`, `mdifferentiable_proj`,
  `surjective_mfderiv_proj`, `hasGenus_fibre`, `mdifferentiable_section`.
-/

open scoped Manifold ContDiff
open TopologicalSpace

noncomputable section

namespace SphereBundle

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The product charts. -/
@[reducible] def chartedSpace : ChartedSpace (ℂ × E) (OnePoint ℂ × E) :=
  prodChartedSpace ℂ (OnePoint ℂ) E E

/-- The projection to the open set of all parameters. -/
def proj (x : OnePoint ℂ × E) : (⊤ : Opens E) := ⟨x.2, trivial⟩

/-- The product is a complex manifold. -/
theorem isManifold :
    let _ := chartedSpace E
    IsManifold 𝓘(ℂ, ℂ × E) ω (OnePoint ℂ × E) := by
  intro _
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod _ _

omit [NormedSpace ℂ E] in
/-- The projection is proper, the sphere being compact. -/
theorem isProperMap_proj : IsProperMap (proj E) :=
  (Homeomorph.Set.univ E).symm.isProperMap.comp isProperMap_snd_of_compactSpace

/-- A parameter as a point of the open set of all parameters depends holomorphically on it. -/
theorem mdifferentiable_mk :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) fun y : E => (⟨y, trivial⟩ : (⊤ : Opens E)) :=
  ((ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id).mdifferentiable (by simp)

/-- The inclusion of the open set of all parameters is holomorphic. -/
theorem mdifferentiable_val :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) fun y : (⊤ : Opens E) => (y : E) :=
  (contMDiff_subtype_val (n := ω)).mdifferentiable (by simp)

/-- The projection is holomorphic. -/
theorem mdifferentiable_proj :
    let _ := chartedSpace E
    MDifferentiable 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) (proj E) := by
  intro _
  rw [modelWithCornersSelf_prod]
  exact (mdifferentiable_mk E).comp mdifferentiable_snd

/-- The projection is a submersion. -/
theorem surjective_mfderiv_proj (x : OnePoint ℂ × E) :
    let _ := chartedSpace E
    Function.Surjective (mfderiv 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) (proj E) x) := by
  intro _
  have hid := mfderiv_comp (⟨x.2, trivial⟩ : (⊤ : Opens E)) (mdifferentiable_mk E x.2)
    (mdifferentiable_val E _)
  have hsurj : Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E)
      (fun y : E => (⟨y, trivial⟩ : (⊤ : Opens E))) x.2) := by
    intro v
    refine ⟨mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : (⊤ : Opens E) => (y : E)) ⟨x.2, trivial⟩ v, ?_⟩
    have := DFunLike.congr_fun hid v
    erw [mfderiv_id] at this
    exact this.symm
  rw [modelWithCornersSelf_prod]
  erw [mfderiv_comp x (mdifferentiable_mk E x.2) (mdifferentiable_snd x), mfderiv_snd]
  exact hsurj.comp fun v => ⟨(0, v), rfl⟩

omit [NormedSpace ℂ E] in
/-- The fibres are spheres. -/
theorem hasGenus_fibre (b : (⊤ : Opens E)) : Surface.HasGenus {x // proj E x = b} 0 :=
  hasGenus_zero_of_homeomorph
    { toFun := fun x => x.1.1
      invFun := fun z => ⟨(z, b.1), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (congrArg Subtype.val x.2.symm))
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }

/-- A holomorphic function of the parameters is a holomorphic section. -/
theorem mdifferentiable_section (c : E →L[ℂ] ℂ) :
    let _ := chartedSpace E
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ × E)
      fun b : (⊤ : Opens E) => ((c b.1 : OnePoint ℂ), b.1) := by
  intro _
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => (z : OnePoint ℂ)) := by
    intro z
    rw [mdifferentiableAt_iff]
    refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
    have he : extChartAt 𝓘(ℂ) (z : OnePoint ℂ) ∘ (fun z : ℂ => (z : OnePoint ℂ)) ∘
        (extChartAt 𝓘(ℂ) z).symm = id := by
      funext w
      simp [extChartAt, chartAt, ChartedSpace.chartAt, chartZero_coe]
    simp only [writtenInExtChartAt, he]
    exact differentiableWithinAt_id
  rw [modelWithCornersSelf_prod]
  exact (hc.comp ((c.contMDiff (n := ω)).mdifferentiable (by simp) |>.comp
    (mdifferentiable_val E))).prodMk (mdifferentiable_val E)

end SphereBundle

end
