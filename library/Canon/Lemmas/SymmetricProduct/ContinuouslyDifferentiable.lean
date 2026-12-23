/-
The quotient map onto the symmetric product of a Riemann surface is continuously differentiable.
-/
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The quotient map onto the symmetric product is continuously differentiable

In the chart given by a chart of the surface the quotient map sends a tuple to the coefficients of
a product of linear factors, which are polynomials in the coordinates of the entries.

## Main result

* `SymmetricProductSpace.contMDiff_mk`: the quotient map is of class `C¹`.
-/

open Polynomial Topology
open scoped Manifold ContDiff

/-- The coefficients of a finite product of polynomials are `C^n` functions of a parameter where
the coefficients of the factors are. -/
theorem Polynomial.contDiffAt_coeff_prod {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E} {n : ℕ∞ω} (s : Finset ι) (P : ι → E → 𝕜[X])
    (h : ∀ k ∈ s, ∀ m, ContDiffAt 𝕜 n (fun y => (P k y).coeff m) x) (m : ℕ) :
    ContDiffAt 𝕜 n (fun y => (∏ k ∈ s, P k y).coeff m) x := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    exact contDiffAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, coeff_mul]
    exact ContDiffAt.sum fun x _ => (h a (Finset.mem_insert_self a s) x.1).mul
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) x.2)

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The quotient map from the `d`-fold product of a Riemann surface onto its symmetric product is
of class `C¹` over the complex numbers. -/
theorem contMDiff_mk :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1
      (mk : (Fin d → S) → SymmetricProductSpace S d) := by
  intro p
  refine contMDiffAt_iff.2 ⟨mk.continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℂ 1
    (writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
      (mk : (Fin d → S) → SymmetricProductSpace S d)) _ _
  rw [writtenInExtChartAt_mk]
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk p))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p))
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.2 fun i => ?_)
  simp only [coefficients_mk]
  refine Polynomial.contDiffAt_coeff_prod _ _ (fun k _ m => ?_) _
  simp only [coeff_sub, coeff_X, coeff_C]
  refine contDiffAt_const.sub ?_
  by_cases hm : m = 0
  · simp only [hm, if_true]
    have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) hφ
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
    have h1 : ContDiffOn ℂ ω (φ ∘ (chartAt ℂ (p k)).symm)
        ((chartAt ℂ (p k)).symm ≫ₕ φ).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
    have hmem : chartAt ℂ (p k) (p k) ∈ ((chartAt ℂ (p k)).symm ≫ₕ φ).source := by
      refine ⟨(chartAt ℂ (p k)).map_source (mem_chart_source ℂ (p k)), ?_⟩
      show (chartAt ℂ (p k)).symm (chartAt ℂ (p k) (p k)) ∈ φ.source
      rw [(chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
      exact hsrc (p k) (mem_points_mk.2 ⟨k, rfl⟩)
    have h2 : ContDiffAt ℂ 1 (φ ∘ (chartAt ℂ (p k)).symm) (chartAt ℂ (p k) (p k)) :=
      (h1.contDiffAt (((chartAt ℂ (p k)).symm ≫ₕ φ).open_source.mem_nhds hmem)).of_le le_top
    exact ContDiffAt.comp (g := φ ∘ (chartAt ℂ (p k)).symm) (f := fun z : Fin d → ℂ => z k) _ h2
      (contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k _)
  · simp only [hm, if_false]
    exact contDiffAt_const

end SymmetricProductSpace
