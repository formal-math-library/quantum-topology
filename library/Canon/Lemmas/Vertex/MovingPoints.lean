import Canon.Algebra.Vertex.Rational
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.TorusType

/-!
# Points moving on a fixed surface

A holomorphic map from the plane to a compact Riemann surface moves points on it: over the open set
of the parameters with distinct images the constant family of surfaces with these points is a
family of configurations.

## Main definitions

* `CFT.productFamily`: the constant family of surfaces with holomorphic sections.
* `CFT.movingPoints`: the points moved by their coordinates.
* `CFT.spherePoints`, `CFT.torusPoints`: the points of the sphere off infinity, and of a torus.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace

noncomputable section

namespace CFT

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g n k : ℕ}

/-- The product charts of a surface and an open set of parameters. -/
@[reducible] def productCharts (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    (U : Opens (Fin k → ℂ)) : ChartedSpace (ℂ × (Fin k → ℂ)) (S × U) :=
  prodChartedSpace ℂ S (Fin k → ℂ) U

/-- The constant family of surfaces with distinct holomorphic sections. -/
def productFamily (hS : Surface.IsOfType S g 0 0) (U : Opens (Fin k → ℂ)) (p : Fin n → U → S)
    (hp : ∀ i, MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) (p i))
    (hinj : ∀ b, Function.Injective fun i => p i b) : ConfigurationFamily g n k :=
  let _ := productCharts S U
  { base := U
    total := S × U
    isManifold := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod _ _
    proj := Prod.snd
    isProperMap_proj := isProperMap_snd_of_compactSpace
    mdifferentiable_proj := by
      rw [modelWithCornersSelf_prod]
      exact mdifferentiable_snd
    surjective_mfderiv_proj := fun x => by
      rw [modelWithCornersSelf_prod]
      erw [mfderiv_snd]
      exact fun v => ⟨(0, v), rfl⟩
    hasGenus_fibre := fun b => (StableMappingClass.Moduli.PolygonModel.hasGenus_iff_of_isOfType
      (hS.of_homeomorph
        { toFun := fun s => ⟨(s, b), rfl⟩
          invFun := fun x => x.1.1
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (Prod.ext rfl x.2.symm)
          continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
          continuous_invFun := continuous_fst.comp continuous_subtype_val })).2 rfl
    point := fun i b => (p i b, b)
    mdifferentiable_point := fun i => by
      rw [modelWithCornersSelf_prod]
      exact (hp i).prodMk mdifferentiable_id
    proj_point := fun _ _ => rfl
    point_injective := fun b i j h => hinj b (congrArg Prod.fst h) }

/-- The parameters at which the points with these coordinates are distinct. -/
def distinctParameters (q : ℂ → S) (hq : Continuous q) (n : ℕ) : Opens (Fin n → ℂ) where
  carrier := {z | Function.Injective fun i => q (z i)}
  is_open' := by
    have e : {z : Fin n → ℂ | Function.Injective fun i => q (z i)} =
        ⋂ i, ⋂ j, {z | q (z i) = q (z j) → i = j} := by
      ext z
      simp only [Set.mem_iInter]
      rfl
    have hc : ∀ i, Continuous fun z : Fin n → ℂ => q (z i) := fun i => hq.comp (continuous_apply i)
    rw [e]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simpa [h] using isOpen_ne_fun (hc i) (hc j)

/-- Distinct points of a surface moved by their coordinates. -/
def movingPoints (hS : Surface.IsOfType S g 0 0) (q : ℂ → S) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (n : ℕ) : ConfigurationFamily g n n :=
  productFamily hS (distinctParameters q hq.continuous n) (fun i z => q (z.1 i))
    (fun i => hq.comp (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
      i).contMDiff (n := ω)).mdifferentiable (by simp) |>.comp
        ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp)))) fun z => z.2

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_riemannSurface

/-- The affine coordinate of the sphere is holomorphic. -/
theorem mdifferentiable_coe_onePoint : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => (z : OnePoint ℂ) := by
  intro z
  refine mdifferentiableAt_iff _ _ |>.2 ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  have he : extChartAt 𝓘(ℂ) (z : OnePoint ℂ) ∘ (fun z : ℂ => (z : OnePoint ℂ)) ∘
      (extChartAt 𝓘(ℂ) z).symm = id := by
    funext w
    simp [extChartAt, chartAt, ChartedSpace.chartAt, chartZero_coe]
  simp only [writtenInExtChartAt, he]
  exact differentiableWithinAt_id

/-- Distinct points of the sphere off infinity, moved by their coordinates. -/
def spherePoints (n : ℕ) : ConfigurationFamily 0 n n :=
  movingPoints Surface.isOfType_onePoint_complex _ mdifferentiable_coe_onePoint n

/-- The parameters are the tuples off the diagonals. -/
theorem mem_base_spherePoints {n : ℕ} {z : Fin n → ℂ} :
    z ∈ (spherePoints n).base ↔ Function.Injective z :=
  ⟨fun h _ _ e => h (congrArg _ e), fun h _ _ e => h (OnePoint.coe_injective e)⟩

end Sphere

section Torus

open HeegaardFloer

/-- The projection of the plane to the torus is holomorphic. -/
theorem mdifferentiable_angleTorus_proj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) AngleTorus.proj := by
  intro z
  refine mdifferentiableAt_iff _ _ |>.2 ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj z) z
    (mem_chart_source ℂ _)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (differentiableAt_id.add_const c).congr_of_eventuallyEq hc

/-- Distinct points of a torus, moved by their coordinates in the plane. -/
def torusPoints (n : ℕ) : ConfigurationFamily 1 n n :=
  haveI h : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  movingPoints h _ mdifferentiable_angleTorus_proj n

end Torus

end CFT

end
