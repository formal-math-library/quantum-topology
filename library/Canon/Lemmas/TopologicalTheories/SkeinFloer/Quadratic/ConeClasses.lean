/-
The classes of a cone of cochain pull-back to a space, from a space with the classes of a point.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ReducedClasses

/-!
# Reduced classes as classes of a cone

Let `q : Z → W` with all classes of `W` those of a point (a small ball `W` and the nearby fibre
`Z` in it).  In a cone of the pull-back of cochains a cocycle is cohomologous to one that comes
from `Z`, and those that die are the classes of a point; so a reduced generator of `Z` generates
the cohomology of the cone freely.

## Main results

* `FarTopology.SkeinFloer.range_map_eq_pointClasses`,
  `FarTopology.SkeinFloer.injective_map_of_pointClasses_eq_top`.
* `FarTopology.SkeinFloer.pointClasses_eq_top_of_contractibleSpace`: the small balls.
* `FarTopology.SkeinFloer.IsReducedGenerator.bijective_smul_quotient`: the generator of the cone.
-/

open AlgebraicTopology

universe u v w

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type w} [CommRing R] {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
  {n : ℕ}

/-- When `W` has only the classes of a point, so has the image of its classes. -/
theorem range_map_eq_pointClasses (q : C(Z, W)) (h : pointClasses R W n = ⊤) :
    LinearMap.range (singularCohomologyB.map R R n q) = pointClasses R Z n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact map_mem_pointClasses q (h ▸ Submodule.mem_top)
  · rintro _ ⟨a, rfl⟩
    refine ⟨singularCohomologyB.map R R n (ContinuousMap.const W PUnit.unit) a, ?_⟩
    rw [singularCohomologyB.map_map]
    rfl

/-- A class of a point is determined by its pull-back to a non-empty space. -/
theorem injective_map_const [Nonempty Z] :
    Function.Injective
      (singularCohomologyB.map R R n (ContinuousMap.const Z PUnit.unit.{u + 1})) := by
  intro a b hab
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have h := congrArg (singularCohomologyB.map R R n (ContinuousMap.const PUnit.{u + 1} z)) hab
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map] at h
  have e : (ContinuousMap.const Z PUnit.unit.{u + 1}).comp (ContinuousMap.const PUnit.{u + 1} z) =
      ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
  rw [e] at h
  exact ((LinearMap.congr_fun (singularCohomologyB.map_id R R n) a).symm.trans h).trans
    (LinearMap.congr_fun (singularCohomologyB.map_id R R n) b)

/-- When `W` has only the classes of a point, pull-back to a non-empty space is injective. -/
theorem injective_map_of_pointClasses_eq_top [Nonempty Z] (q : C(Z, W))
    (h : pointClasses R W n = ⊤) : Function.Injective (singularCohomologyB.map R R n q) := by
  intro a b hab
  obtain ⟨a', rfl⟩ := (h ▸ Submodule.mem_top : a ∈ pointClasses R W n)
  obtain ⟨b', rfl⟩ := (h ▸ Submodule.mem_top : b ∈ pointClasses R W n)
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map] at hab
  exact congrArg _ (injective_map_const hab)

/-- A non-empty space with only classes of a point in degree `n` has the cohomology of a point. -/
theorem bijective_map_const_of_pointClasses_eq_top [Nonempty W] (h : pointClasses R W n = ⊤) :
    Function.Bijective
      (singularCohomologyB.map R R n (ContinuousMap.const W PUnit.unit.{u + 1})) :=
  ⟨injective_map_const, fun c => (h ▸ Submodule.mem_top : c ∈ pointClasses R W n)⟩

/-- A contractible space has only the classes of a point. -/
theorem pointClasses_eq_top_of_contractibleSpace [ContractibleSpace W] :
    pointClasses R W n = ⊤ := by
  obtain ⟨w, hw⟩ := id_nullhomotopic W
  refine eq_top_iff.2 fun c _ => ⟨singularCohomologyB.map R R n
    (ContinuousMap.const PUnit.{u + 1} w) c, ?_⟩
  rw [singularCohomologyB.map_map]
  exact (LinearMap.congr_fun
    (singularCohomologyB.map_eq_of_homotopic R R n hw.symm) c).trans
      (LinearMap.congr_fun (singularCohomologyB.map_id R R n) c)

variable {H : Type v} [AddCommGroup H] [Module R H]
  (π : singularCohomologyB R Z R n →ₗ[R] H)

/-- **A reduced generator gives a free generator of the cone**: of any quotient of the cohomology
by the classes of a point. -/
theorem IsReducedGenerator.bijective_smul_quotient {γ : singularCohomologyB R Z R n}
    (hγ : IsReducedGenerator R γ) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = pointClasses R Z n) :
    Function.Bijective fun r : R => r • π γ := by
  refine ⟨fun r r' h => ?_, fun x => ?_⟩
  · have h' : r • γ - r' • γ ∈ pointClasses R Z n := by
      rw [← hker, LinearMap.mem_ker, map_sub, map_smul, map_smul]
      exact sub_eq_zero.2 h
    exact ((hγ (r • γ)).unique (by rw [sub_self]; exact zero_mem _) h')
  · obtain ⟨c, rfl⟩ := hπ x
    obtain ⟨r, hr, -⟩ := hγ c
    refine ⟨r, ?_⟩
    rw [← hker, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hr
    exact hr.symm

/-- Where all classes come from a point the cone has none. -/
theorem subsingleton_quotient_of_pointClasses_eq_top (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = pointClasses R Z n) (h : pointClasses R Z n = ⊤) :
    Subsingleton H := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, rfl⟩ := hπ x
  exact LinearMap.mem_ker.1 (hker.trans h ▸ Submodule.mem_top)

end FarTopology.SkeinFloer
