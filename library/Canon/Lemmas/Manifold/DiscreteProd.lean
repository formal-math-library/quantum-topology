/-
Maps out of the product of a discrete space with a manifold.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Maps out of the product of a discrete space with a manifold

A discrete space is a manifold of dimension zero.  The projection of its product with a manifold
`N` and the inclusions of the slices are local diffeomorphisms, and for the points with sign `+1`
the inclusions preserve orientation.

## Main results

* `Manifold.isLocalDiffeomorphAt_snd_discrete`: the projection.
* `Manifold.isLocalDiffeomorphAt_mk_discrete`, `Manifold.Orientation.preservesAt_mk_discrete`:
  the inclusions of the slices.
-/

open scoped Manifold ContDiff Topology
open Module Set

noncomputable section

namespace Manifold

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) D]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The projection of the product of a discrete space with a manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_discrete (p : D × N) :
    IsLocalDiffeomorphAt ((𝓡 0).prod J) J ∞ Prod.snd p := by
  refine ⟨
    { toFun := Prod.snd
      invFun := fun y => (p.1, y)
      source := {p.1} ×ˢ univ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun y _ => ⟨rfl, mem_univ _⟩
      left_inv' := fun q hq => Prod.ext hq.1.symm rfl
      right_inv' := fun _ _ => rfl
      open_source := (isOpen_discrete _).prod isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiff_snd.contMDiffOn
      contMDiffOn_invFun := (contMDiff_const.prodMk contMDiff_id).contMDiffOn },
    ⟨rfl, mem_univ _⟩, fun _ _ => rfl⟩

/-- The inclusion of a slice is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_mk_discrete (d : D) (y : N) :
    IsLocalDiffeomorphAt J ((𝓡 0).prod J) ∞ (fun z : N => (d, z)) y := by
  refine ⟨
    { toFun := fun z => (d, z)
      invFun := Prod.snd
      source := univ
      target := {d} ×ˢ univ
      map_source' := fun _ _ => ⟨rfl, mem_univ _⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun _ _ => rfl
      right_inv' := fun q hq => Prod.ext hq.1.symm rfl
      open_source := isOpen_univ
      open_target := (isOpen_discrete _).prod isOpen_univ
      contMDiffOn_toFun := (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      contMDiffOn_invFun := contMDiff_snd.contMDiffOn },
    mem_univ _, fun _ _ => rfl⟩

/-- The orientation of a point with sign `+1`. -/
theorem exists_orientation_discrete [IsManifold (𝓡 0) 1 D] :
    ∃ o₀ : Orientation (𝓡 0) D,
      ∀ d, o₀.toFun d = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation :=
  ⟨{ toFun := fun _ => ((finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation :
       _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) _)
     locally_const := fun d => by
      rw [nhds_discrete, Filter.eventually_pure]
      exact ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), fun v =>
        (tangentCoordChange_self (I := 𝓡 0) (v := v) (mem_extChartAt_source d)).symm,
        DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin 0)) _) _⟩ }, fun _ => rfl⟩

namespace Orientation

variable [IsManifold (𝓡 0) 1 D] [IsManifold J 1 N] [FiniteDimensional ℝ F]

omit [DiscreteTopology D] in
/-- The inclusion of a slice preserves orientation. -/
theorem preservesAt_mk_discrete {o₀ : Orientation (𝓡 0) D} {oN : Orientation J N}
    (h₀ : ∀ d, o₀.toFun d = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation) (d : D) (y : N) :
    oN.PreservesAt (o₀.prod oN) (fun z : N => (d, z)) y :=
  PreservesAt.of_comp_left (g := Prod.snd) (preservesAt_snd_of_unique o₀ oN (d, y) (h₀ d))
    (oN.preservesAt_id y) mdifferentiableAt_snd
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

end Orientation

end Manifold
