/-
Quotients of the three-sphere by finite groups of unit quaternions.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.QuotientManifold

/-!
# Quotients of the three-sphere by finite groups of unit quaternions

The unit sphere of the quaternions is a topological group, and a subgroup `G` of it acts on the
sphere by left multiplication. This file studies the orbit space `Manifold3.SphereQuotient G`
of that action. The action is free; for a finite subgroup it is properly discontinuous and by
analytic maps, so the orbit space is a closed connected three-manifold covered by the sphere,
with fundamental group isomorphic to `G`.

## Main definitions

* `Manifold3.SphereQuotient G`: the orbit space of the unit quaternions under left
  multiplication by the subgroup `G`, with its quotient topology and, for finite `G`, its
  charted space structure over `EuclideanSpace ℝ (Fin 3)`.
* `Manifold3.SphereQuotient.mk G`: the orbit projection.

## Main results

* `Manifold3.SphereQuotient.mk_eq_mk_iff`: two unit quaternions have the same image if and only
  if they differ by left multiplication by an element of `G`.
* `Manifold3.SphereQuotient.isCoveringMap_mk`: for finite `G` the projection is a covering map.
* `Manifold3.SphereQuotient.isManifold`, `Manifold3.SphereQuotient.boundarylessManifold`: for
  finite `G` the quotient is an analytic manifold without boundary.
* `Manifold3.SphereQuotient.nonempty_fundamentalGroup_mulEquiv`: for finite `G` the fundamental
  group of the quotient at every base point is isomorphic to `G`.
* `Manifold3.SphereQuotient.simplyConnectedSpace_iff`: the quotient is simply connected exactly
  when `G` is trivial.
-/

open Metric Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace Quaternion

/-- The real quaternions have dimension `3 + 1`, in the form used by the charts of the unit
sphere. This is a theorem and not an instance; files that need the charts of the sphere of
quaternions make it a local instance. -/
theorem fact_finrank_eq_three_add_one : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

/-- The unit sphere of the real quaternions is simply connected. -/
theorem simplyConnectedSpace_sphere : SimplyConnectedSpace (sphere (0 : ℍ[ℝ]) 1) := by
  refine Metric.simplyConnectedSpace_sphere ?_
  rw [Quaternion.rank_eq_four]
  norm_num

/-- The unit sphere of the real quaternions is connected. -/
theorem connectedSpace_sphere : ConnectedSpace (sphere (0 : ℍ[ℝ]) 1) := by
  have h : IsConnected (sphere (0 : ℍ[ℝ]) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [Quaternion.rank_eq_four]
    norm_num
  exact isConnected_iff_connectedSpace.1 h

/-- The unit sphere of the quaternions is homeomorphic to the unit sphere of Euclidean
four-space, through the coordinates of a quaternion. -/
def unitSphereHomeomorph :
    sphere (0 : ℍ[ℝ]) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.sets <| by
    ext x
    rw [mem_preimage, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (congrArg (· = (1 : ℝ)) (Quaternion.linearIsometryEquivTuple.norm_map x)).to_iff.symm

/-- The homeomorphism between the two three-spheres reads off the coordinates. -/
theorem coe_unitSphereHomeomorph (x : sphere (0 : ℍ[ℝ]) 1) :
    (unitSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) =
      Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ]) :=
  rfl

end Quaternion

namespace Manifold3

/-- The orbit space of the unit sphere of the quaternions under left multiplication by a
subgroup `G` of the group of unit quaternions. -/
def SphereQuotient (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) : Type :=
  MulAction.orbitRel.Quotient G (sphere (0 : ℍ[ℝ]) 1)

namespace SphereQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.simplyConnectedSpace_sphere Quaternion.connectedSpace_sphere

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))

/-- Left multiplication by an element of a subgroup of the unit quaternions is continuous. -/
theorem continuousConstSMul : ContinuousConstSMul G (sphere (0 : ℍ[ℝ]) 1) :=
  ⟨fun _ => continuous_const.mul continuous_id⟩

attribute [local instance] continuousConstSMul

/-- The quotient topology on the orbit space. -/
instance instTopologicalSpace : TopologicalSpace (SphereQuotient G) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient G (sphere (0 : ℍ[ℝ]) 1)))

/-- The orbit projection from the unit quaternions to the orbit space. -/
def mk (x : sphere (0 : ℍ[ℝ]) 1) : SphereQuotient G :=
  Quotient.mk (MulAction.orbitRel G (sphere (0 : ℍ[ℝ]) 1)) x

/-- The orbit projection is surjective. -/
theorem mk_surjective : Function.Surjective (mk G) :=
  Quotient.mk_surjective

/-- The orbit projection is a quotient map. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk G) :=
  isQuotientMap_quotient_mk'

/-- The orbit projection is continuous. -/
theorem continuous_mk : Continuous (mk G) :=
  (isQuotientMap_mk G).continuous

/-- The orbit projection is an open map. -/
theorem isOpenMap_mk : IsOpenMap (mk G) :=
  isOpenMap_quotient_mk'_mul

/-- Two unit quaternions have the same image in the orbit space if and only if the second is
the first multiplied on the left by an element of the subgroup. -/
theorem mk_eq_mk_iff {x y : sphere (0 : ℍ[ℝ]) 1} :
    mk G x = mk G y ↔ ∃ g ∈ G, y = g * x := by
  refine (Quotient.eq'' (s₁ := MulAction.orbitRel G (sphere (0 : ℍ[ℝ]) 1))).trans ?_
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨(g : sphere (0 : ℍ[ℝ]) 1)⁻¹, G.inv_mem g.2, ?_⟩
    show y = (g : sphere (0 : ℍ[ℝ]) 1)⁻¹ * ((g : sphere (0 : ℍ[ℝ]) 1) * y)
    rw [inv_mul_cancel_left]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, hg⟩⁻¹, ?_⟩
    show (g : sphere (0 : ℍ[ℝ]) 1)⁻¹ * (g * x) = x
    rw [inv_mul_cancel_left]

/-- For the trivial subgroup the orbit projection is a homeomorphism: the quotient is the
sphere itself. -/
theorem isHomeomorph_mk_of_subsingleton [Subsingleton G] : IsHomeomorph (mk G) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_mk G, ?_⟩
  intro x y h
  obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_iff G).1 h
  have h1 : (⟨g, hg⟩ : G) = 1 := Subsingleton.elim _ _
  have h2 : g = 1 := congrArg Subtype.val h1
  rw [h2, one_mul]

/-- Every fibre of the orbit projection has as many points as the subgroup. -/
theorem card_fiber_mk (P : SphereQuotient G) : Nat.card (mk G ⁻¹' {P}) = Nat.card G := by
  obtain ⟨x, rfl⟩ := mk_surjective G P
  have hmem : ∀ g : G, (g : sphere (0 : ℍ[ℝ]) 1) * x ∈ mk G ⁻¹' {mk G x} := fun g =>
    ((mk_eq_mk_iff G).2 ⟨g, g.2, rfl⟩).symm
  refine (Nat.card_congr (Equiv.ofBijective
    (fun g : G => (⟨(g : sphere (0 : ℍ[ℝ]) 1) * x, hmem g⟩ : mk G ⁻¹' {mk G x})) ⟨?_, ?_⟩)).symm
  · intro g h hgh
    have h1 : (g : sphere (0 : ℍ[ℝ]) 1) * x = h * x := congrArg Subtype.val hgh
    exact Subtype.ext (mul_right_cancel h1)
  · rintro ⟨y, hy⟩
    obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_iff G).1 (Set.mem_singleton_iff.1 hy).symm
    exact ⟨⟨g, hg⟩, rfl⟩

/-- The orbit space is compact. -/
instance instCompactSpace : CompactSpace (SphereQuotient G) :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel G (sphere (0 : ℍ[ℝ]) 1))))

/-- The orbit space is connected. -/
instance instConnectedSpace : ConnectedSpace (SphereQuotient G) :=
  inferInstanceAs (ConnectedSpace (Quotient (MulAction.orbitRel G (sphere (0 : ℍ[ℝ]) 1))))

/-- The orbit space is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace (SphereQuotient G) :=
  inferInstanceAs (PathConnectedSpace (Quotient (MulAction.orbitRel G (sphere (0 : ℍ[ℝ]) 1))))

/-- The orbit space is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (SphereQuotient G) :=
  (isQuotientMap_mk G).secondCountableTopology (isOpenMap_mk G)

/-- Left multiplication by a unit quaternion is an analytic self-map of the unit sphere. -/
theorem contMDiff_smul (g : G) :
    ContMDiff (𝓡 3) (𝓡 3) ω (fun x : sphere (0 : ℍ[ℝ]) 1 => g • x) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ω
      (fun x : sphere (0 : ℍ[ℝ]) 1 => ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * (x : ℍ[ℝ])) := by
    have h2 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ω
        (fun y : ℍ[ℝ] => ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * y) :=
      (ContinuousLinearMap.mul ℝ ℍ[ℝ] ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ])).contMDiff
    exact h2.comp contMDiff_coe_sphere
  exact h1.codRestrict_sphere fun x => (g • x).2

variable [Finite G]

/-- The orbit space of a finite subgroup is Hausdorff. -/
instance instT2Space : T2Space (SphereQuotient G) :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel G (sphere (0 : ℍ[ℝ]) 1))))

/-- The orbit projection of a finite subgroup is a quotient covering map for the action. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk G) G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit projection of a finite subgroup is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap (mk G) :=
  (isQuotientCoveringMap_mk G).isCoveringMap

/-- The orbit projection of a finite subgroup is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (mk G) :=
  (isCoveringMap_mk G).isLocalHomeomorph

/-- The charted space structure of the orbit space of a finite subgroup, modelled on
three-dimensional Euclidean space: charts of the sphere composed with local sections of the
orbit projection. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (SphereQuotient G) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (MulAction.orbitRel.Quotient G (sphere (0 : ℍ[ℝ]) 1)))

/-- The orbit space of a finite subgroup is an analytic manifold. -/
instance isManifold : IsManifold (𝓡 3) ω (SphereQuotient G) :=
  MulAction.isManifold_orbitRelQuotient (contMDiff_smul G)

/-- The orbit space of a finite subgroup is a manifold without boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡 3) (SphereQuotient G) :=
  inferInstance

/-- The orbit projection of a finite subgroup is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω (mk G) :=
  MulAction.isLocalDiffeomorph_quotientMk (contMDiff_smul G)

/-- The fundamental group of the orbit space of a finite subgroup, at every base point, is
isomorphic to the subgroup. -/
theorem nonempty_fundamentalGroup_mulEquiv (P : SphereQuotient G) :
    Nonempty (FundamentalGroup (SphereQuotient G) P ≃* G) := by
  obtain ⟨x, rfl⟩ := mk_surjective G P
  exact ⟨((isQuotientCoveringMap_mk G).fundamentalGroupEquiv ⟨x, rfl⟩).trans
    (MulEquiv.inv' G).symm⟩

/-- The fundamental group of the orbit space of a finite subgroup has the order of the
subgroup. -/
theorem card_fundamentalGroup (P : SphereQuotient G) :
    Nat.card (FundamentalGroup (SphereQuotient G) P) = Nat.card G := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv G P
  exact Nat.card_congr e.toEquiv

/-- The orbit space of a finite subgroup of the unit quaternions is simply connected exactly
when the subgroup is trivial. -/
theorem simplyConnectedSpace_iff : SimplyConnectedSpace (SphereQuotient G) ↔ G = ⊥ := by
  constructor
  · intro h
    obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv G (mk G 1)
    have hsub : Subsingleton G := e.symm.toEquiv.subsingleton
    exact Subgroup.eq_bot_of_subsingleton G
  · intro h
    have hsub : Subsingleton G := by
      rw [h]
      infer_instance
    exact (isHomeomorph_mk_of_subsingleton G).homeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The orbit space of a finite subgroup of the unit quaternions is homeomorphic to the unit
sphere of Euclidean four-space exactly when the subgroup is trivial. -/
theorem nonempty_homeomorph_sphere_iff :
    Nonempty (SphereQuotient G ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ G = ⊥ := by
  constructor
  · rintro ⟨e⟩
    have h3 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
    exact (simplyConnectedSpace_iff G).1 e.toHomotopyEquiv.simplyConnectedSpace
  · intro h
    have hsub : Subsingleton G := by
      rw [h]
      infer_instance
    exact ⟨(isHomeomorph_mk_of_subsingleton G).homeomorph.symm.trans
      Quaternion.unitSphereHomeomorph⟩

end SphereQuotient

end Manifold3

end
