/-
The closed case of the existence of torus decompositions, from geometrisation.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient
import Canon.Lemmas.Riemannian.Geometrisation.TorusFlat
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.HyperbolicPiece
import Canon.Riemannian.ConstantCurvature

/-!
# Closed manifolds without incompressible tori

A closed orientable irreducible 3-manifold without an incompressible torus is Seifert fibred or
atoroidal, if every such manifold with infinite fundamental group is hyperbolic, is Seifert
fibred or has an incompressible torus. A finite fundamental group has no free abelian subgroup
of rank two, so the manifold is atoroidal, and so is a hyperbolic one.

## Main results

* `Manifold3.isAtoroidal_of_no_int_prod`: without `ℤ²` in the group a space is atoroidal.
* `NormalSurfaces.TorusUniqueness.seifertFibration_or_isAtoroidal_of_closed`: the closed case.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- A path-connected space without a free abelian subgroup of rank two in its fundamental group
is atoroidal. -/
theorem isAtoroidal_of_no_int_prod {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (h : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup X x, Injective f) :
    IsAtoroidal X := by
  intro f hf
  obtain ⟨φ⟩ := Geometrisation.exists_mulEquiv_fundamentalGroup_torus ((1, 1) : Circle × Circle)
  let θ := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (f (1, 1)) x)
  exact absurd ⟨θ.toMonoidHom.comp ((FundamentalGroup.map f (1, 1)).comp φ.toMonoidHom),
    θ.injective.comp ((hf (1, 1)).comp φ.injective)⟩ h

end Manifold3

namespace NormalSurfaces.TorusUniqueness

open Manifold3 (SeifertFibration IsAtoroidal)

/-- **The closed case.** A closed geometrically atoroidal manifold is Seifert fibred or
atoroidal, if every closed orientable irreducible manifold with infinite fundamental group is
hyperbolic, is Seifert fibred or has a two-sided torus injective on fundamental groups. -/
theorem seifertFibration_or_isAtoroidal_of_closed
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → Manifold3.IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          Manifold3.IsPi1Injective (range fun p => c (p, 0)))
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hb : (𝓡∂ 3).boundary M = ∅) (hg : IsGeomAtoroidal M) :
    Nonempty (SeifertFibration M) ∨ IsAtoroidal M := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 3) M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  have hb' : Canon.manifoldBoundary 3 M = ∅ := Canon.manifoldBoundary_eq_boundary.trans hb
  let D := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let e : M ≃ₜ Manifold.OverEuclidean 3 M := D.toHomeomorph
  have : CompactSpace (Manifold.OverEuclidean 3 M) := e.compactSpace
  have : T2Space (Manifold.OverEuclidean 3 M) := e.t2Space
  have : SecondCountableTopology (Manifold.OverEuclidean 3 M) :=
    e.symm.secondCountableTopology
  have : ConnectedSpace (Manifold.OverEuclidean 3 M) := e.surjective.connectedSpace e.continuous
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let x : M := Classical.arbitrary M
  by_cases hinf : Infinite (FundamentalGroup M x)
  · have hinf' : Infinite (FundamentalGroup (Manifold.OverEuclidean 3 M) (e x)) :=
      Infinite.of_injective _ (FundamentalGroup.map_homeomorph_bijective e x).1
    have hor : Manifold.IsOrientableB (𝓡 3) (Manifold.OverEuclidean 3 M) :=
      hM.map fun o => Manifold.OverEuclidean.orientation 3 o
    rcases hgeo hor (hirr.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
        (by simp [e.symm.surjective.range_eq])) (e x) hinf' with ⟨g, hgc, hgk⟩ | ⟨⟨S⟩⟩ | ⟨c, hc, hinj⟩
    · obtain ⟨S, -⟩ := Hyperbolic.CompleteStructure.exists_smooth_of_hasConstantCurvature g hgc hgk
      have hu : (TopManifold.boundary 3 M)ᶜ = univ := by
        rw [TopManifold.boundary_eq_other_of_chartedSpace, hb', compl_empty]
      exact .inr (Manifold3.isAtoroidal_of_isOrientableManifold
        (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM)
        (S.transport ((Homeomorph.setCongr hu).trans ((Homeomorph.Set.univ M).trans e))))
    · exact .inl ⟨S.map e.symm⟩
    · obtain ⟨y, hy, -⟩ := hg (e.symm '' range fun p => c (p, 0))
        ⟨⟨e.symm ∘ c, e.symm.isOpenEmbedding.comp hc,
          fun y _ => not_not.1 fun h => (hb'.subset h : y ∈ (∅ : Set M)).elim,
          range_comp e.symm fun p => c (p, 0)⟩, hinj.image e.symm⟩
      exact (hb'.subset hy).elim
  · have : Finite (FundamentalGroup M x) := not_infinite_iff_finite.1 hinf
    exact .inr (Manifold3.isAtoroidal_of_no_int_prod x fun ⟨f, hf⟩ =>
      (Finite.of_injective f hf).false)

end NormalSurfaces.TorusUniqueness

end
