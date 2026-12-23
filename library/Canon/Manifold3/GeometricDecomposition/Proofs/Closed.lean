/-
Closed geometrically atoroidal manifolds are Seifert fibred or hyperbolic.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertFibred.SphericalSpaceForm
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.FromHaken
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Closed
import Canon.Riemannian.SphericalSpaceForm.Proofs

/-!
# The closed pieces of a geometric decomposition

By elliptisation a closed manifold with finite fundamental group is Seifert fibred, and by
geometrisation one with infinite group and no incompressible torus is Seifert fibred or
hyperbolic, then of finite volume by compactness.

## Main results

* `Manifold3.GeometricDecompositionTransfer.seifertFibration_or_completeStructure_of_closed`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3.GeometricDecompositionTransfer

open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal)

/-- **The closed pieces.**  A closed orientable irreducible manifold that is geometrically
atoroidal is Seifert fibred or hyperbolic of finite volume. -/
theorem seifertFibration_or_completeStructure_of_closed {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hb : TopManifold.boundary 3 M = ∅) (hg : IsGeomAtoroidal M) :
    Nonempty (SeifertFibration M) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ, H.volume < ⊤ := by
  have hone : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hb' : (𝓡∂ 3).boundary M = ∅ :=
    (TopManifold.boundary_eq_modelBoundary (X := M)).symm.trans hb
  have hbl : BoundarylessManifold (𝓡∂ 3) M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hb'
  let D := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let e : M ≃ₜ Manifold.OverEuclidean 3 M := D.toHomeomorph
  have hcpt : CompactSpace (Manifold.OverEuclidean 3 M) := e.compactSpace
  have ht2 : T2Space (Manifold.OverEuclidean 3 M) := e.t2Space
  have hsc : SecondCountableTopology (Manifold.OverEuclidean 3 M) :=
    e.symm.secondCountableTopology
  have hconn : ConnectedSpace (Manifold.OverEuclidean 3 M) :=
    e.surjective.connectedSpace e.continuous
  let x : Manifold.OverEuclidean 3 M := e (Classical.arbitrary M)
  have hor : Manifold.IsOrientableB (𝓡 3) (Manifold.OverEuclidean 3 M) :=
    hM.map fun o => Manifold.OverEuclidean.orientation 3 o
  by_cases hinf : Infinite (FundamentalGroup (Manifold.OverEuclidean 3 M) x)
  · rcases Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken
        seifert_or_finiteVolume_of_isAtoroidal
        hor (hirr.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
          (by simp [e.symm.surjective.range_eq])) x hinf
      with ⟨g, hgc, hgk⟩ | ⟨⟨F⟩⟩ | ⟨c, hc, hinj⟩
    · obtain ⟨S, -⟩ := Hyperbolic.CompleteStructure.exists_smooth_of_hasConstantCurvature g hgc hgk
      obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
      exact .inr ⟨S.transport ((Homeomorph.setCongr (by rw [hb, compl_empty])).trans
        ((Homeomorph.Set.univ M).trans e)), S.volume_lt_top_of_cusps (k := 0) (fun i => i.elim0)
          (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
          (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hK
          fun p => (hcov p).imp fun γ hγ => ⟨hγ.1, .inl hγ.2⟩⟩
    · exact .inl ⟨F.map e.symm⟩
    · have hempty : ∀ y, y ∉ Canon.manifoldBoundary 3 M := fun y hy =>
        (Canon.manifoldBoundary_eq_boundary.trans hb').subset hy
      obtain ⟨y, hy, -⟩ := hg (e.symm '' range fun p => c (p, 0))
        ⟨⟨e.symm ∘ c, e.symm.isOpenEmbedding.comp hc,
          fun y _ => not_not.1 fun h => hempty y h,
          range_comp e.symm fun p => c (p, 0)⟩, hinj.image e.symm⟩
      exact (hempty y hy).elim
  · obtain ⟨o⟩ := id hor
    have : IsManifold (𝓡 3) 1 (Manifold.OverEuclidean 3 M) := .of_le (n := ∞) (by simp)
    exact .inl ⟨(nonempty_seifertFibration_of_isSphericalSpaceForm
      (SeifertBlocks.isOrientableManifold_of_orientation o)
      (Riemannian.poincare_and_elliptisation_proved _ hor x
        (not_infinite_iff_finite.1 hinf)).1).some.map e.symm⟩

end Manifold3.GeometricDecompositionTransfer

end
