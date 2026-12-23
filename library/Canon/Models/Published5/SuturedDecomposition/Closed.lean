import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.FurtherNotions.MirrorDecomposition
import Canon.Manifold.Orientation.Sphere
import Canon.Models.Published5.SuturedDecomposition.Discs

/-!
# Closed 3-manifolds as sutured manifolds

A closed irreducible 3-manifold is a taut sutured manifold.  Cut along the empty surface it is
itself; if it is not its mirror image, then the mirror image is no component of the result.

## Main results

* `Published5.SuturedDecomposition.Test.isTaut_of_boundary_eq_empty`
* `Published5.SuturedDecomposition.Test.not_preserves_of_isDecomposition`
-/

open Function Set Topology Sutured
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SuturedDecomposition.Test

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {γ : SuturedManifold o}

/-- A closed irreducible 3-manifold is taut. -/
theorem isTaut_of_boundary_eq_empty (hX : (𝓡∂ 3).boundary X = ∅)
    (hirr : Manifold3.IsIrreducible X) : γ.IsTaut := by
  obtain ⟨-, -, h₁, h₂⟩ := FurtherNotions.ClosedSutured.eq_empty hX γ
  exact isTaut_of_discs (ι := Empty) (D := fun i => i.elim) hirr
    (by simp [SuturedManifold.surfaceR, h₁, h₂]) (fun i => i.elim) (fun i => i.elim) fun i => i.elim

/-- Cut along the empty surface, a closed 3-manifold has no component that is its mirror image, if
no homeomorphism of it reverses the orientation at a point where it is differentiable. -/
theorem not_preserves_of_isDecomposition [ConnectedSpace X] (hX : (𝓡∂ 3).boundary X = ∅)
    (h : ∀ (e : X ≃ₜ X) (x : X), MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) e x → ¬ o.PreservesAt (-o) e x)
    (S : DecomposingSurface γ) [IsEmpty S.Surface] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    {p : Manifold.Orientation (𝓡∂ 3) N} {δ : SuturedManifold p} (hδ : S.IsDecomposition δ)
    {f : X → N} (hf : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ f) (hi : Injective f) :
    ¬ (-o).Preserves p f := by
  intro ho
  obtain ⟨g, he, hr, hs, hg, -⟩ := hδ
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx : f x ∈ (𝓡∂ 3).interior N := (hf x).isInteriorPoint_iff (by simp) |>.1 (by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => (hX.subset hb : x ∈ (∅ : Set X)))
  have hfo : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hi hf.isLocalHomeomorph.isOpenMap
  have hgo : IsOpenEmbedding g :=
    ⟨he, by rw [hr, FurtherNotions.MirrorDecomposition.cut_of_isEmpty]; exact isOpen_univ⟩
  have hgf := hgo.comp hfo
  have hu : range (g ∘ f) = univ := IsClopen.eq_univ
    ⟨(isCompact_range hgf.continuous).isClosed, hgf.isOpen_range⟩ (range_nonempty _)
  have hfd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) f x := (hf.contMDiff x).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) g (f x) :=
    (hs.contMDiffAt (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hx)).mdifferentiableAt
      (by simp)
  refine h (hgf.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hu)) x (hgd.comp x hfd) ?_
  have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 (Manifold.Orientation.PreservesAt.comp
    (FurtherNotions.ClosedSutured.preservesAt_of_frames (hg (f x) hx)) (ho x) hgd hfd)
  rwa [Manifold.Orientation.neg_neg] at h'

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The 3-sphere, charted over the half-space. -/
abbrev ClosedSphere : Type :=
  Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem boundary_closedSphere : (𝓡∂ 3).boundary ClosedSphere = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The 3-sphere as a sutured manifold without sutures. -/
def closedSphere : SuturedManifold (Manifold.OverHalfSpace.orientation 3
    (Manifold.sphereOrientation 3)) :=
  FurtherNotions.ClosedSutured.noSutures boundary_closedSphere _

/-- The 3-sphere is taut. -/
theorem isTaut_closedSphere : closedSphere.IsTaut :=
  isTaut_of_boundary_eq_empty boundary_closedSphere (Manifold3.IsIrreducible.of_homeomorph
    (fun _ hc => Manifold3.exists_ball_of_bicollar_sphere hc)
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ∞).toHomeomorph)

end Published5.SuturedDecomposition.Test
