/-
A surface embedded in a compact surface with a finite complement is a punctured bordered surface.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Surface.PuncturedBordered

/-!
# Punctured bordered surfaces from embeddings

A smooth oriented surface `S` is a punctured bordered surface (`Surface.IsPuncturedBordered`)
as soon as it is given with an injective local diffeomorphism into a compact Hausdorff oriented
smooth surface `K` which preserves the orientations and whose image is the complement of a finite
non-empty set `P` meeting every boundary component of `K`.  This is the form in which a
compactification is usually at hand: `K` is built by gluing, and the surface is one of the glued
pieces.

## Main results

* `Surface.isPuncturedBordered_of_isLocalDiffeomorph`: the criterion.
-/

open Set Function TopologicalSpace

open scoped Manifold ContDiff

universe u

namespace Surface

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
  [IsManifold (𝓡∂ 2) ∞ K] [CompactSpace K] [T2Space K]

/-- **A criterion for punctured bordered surfaces.**  Let `j` be an injective local
diffeomorphism from the smooth oriented surface `S` into a compact Hausdorff smooth oriented
surface `K`, preserving the orientations, whose image is the complement of a finite non-empty
set `P` of points of `K`.  If every connected component of the boundary of `K` contains a point
of `P`, then `S` is a punctured bordered surface. -/
theorem isPuncturedBordered_of_isLocalDiffeomorph (oK : Manifold.Orientation (𝓡∂ 2) K)
    {j : S → K} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hinj : Injective j)
    (hjo : o.Preserves oK j) {P : Set K} (hP : P.Finite) (hPne : P.Nonempty)
    (hrange : range j = Pᶜ)
    (hbd : ∀ y ∈ (𝓡∂ 2).boundary K,
      (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty) :
    IsPuncturedBordered o := by
  let U : Opens K := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  have hmem : ∀ x : S, j x ∈ U := fun x => by
    have h : j x ∈ Pᶜ := hrange ▸ mem_range_self x
    exact h
  let r : S → U := fun x => ⟨j x, hmem x⟩
  have hr : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ r := by
    intro x
    have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ((Subtype.val : U → K) ∘ r) x := hj x
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U (r x)) h1 ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt
  have hbij : Bijective r := by
    refine ⟨fun x x' h => hinj (congrArg Subtype.val h), fun u => ?_⟩
    have hu : (u : K) ∈ range j := hrange ▸ u.2
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, oK, P, U,
    hr.diffeomorphOfBijective hbij, inferInstance, inferInstance, hP, hPne, hbd, rfl, hjo⟩

end Surface
