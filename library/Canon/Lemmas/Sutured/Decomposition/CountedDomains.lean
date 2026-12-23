/-
The domains that the differential of a balanced diagram counts in a nice picture.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Sutured.Floer

/-!
# Counted domains

The discs of a generic path that the differential of a balanced diagram counts have as domains
non-negative functions that vanish in the regions reaching the boundary, of classes of index one.
Such a function is taken zero on the circles, so that it is one element.  A point off the circles
is in an outer region exactly when its region has non-compact closure in the surface, so the
domains can be read on the surface alone.

## Main definitions and results

* `FloerAnalysis.indexOneDomains`: domains of index one, non-negative, zero on a given set.
* `FloerAnalysis.exists_equiv_indexOneDomains`: they are carried along a relabelling of indices.
* `Sutured.BalancedDiagram.CountsDomains`: the counts of a path are the numbers of these domains.
* `Sutured.BalancedDiagram.mem_outerRegions_iff_not_isCompact`: outer regions read on the surface.
-/

noncomputable section

open Set Topology HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The domains, zero on the curves, of classes of index one from `x` to `y` that are
non-negative and vanish on `O`. -/
def indexOneDomains (a b : Fin d → Set S) (O : Set S) (x y : SymmetricProductSpace S d) :
    Set (S → ℤ) :=
  {f | f = (offCurves a b).indicator f ∧ (∀ p ∈ offCurves a b, 0 ≤ f p) ∧ (∀ p ∈ O, f p = 0) ∧
    ∃ φ : WhitneyClass (torus a) (torus b) x y, IsDomain a b φ f ∧ IsMaslovIndex a b φ 1}

/-- The domains of index one with the curves numbered by an equal number of indices. -/
theorem exists_equiv_indexOneDomains {d' : ℕ} (h : d' = d) {a b : Fin d → Set S}
    {a' b' : Fin d' → Set S} (ha : ∀ k, a' k = a (Fin.cast h k))
    (hb : ∀ k, b' k = b (Fin.cast h k)) :
    ∃ Ψ : ↥(torus a' ∩ torus b') ≃ ↥(torus a ∩ torus b),
      (∀ x, SymmetricProductSpace.points (Ψ x).1 = SymmetricProductSpace.points x.1) ∧
      ∀ (O : Set S) x y, indexOneDomains a' b' O x.1 y.1 =
        indexOneDomains a b O (Ψ x).1 (Ψ y).1 := by
  subst h
  obtain rfl : a' = a := funext ha
  obtain rfl : b' = b := funext hb
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩

end FloerAnalysis

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- Between generators in `G` the path `J` counts modulo two the domains of index one that are
non-negative and vanish in the outer regions. -/
def CountsDomains [Nonempty D.Surface]
    (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J
    x.1 y.1 (D.IsCounted x y) = ((FloerAnalysis.indexOneDomains (range ∘ D.lower) (range ∘ D.upper)
      D.outerRegions x.1 y.1).ncard : ZMod 2)

/-- A point off the circles is outer exactly when the closure of its region in the surface is not
compact. -/
theorem mem_outerRegions_iff_not_isCompact {p : D.Surface}
    (hp : p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    p ∈ D.outerRegions ↔ ¬IsCompact (closure (connectedComponentIn
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p)) := by
  set R := connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p
  constructor
  · rintro ⟨-, z, hz, hzb⟩ hR
    have hsub : closure (D.inclusion '' R) ⊆ range D.inclusion :=
      (closure_minimal (image_mono subset_closure)
        (hR.image D.isEmbedding.continuous).isClosed).trans (image_subset_range _ _)
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).1
      (D.range_inclusion.subset (hsub hz)).1 hzb
  · refine fun hR => ⟨hp, ?_⟩
    by_contra hne
    refine hR ?_
    have hsub : closure (D.inclusion '' R) ⊆ range D.inclusion := fun z hz => by
      rw [D.range_inclusion]
      refine ⟨((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint z).resolve_right fun hb =>
        hne ⟨z, hz, hb⟩, ?_⟩
      refine closure_minimal ?_ ((isClosed_singleton (x := (0 : ℝ))).preimage
        D.isGradientLike.2.1.continuous) hz
      rintro _ ⟨q, -, rfl⟩
      exact (D.range_inclusion.subset (mem_range_self q)).2
    rw [D.isEmbedding.toIsInducing.isCompact_iff,
      D.isEmbedding.toIsInducing.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
      inter_eq_left.2 hsub]
    exact isClosed_closure.isCompact

/-- The outer regions lie off the circles. -/
theorem outerRegions_subset_offCurves :
    D.outerRegions ⊆ FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper) :=
  fun p hp => by
    simpa [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, Manifold3.circleSet] using hp.1

end Sutured.BalancedDiagram
