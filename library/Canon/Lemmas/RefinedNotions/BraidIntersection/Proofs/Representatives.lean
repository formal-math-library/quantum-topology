/-
The relative intersection number of two classes of surfaces in a symplectisation.
-/
import Canon.Lemmas.RefinedNotions.BraidIntersection.BraidEnds
import Canon.Lemmas.RefinedNotions.BraidIntersection.Number
import Canon.Lemmas.RefinedNotions.BraidIntersection.Proofs.GlobalFrame
import Canon.Lemmas.RefinedNotions.BraidIntersection.Transverse

/-!
# Relative intersection numbers from representatives

The relative intersection number of two surfaces is the number of common points, less the linking
number of the ends, of any transverse surfaces in their classes whose ends are disjoint braids.

## Main results

* `RefinedNotions.hasRelativeIntersection_iff_of_haveSameClass`: the number for all such surfaces.
* `RefinedNotions.exists_transverse_haveSameClass`: such surfaces exist.
-/

open EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v S S' : Parametrisation M} {q l : ℤ}

/-- **The relative intersection number of two classes**: for all transverse surfaces `S` and `S'`
in the classes of `u` and `v` whose ends are disjoint braids it is the number of common points, with
signs, less the linking number of the ends. -/
theorem hasRelativeIntersection_iff_of_haveSameClass (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) (hS : IsFramedSurface α ψ S)
    (hS' : IsFramedSurface α ψ S') (huS : HaveSameClass α u S) (hvS' : HaveSameClass α v S')
    (hl : HasTotalLinking α ψ S S' l) {A : Finset (S.Domain × S'.Domain)}
    (hA : (A : Set (S.Domain × S'.Domain)) =
      {r ∈ S.interior ×ˢ S'.interior | S.map r.1 = S'.map r.2})
    (hA0 : ∀ r ∈ A, intersectionSign α S.map S'.map r.1 r.2 ≠ 0) :
    HasRelativeIntersection α ψ u v q ↔
      q = ∑ r ∈ A, intersectionSign α S.map S'.map r.1 r.2 - l := by
  obtain ⟨e, he⟩ := exists_isLocalFrameOn_univ o
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  exact (huS.hasRelativeIntersection_iff hα hJ he hψ hvS' hu hv hS hS').trans
    (hl.hasRelativeIntersection_iff hα he hψ hS hS' hA hA0)

/-- **Transverse surfaces whose ends are disjoint braids** exist in any two classes. -/
theorem exists_transverse_haveSameClass (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    ∃ (S S' : Parametrisation M) (l : ℤ) (A : Finset (S.Domain × S'.Domain)),
      IsFramedSurface α ψ S ∧ IsFramedSurface α ψ S' ∧ HaveSameClass α u S ∧ HaveSameClass α v S' ∧
        HasTotalLinking α ψ S S' l ∧
        (A : Set (S.Domain × S'.Domain)) =
          {r ∈ S.interior ×ˢ S'.interior | S.map r.1 = S'.map r.2} ∧
        ∀ r ∈ A, intersectionSign α S.map S'.map r.1 r.2 ≠ 0 := by
  obtain ⟨e, he⟩ := exists_isLocalFrameOn_univ o
  obtain ⟨f, g, l, hf, huf, hg, hvg, hl⟩ := exists_hasTotalLinking hα hψ hu hv
  obtain ⟨q, hq⟩ := exists_hasRelativeIntersection hα he hψ hf hg
  obtain ⟨σ, C, hC⟩ := hf.exists_ends hα
  obtain ⟨_, _, _, hfs, -⟩ := id hf
  obtain ⟨_, _, _, hgs, -⟩ := id hg
  obtain ⟨g', A, hg', hA, hA0⟩ := exists_isPushed_id hα hfs hgs (fun p hp => (hC p hp).1.1)
    (hl.exists_eq_sub hα he hq).1
  obtain ⟨h1, h2⟩ := haveSameClass_of_isPushed hα hg hg'
  exact ⟨u.withMap f, (v.withMap g).withMap g', l, A, hf, h1, huf, hvg.trans h2,
    hl.of_isPushed hg', hA, hA0⟩

end RefinedNotions
