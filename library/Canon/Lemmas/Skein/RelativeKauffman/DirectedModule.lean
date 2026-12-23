/-
The relative Kauffman skein module of directed framed points is that of the directed bands alone.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Quadruples
import Canon.Lemmas.FurtherNotions.TransverseEnds.Regions

/-!
# The relative Kauffman skein module of directed framed points

A band of a relative framed link (`Skein.IsRelLink`) may run through each of its two end intervals
in either direction.  Przytycki and Sikora give the intervals directions, which their bands respect,
and the theorem on the Birman–Murakami–Wenzl algebra is one on these links.  Their skein module does
not depend on the other bands: it is the module of the directed bands alone, with isotopies and
relations through directed bands.

## Main results

* `Skein.RelKauffmanSkeinModule.exists_linearEquiv_directed`: the module of a manifold.
* `Skein.RelKauffmanSkeinModule.exists_linearEquiv_directed_of_convex`: that of a convex region,
  such as the cylinder over a disc.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.RelKauffmanSkeinModule

variable {k : ℕ} (R : Type*) [CommRing R] (a x : Rˣ)

/-- **The relative Kauffman skein module of directed framed points of a manifold** is the module of
the directed bands alone: the free module on the links of bands that respect the directions, up to
isotopy through such links, modulo the relations between their bands. -/
theorem exists_linearEquiv_directed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
    (o : Manifold.Orientation I W) {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    ∃ e : RelKauffmanSkeinModule o univ ξ R a x True ≃ₗ[R]
        Directed.RelKauffmanSkeinModule o univ ξ R a x,
      ∀ L (h : IsDirectedRelLink I univ ξ L), e (mk o univ ξ R a x ⟨L, h.1, fun _ => h⟩) =
        Directed.RelKauffmanSkeinModule.mk o univ ξ R a x ⟨L, h.2⟩ :=
  have hK : IsCompact (⋃ i, ξ i '' Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hξ.1 i).continuousOn
  (((FurtherNotions.TransverseEnds.isPushable_univ hK).isMadeTransverse hξ
    (fun i t ht => mem_iUnion.2 ⟨i, t, ht, rfl⟩) o).exists_linearEquiv R a x).imp
      fun _ he L h => he ⟨L, h.1, fun _ => h⟩

/-- **The relative Kauffman skein module of directed framed points of a convex region** is the
module of the directed bands alone. -/
theorem exists_linearEquiv_directed_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (o : Manifold.Orientation 𝓘(ℝ, E) E) {N : Set E} (hN : Convex ℝ N)
    (hNc : IsClosed N) (hNi : (interior N).Nonempty) {ξ : Fin k → ℝ → E}
    (hξ : IsFramedPoints 𝓘(ℝ, E) N ξ) :
    ∃ e : RelKauffmanSkeinModule o N ξ R a x True ≃ₗ[R]
        Directed.RelKauffmanSkeinModule o N ξ R a x,
      ∀ L (h : IsDirectedRelLink 𝓘(ℝ, E) N ξ L), e (mk o N ξ R a x ⟨L, h.1, fun _ => h⟩) =
        Directed.RelKauffmanSkeinModule.mk o N ξ R a x ⟨L, h.2⟩ :=
  (((FurtherNotions.TransverseEnds.isPushable_of_convex hN hNi).isMadeTransverse hξ
    (fun i t ht => (hξ.2.2.2 i t ht).elim (hNc.frontier_subset ·) And.left) o).exists_linearEquiv
      R a x).imp fun _ he L h => he ⟨L, h.1, fun _ => h⟩

end Skein.RelKauffmanSkeinModule
