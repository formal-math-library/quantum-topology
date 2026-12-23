/-
The skein element of a banded graph does not depend on the parameters of the strips.
-/
import Canon.Lemmas.Skein.StripGraph.Final
import Canon.Lemmas.Skein.StripGraph.ReparamClass

/-!
# Reparametrised banded graphs

If a banded graph `G'` is obtained from `G` by reversing some edges, by reparametrising each strip
across and by shrinking the discs, the two coloured graphs have one skein element.

## Main results

* `Skein.StripGraph.isColouredSkein_iff_of_reparam`: the two graphs have the same element.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} (G G' : StripGraph F nV nE)
  {colour : Fin nE → ℕ} {rev : Fin nE → Bool}

/-- **Reparametrised graphs have the same skein element.**  `G'` has the edges of `G`, some of
them reversed, its discs lie in those of `G` and its strips are those of `G` reparametrised
across by injective continuous maps of `[-1, 1]` into itself. -/
theorem isColouredSkein_iff_of_reparam (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    {φ : Fin nE → ℝ → ℝ}
    (hends : ∀ e b, G'.ends e b = G.ends e (xor b (rev e)))
    (hdisc : ∀ v, G'.disc v ⊆ G.disc v)
    (hφc : ∀ e, ContinuousOn (φ e) (Icc (-1) 1)) (hφi : ∀ e, InjOn (φ e) (Icc (-1) 1))
    (hφm : ∀ e, MapsTo (φ e) (Icc (-1) 1) (Icc (-1) 1))
    (hstrip : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      G'.strip e (t, s) = G.strip e (if rev e then 1 - t else t, φ e s))
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hΔ : ∀ e, ∀ j : ℕ, j < colour e →
      IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    G'.IsColouredSkein o A colour x ↔ G.IsColouredSkein o A colour x :=
  (homotopyInvariant o ℂ A).isColouredSkein_iff_of_reparam G G' hends hdisc hφc hφi hφm hstrip
    hadm heven hΔ x

end Skein.StripGraph
