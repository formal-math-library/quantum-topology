/-
A coloured normal curve of a surface without finitely many points which is a smooth multicurve
of the surface is an even diagram of the surface.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Surface.EvenColouring
import Canon.Lemmas.Surface.NormalSign.Sign
import Canon.Lemmas.Surface.SmoothMulticurveEssential

/-!
# Coloured normal curves of a filled surface are even diagrams

Let `U` be the complement of finitely many points of a surface `S` without boundary, with a
smooth ideal triangulation, and let `C` be a subset of `U` in normal position whose edge numbers
come from corner numbers which agree modulo `2`, up to a colour of the faces, across every edge.
Then `C`, seen in `S`, is the zero set of a continuous function taking both signs near each of
its points (`Surface.IdealTriangulation.IsNormalCurve.exists_continuous_sign`).  If `C` is
moreover a smooth multicurve of `S`, it is a multicurve
(`Surface.IsSmoothMulticurve.isMulticurve`), and a two-coloured multicurve is an even diagram
(`Surface.IsMulticurve.isEvenDiagram_of_sign`).

## Main results

* `Surface.IdealTriangulation.IsNormalCurve.isEvenDiagram_image_val_of_colouring`: the
  statement above.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A coloured normal curve which is a smooth multicurve of the filled surface is an even
diagram.**  Let `U` be an open subset with finite complement of a Hausdorff oriented surface `S`
without boundary with a countable basis, and let `C` be a subset of `U` in normal position for a
smooth ideal triangulation of `U`, with edge numbers `k (side f j) = x f j + x f (j + 1)` for
corner numbers `x`, and `c` a colouring of the faces with `c f + x f j = c g + x g (l + 1)`
whenever the side `j` of `f` and the side `l` of `g` are two different sides with the same edge.
If `C` is a smooth multicurve of `S`, then it is an even diagram of `S`: a multicurve which meets
every simple closed curve of `S` an even number of times. -/
theorem IsNormalCurve.isEvenDiagram_image_val_of_colouring [BoundarylessManifold (𝓡∂ 2) S]
    [SecondCountableTopology S] {F E : Type*} {U : Opens S} (hU : ((U : Set S)ᶜ).Finite)
    {lam : IdealTriangulation U F E} (oS : Manifold.Orientation (𝓡∂ 2) S)
    {o : Manifold.Orientation (𝓡∂ 2) U} (h : lam.IsSmooth (𝓡∂ 2) o) {C : Set U} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S))
    (x : F → Fin 3 → ℕ) (hk : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) (c : F → ZMod 2)
    (hc : ∀ f j g l, (f, j) ≠ (g, l) → lam.side f j = lam.side g l →
      c f + x f j = c g + x g (l + 1)) :
    IsEvenDiagram (Subtype.val '' C : Set S) := by
  obtain ⟨σ, hσ, hzero, hsign⟩ := hC.exists_continuous_sign hU h x hk c hc
  -- planar charts: every point of a surface without boundary is an interior point
  have hX : ∀ p : S, ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source := fun p => by
    obtain ⟨e, hp, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ 2) Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
      (BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 2) (x := p)) Filter.univ_mem
    exact ⟨e, hp⟩
  exact (hmc.isMulticurve oS).isEvenDiagram_of_sign hX hσ hzero hsign

end IdealTriangulation

end Surface
