/-
Small 3-manifolds have a finite-dimensional skein module at `A = -1`.
-/
import Canon.Manifold3.Small
import Canon.Skein.Module
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Bullock's finiteness theorem for small 3-manifolds

The specialisation at `A = -1` of the Kauffman bracket skein module of a compact orientable
3-manifold, with complex coefficients, is `Skein.SkeinModule o ℂ (-1)`.  The theorem says that it
is finite-dimensional when the manifold is small.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Bullock, Theorem 11.**  Let `M` be a compact orientable 3-manifold, possibly with boundary,
with an orientation `o`.  If `M` is small, then the Kauffman bracket skein module of `M` over `ℂ`
at `A = -1` is a finite-dimensional complex vector space.

Catalogue: qt-thm-small-3-manifolds-have-finite-dimensional-skein-module-based
First proved or stated (we believe): Bullock (1997), Rings of SL2(C)-characters and the Kauffman bracket skein module. -/
theorem finite_skeinModule_of_isSmall {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (hM : IsSmall M) :
    Module.Finite ℂ (Skein.SkeinModule o ℂ (-1)) := sorry

end Manifold3
