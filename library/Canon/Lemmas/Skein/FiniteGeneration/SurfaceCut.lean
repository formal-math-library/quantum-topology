/-
Cut systems of closed surfaces and of the interiors of compact pieces of a surface.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Skein.FiniteGeneration.BordismCut
import Canon.Lemmas.Skein.FiniteGeneration.CutEmbedding

/-!
# Cut systems of closed surfaces and of compact pieces

Every two-dimensional bordism has a cut system (`BordismB.exists_cutSystem`).  This file states
the two forms in which this is used for the skein algebras of surfaces of finite type: a closed
oriented surface is a bordism between empty one-manifolds, and a compact piece of an open
surface is the image of a bordism under an embedding.

## Main results

* `Skein.exists_cutSystem_of_compactSpace`: every closed oriented surface charted over the
  half-plane has a cut system.
* `Skein.exists_cutSystem_opens`: the image of the interior of a two-dimensional bordism under
  an embedding into a surface has a cut system.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein

/-- **Every closed oriented surface has a cut system.**  A compact Hausdorff oriented surface
without boundary, charted over the half-plane, has a cut system: it is a bordism between two
empty one-manifolds. -/
theorem exists_cutSystem_of_compactSpace (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    [BoundarylessManifold (𝓡∂ 2) X] (o : Manifold.Orientation (𝓡∂ 2) X) :
    Nonempty (CutSystem (𝓡∂ 2) X) :=
  (BordismB.exists_cutSystem (BordismB.ofClosed (M := BordismB.ClosedOrientedManifold.empty 1)
    (N := BordismB.ClosedOrientedManifold.empty 1) X o)).map CutSystem.ofClosed

/-- **The interior of an embedded bordism has a cut system.**  Let `e` be a continuous injective
map of a two-dimensional bordism `W` into a Hausdorff surface `F` which is a local
diffeomorphism at the interior points of `W`.  Then the image `U` of the interior of `W`, an
open subset of `F`, has a cut system. -/
theorem exists_cutSystem_opens {M N : BordismB.ClosedOrientedManifold 1} (W : BordismB M N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]
    {e : W.carrier → F} (he : Continuous e) (hinj : Injective e)
    (hloc : ∀ w, (𝓡∂ 2).IsInteriorPoint w → IsLocalDiffeomorphAt (𝓡∂ 2) I ∞ e w) (U : Opens F)
    (hU : e '' (𝓡∂ 2).interior W.carrier = U) : Nonempty (CutSystem I U) :=
  (BordismB.exists_cutSystem W).map fun C => C.mapOpens e he hinj hloc U hU

end Skein
