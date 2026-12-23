/-
The Sobolev space of order one on a manifold with a frame, as a space of first-order jets.
-/
import Canon.Lemmas.Manifold.FrameSobolev

/-!
# The Sobolev space `L²_1` as a space of jets

Let `M` be a manifold without boundary with a global frame `e` of vector fields, `V` a real
normed space.  A function of Sobolev class `L²_1` is recorded together with its weak derivatives
along the frame: this makes first-order differential operators with rough coefficients act by
pointwise formulas, with no choice of a weak derivative.

## Main definition

* `Manifold.frameSobolevJets V he`: the space `L²_1` of `V`-valued functions, each with its weak
  derivatives along the frame, as a subspace of the `L²` space of functions with values in
  `V × (ι → V)` for the volume measure of the frame.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

variable (V) in
/-- The Sobolev space `L²_1` of `V`-valued functions on the manifold `M` with frame `e`, with each
function recorded together with its weak derivatives: the space of all square integrable classes
`J` of functions with values in `V × (ι → V)` such that, for every `i`, the component
`x ↦ (J x).2 i` is a weak derivative along `e i` of the component `x ↦ (J x).1`
(`Manifold.IsWeakFrameDeriv`).  It is a linear subspace of the `L²` space of such functions.
The first component is a function of class `L²_1`; on a Hausdorff, σ-compact manifold it
determines the others almost everywhere, so that this is the space `L²_1 (M, V)` with the
derivatives kept as data.  First-order differential operators act on it by pointwise formulas.

The source works on compact manifolds without boundary, where the space `L^p_k (M, E)`, here
with `p = 2`, `k = 1` and `E = M × V`, does not depend on the metric and connection chosen; a
closed oriented three-manifold has a global frame.  Here `M` is any manifold without boundary;
when it is not compact the test functions have compact support and the space depends on the
frame. -/
def frameSobolevJets (he : IsLocalFrameOn I E ∞ e univ) :
    Submodule ℝ (Lp (V × (ι → V)) 2 (frameVolume e)) where
  carrier := {J | ∀ i, IsWeakFrameDeriv he i (fun x => (J x).1) (fun x => (J x).2 i)}
  add_mem' := by
    intro J J' hJ hJ' i
    refine ((hJ i).add (hJ' i)).congr ?_ ?_
    · filter_upwards [Lp.coeFn_add J J'] with x hx
      rw [hx]
      rfl
    · filter_upwards [Lp.coeFn_add J J'] with x hx
      rw [hx]
      rfl
  zero_mem' := by
    intro i
    refine (isWeakFrameDeriv_zero he i).congr ?_ ?_
    · filter_upwards [Lp.coeFn_zero (V × (ι → V)) 2 (frameVolume e)] with x hx
      rw [hx]
      rfl
    · filter_upwards [Lp.coeFn_zero (V × (ι → V)) 2 (frameVolume e)] with x hx
      rw [hx]
      rfl
  smul_mem' := by
    intro c J hJ i
    refine ((hJ i).const_smul c).congr ?_ ?_
    · filter_upwards [Lp.coeFn_smul c J] with x hx
      rw [hx]
      rfl
    · filter_upwards [Lp.coeFn_smul c J] with x hx
      rw [hx]
      rfl

end Manifold
