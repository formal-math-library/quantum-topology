/-
Lemmas only: the linking number with a connected brane.
-/
import Canon.Lemmas.SkeinCount.Shift.Number

/-!
# The linking number with a connected brane

A connected brane has one linking number with a curve.  It is the number of points of the curve on
the four-chain, if the curve leaves the chain at its boundary.

* `SkeinsOnBranes.NodalMap.chainNumber`: this number.
* `SkeinsOnBranes.NodalMap.LeavesChain.linkingNumber_eq_single`: it is the linking number.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (u : NodalMap E X) (B : BraneFamily σ IM M) (s : ℝ)

open Classical in
/-- The number of interior points of the curve on the four-chain at time `s`, with signs and
weights. -/
def chainNumber : ℤ :=
  ∑ᶠ q : u.carrier × B.Chain,
    if q.1 ∈ (𝓡∂ 2).interior u.carrier then
      B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
        B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2
    else 0

variable {u B s}

/-- The number of points of a slight shift of the curve on the chain of a connected brane. -/
theorem LeavesChain.shiftNumber_eq_single [T2Space X] [PreconnectedSpace M]
    (h : u.LeavesChain B s) (c : B.Chain → ConnectedComponents M) (j : ConnectedComponents M) :
    u.shiftNumber B s c = .single j (u.chainNumber B s) := by
  refine (h.shiftNumber_eq c).trans <| Eq.trans (finsum_congr fun q => ?_)
    ((Finsupp.singleAddHom j).map_finsum_of_injective (Finsupp.single_injective j) _).symm
  rw [Subsingleton.elim (c q.2) j]
  split_ifs
  · rfl
  · exact (Finsupp.single_zero j).symm

/-- The linking number with a connected radial brane. -/
theorem LeavesChain.linkingNumber_eq_single [T2Space X] [PreconnectedSpace M]
    {B : RadialBraneFamily σ IM M} (h : u.LeavesChain B.toBraneFamily s)
    (j : ConnectedComponents M) :
    u.linkingNumber B s = .single j (u.chainNumber B.toBraneFamily s) :=
  h.shiftNumber_eq_single B.chainComponent j

end SkeinsOnBranes.NodalMap

end
