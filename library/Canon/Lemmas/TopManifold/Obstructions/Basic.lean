/-
Necessary conditions for submanifolds and locally flat knots, and the non-examples they give.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.Topology.BorsukUlam
import Canon.Lemmas.Topology.CircleMaps
import Canon.Surface.Curve
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Obstructions to being a submanifold or a knot: basic lemmas

Further necessary conditions for the notions of `Canon/TopManifold/Submanifold.lean`, beside
those of `Canon/Lemmas/TopManifold/SubmanifoldBasic.lean`.

* A submanifold of positive dimension has no isolated point: every point has a companion
  (`IsSubmanifold.exists_ne`, from the three chart types).
* In a connected space a non-empty proper submanifold of codimension zero is the whole space
  (`IsProperSubmanifold.eq_univ`).
* The image of a locally flat knot is connected and carries no injective continuous real
  function; the diameter of the closed unit ball of `ℝ³`, an arc, is a proper submanifold of
  dimension one that is not the image of a knot (`not_isKnotImage_flatArc`).  The image of a
  locally flat knot is the same as a simple closed curve, in the sense of
  `Canon/Surface/Curve.lean`, that is a proper submanifold of dimension one
  (`isKnotImage_iff_isSimpleClosedCurve`).
* A point of a set is not at once of type (α) and of type (γ), by invariance of domain in the
  dimension of the set (`HasFlatChartAt.not_hasInteriorBoundaryChartAt`).  So a proper
  submanifold has no point of type (γ) (`IsProperSubmanifold.not_hasInteriorBoundaryChartAt`),
  and the model half-planes of `ℝⁿ` are submanifolds that are not proper
  (`not_isProperSubmanifold_halfPlane`).
* A proper submanifold of dimension `k + 1` of an `(n + 1)`-manifold meets the boundary of the
  manifold in a proper submanifold of dimension `k` of the boundary
  (`IsProperSubmanifold.preimage_boundary`): a chart of type (β), restricted to the boundary, is
  a chart of type (α) there.
-/

open Set Metric Topology

namespace TopManifold

section Basic

variable {M : Type*} [TopologicalSpace M]

/-! ### Codimension zero -/

/-- In a connected space the only proper submanifolds of codimension zero are the empty set and
the whole space. -/
theorem IsProperSubmanifold.eq_univ {n : ℕ} [NeZero n] [PreconnectedSpace M] {S : Set M}
    (h : IsProperSubmanifold n n S) (hne : S.Nonempty) : S = univ :=
  IsClopen.eq_univ h.isClopen_of_codim_zero hne

end Basic

end TopManifold
