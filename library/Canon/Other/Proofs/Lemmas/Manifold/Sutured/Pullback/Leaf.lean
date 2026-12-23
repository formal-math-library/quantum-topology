import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# Leaves of the edge along a sheet

A leaf is a component of one part of the edge off the rim of a sheet that touches the rim and
stays off the sutures. A bad leaf is a disc or a coherent annulus.

## Main definitions

* `Canon.Sutured.Piece.IsLeaf`, `Canon.Sutured.Piece.IsIncoherent`
* `Canon.Sutured.Piece.HasNoBadLeaf`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace Piece

variable (P : Piece N)

/-- A component of one part of the edge off the rim that touches the rim and whose closure
misses the sutures. -/
def IsLeaf (φ : N → ℂ) (L : Set N) : Prop :=
  ∃ x, (x ∈ P.rPlus \ P.rim φ ∧ L = connectedComponentIn (P.rPlus \ P.rim φ) x ∨
      x ∈ P.rMinus \ P.rim φ ∧ L = connectedComponentIn (P.rMinus \ P.rim φ) x) ∧
    Disjoint (closure L) P.sutures ∧ (closure L ∩ P.rim φ).Nonempty

/-- The two sides of the rim that `L` touches are not all of one sign. -/
def IsIncoherent (φ : N → ℂ) (L : Set N) : Prop :=
  (∃ x ∈ P.rim φ ∩ closure L, ∃ᶠ y in 𝓝[L] x, 0 < (φ y).im) ∧
    ∃ x ∈ P.rim φ ∩ closure L, ∃ᶠ y in 𝓝[L] x, (φ y).im < 0

/-- No leaf is a disc or a coherent annulus. -/
def HasNoBadLeaf (φ : N → ℂ) : Prop :=
  ∀ L, P.IsLeaf φ L →
    eulerCharacteristic (closure L) < 0 ∨ eulerCharacteristic (closure L) = 0 ∧ P.IsIncoherent φ L

end Piece

end Canon.Sutured

end
