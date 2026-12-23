import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Cuts into taut children

A taut cut of a piece is a sheet without spheres, bad leaves and separating closed components all
whose narrow children are taut.

## Main definitions

* `Canon.Sutured.Piece.IsTautCut`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon.Sutured.Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- `ψ` cuts the piece into taut children of all small widths, by a sheet without spheres, bad
leaves and separating closed components. -/
structure IsTautCut (Q : Piece M) (ψ : M → ℂ) : Prop where
  spheresBoundBalls : Chartwise.SpheresBoundBalls {y | 0 < Q.height y}
  rPlus_nonempty : Q.rPlus.Nonempty
  rMinus_nonempty : Q.rMinus.Nonempty
  isSheet : Q.IsSheet ψ
  sphereFree : SphereFree (Q.sheet ψ)
  isConnected_compl : ∀ y ∈ Q.sheet ψ, Disjoint (connectedComponentIn (Q.sheet ψ) y) Q.edge →
    IsConnected (connectedComponentIn (Q.sheet ψ) y)ᶜ
  hasNoBadLeaf : Q.HasNoBadLeaf ψ
  eventually_taut : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q', Q.IsChildOfWidth ψ δ Q' → Q'.IsTaut

end Canon.Sutured.Piece

end
