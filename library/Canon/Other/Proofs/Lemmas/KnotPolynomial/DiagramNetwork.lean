import Canon.Other.Proofs.Knot.Diagram.Cable
import Mathlib.Data.Fintype.Pi

/-!
# State sums over labellings of the edges of a diagram

The edges of an oriented diagram are named by the visits at which they end. A state gives each
edge a label; each crossing weighs the labels before and after it, upper strand first, and each
edge weighs its own label.
-/

namespace Canon.LinkDiagram

variable (D : LinkDiagram) {ι R : Type*} [CommRing R]

/-- The weight of a labelling of the edges. -/
def stateWeight (W : Bool → ι → ι → ι → ι → R) (μ : Fin D.numCrossings × Bool → ι → R)
    (l : Fin D.numCrossings × Bool → ι) : R :=
  (∏ c, W (D.isPositive c) (l (c, true)) (l (c, false))
      (l (D.nextVisit (c, true))) (l (D.nextVisit (c, false)))) *
    ∏ v, μ v (l v)

/-- The sum of the weights of all labellings of the edges. -/
def stateWeightSum [Fintype ι] (W : Bool → ι → ι → ι → ι → R)
    (μ : Fin D.numCrossings × Bool → ι → R) : R :=
  ∑ l : Fin D.numCrossings × Bool → ι, D.stateWeight W μ l

/-- The sum over the labellings with a given label on one edge, that edge not weighted. -/
def cutWeightSum [Fintype ι] [DecidableEq ι] (W : Bool → ι → ι → ι → ι → R)
    (μ : Fin D.numCrossings × Bool → ι → R) (v₀ : Fin D.numCrossings × Bool) (a : ι) : R :=
  ∑ l : Fin D.numCrossings × Bool → ι with l v₀ = a,
    D.stateWeight W (Function.update μ v₀ 1) l

end Canon.LinkDiagram
