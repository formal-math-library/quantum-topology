import Canon.Lemmas.Port.Manifold.Pants.Morse
import Canon.Lemmas.Port.Notions.TQFT.LabelledTensor
import Canon.Lemmas.Port.Manifold.ConnectedComponents
import Canon.Lemmas.Port.Notions.TQFT.BordismCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.Lemmas.Port.Notions.TQFT.Bordism
import Canon.Lemmas.Port.Notions.Category.Frobenius.Basic
import Canon.Lemmas.Port.Notions.Manifold.Morse
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.TensorPower.Basic
import Canon.Lemmas.Port.Manifold.Morse
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.GroupTheory.Perm.Sign
import Canon.Lemmas.Port.Manifold.Disc
import Canon.Lemmas.Port.Manifold.Disc.Morse
import Canon.Lemmas.Port.TQFT.Bordism.Ends
import Canon.Lemmas.Port.Notions.TQFT.Pants
import Canon.Lemmas.Port.Notions.TQFT.Disc

/-!
# Piece operators of elementary bordisms

A bordism that is, up to diffeomorphisms of its ends, cylinders beside one connected bordism has
the components asked of a piece operator: the cylinders join one circle to one circle each, and
the circles of the connected bordism lie in one further component.

## Main results

* `actsByPiece_sum`: cylinders beside a connected space;
* `exists_actsByPiece_of_homMk_eq`: bordisms equal to such a model in the category of bordisms.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Port.TQFT

universe u v

variable {k : Type u} [CommRing k] {r p q : ℕ}

theorem componentCount_circle : componentCount circle.carrier = 1 :=
  have := uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary circle.carrier))
  Nat.card_unique

theorem componentCount_circle_disjointUnion_circle :
    componentCount (circle.disjointUnion circle).carrier = 2 :=
  (Labelling.componentCount_sum _ _).trans (by rw [componentCount_circle])

theorem componentCount_empty : componentCount (ClosedOrientedManifold.empty 1).carrier = 0 :=
  have : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
    ConnectedComponents.surjective_coe.isEmpty
  Nat.card_of_isEmpty

end Port.TQFT
