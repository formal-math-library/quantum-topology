import Canon.Lemmas.StringNet.CylinderNotId
import Canon.Lemmas.StringNet.VecGFlat
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# A cylinder whose state-sum operator is not the identity

For the spherical fusion category of graded vector spaces of a nontrivial finite group `G`,
the state-sum operator of the cylinder over the sphere with two vertices joined by two edges
is not the identity: the state space of that decomposition has dimension the order of `G`,
while the image of the operator is isomorphic to the string-net space of the sphere, a line.
So the operator of the cylinder is a projector that is not the identity in general, and the
state-sum operators of two decompositions of one surface are isomorphisms between the images
of these projectors only.

## Main results

* `StringNet.one_lt_finrank_stateSpace_bigonSphere_vecG`: the state space has dimension
  greater than one.
* `StringNet.weightedCylinderSum_bigonSphere_vecG_ne_id`: the operator of the cylinder is not
  the identity.
-/

namespace StringNet

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CombinatorialMapB

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G] [Nontrivial G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For graded vector spaces of a nontrivial finite group, the state space of the sphere with
two vertices joined by two edges has dimension greater than one. -/
theorem one_lt_finrank_stateSpace_bigonSphere_vecG (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true) :
    1 < Module.finrank k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]) := by
  rw [finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3]
  exact Finite.one_lt_card

/-- **The state-sum operator of the cylinder is not the identity in general**: for graded
vector spaces of a nontrivial finite group, over an algebraically closed field of
characteristic zero, the operator of the cylinder over the sphere with two vertices joined by
two edges is not the identity, for every choice of square roots of the dimensions of the
simple objects. -/
theorem weightedCylinderSum_bigonSphere_vecG_ne_id [IsAlgClosed k] [CharZero k]
    (o : Orientation bigonSphere) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : SimpleClass (VecG k ω) → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k (C := VecG k ω) bigonSphere o ![0, 1] r ≠ LinearMap.id :=
  weightedCylinderSum_bigonSphere_ne_id k o ho0 ho3 r hr
    (one_lt_finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3)

end StringNet
