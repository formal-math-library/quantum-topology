import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.StringNet.Basic

/-!
# Words in a pointed category

The pointed category `TensorCat.Pointed b` of a bicharacter `b` on a commutative group `G`
has the elements of `G` as objects, and a morphism between two objects is a scalar when their
degrees agree. This file computes the degree of the products of objects that occur as the
words of the faces of a combinatorial map with objects on its edges.

## Main results

* `TensorCat.Pointed.finrank_unit_hom`: the space of morphisms from the unit object to an
  object is a line when the degree of the object is zero, and zero otherwise.
* `TensorCat.Pointed.deg_listObj`, `TensorCat.Pointed.deg_listObj_leg`: the degree of a
  product of a list of objects is the sum of the degrees; along darts of a combinatorial map
  the degree of the label of the edge is negated on the darts that are not positive.
-/

universe v u t

namespace TensorCat.Pointed

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] {b : Bicharacter G k}

/-- The space of morphisms from the unit object to an object of a pointed category is a line
when the degree of the object is zero, and it is zero otherwise. -/
theorem finrank_unit_hom [DecidableEq G] (x : Pointed b) :
    Module.finrank k (𝟙_ (Pointed b) ⟶ x) = if x.deg = 0 then 1 else 0 := by
  rw [finrank_hom]
  exact if_congr eq_comm rfl rfl

/-- The degree of a product of a list of objects of a pointed category is the sum of the
degrees. -/
theorem deg_listObj {ι : Type*} (x : ι → Pointed b) (L : List ι) :
    (listObj x L).deg = (L.map fun i => (x i).deg).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

/-- The degree of the product of the labels along a list of darts of a combinatorial map: the
sum of the degrees of the labels of their edges, negated on the darts that are not positive. -/
theorem deg_listObj_leg {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (l : E → Pointed b) (L : List D) :
    (listObj (leg M o l) L).deg = (L.map fun d =>
      if o.1 d = true then (l (M.edge d)).deg else -(l (M.edge d)).deg).sum := by
  rw [deg_listObj]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  cases h : o.1 d <;> simp [leg, signed, h]

end TensorCat.Pointed
