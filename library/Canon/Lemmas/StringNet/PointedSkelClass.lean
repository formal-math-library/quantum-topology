import Canon.Lemmas.StringNet.PointedSkel
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Classes of simple objects and weights for the pointed category of a group

In `TensorCat.PointedSkel k A`, for a group `A` and a field `k`, every object is simple and the
isomorphism classes of simple objects are the elements of `A`. The file gives this bijection,
the dimension of the space of vertex colours of a face, and two linear functions on the
string-net space read off from the coefficients `StringNet.pointedCoeff`: the product of the
scalars at the vertices of a graph, for all graphs and for the graphs with given labels on
the strands. Classes of graphs are told apart by them in tests.

## Main results

* `TensorCat.PointedSkel.classOf`, `TensorCat.PointedSkel.classDeg`: the classes of simple
  objects are the elements of the group.
* `TensorCat.PointedSkel.finrank_unit_hom_boundaryWord`: the dimension of the space of vertex
  colours of a face.
* `StringNet.pointedWeight`, `StringNet.pointedWeightAt`: the product of the scalars at the
  vertices, for all graphs and for the graphs with given labels on the strands.
-/

universe w u t

namespace TensorCat.PointedSkel

open CategoryTheory MonoidalCategory StringNet

section Classes

variable (k : Type w) [Field k] {A : Type u}

/-- The class of the simple object with label `g`. -/
def classOf (g : A) : SimpleClass (PointedSkel k A) :=
  SimpleClass.mk (⟨g⟩ : PointedSkel k A)

variable {k}

/-- The label of a class of simple objects: the label of its chosen representative. -/
noncomputable def classDeg (a : SimpleClass (PointedSkel k A)) : A :=
  a.out.as

/-- The class of the object with label `g` has label `g`. -/
@[simp]
theorem classDeg_classOf (g : A) : classDeg (classOf k g) = g := by
  have h : Nonempty ((classOf k g).out ≅ (⟨g⟩ : PointedSkel k A)) :=
    Quotient.exact (Quotient.out_eq (classOf k g))
  exact nonempty_iso_iff.1 h

/-- A class of simple objects is the class of the object with its label. -/
@[simp]
theorem classOf_classDeg (a : SimpleClass (PointedSkel k A)) : classOf k (classDeg a) = a := by
  have h : classOf k (classDeg a) = Quotient.mk _ (Quotient.out a) :=
    Quotient.sound (nonempty_iso_iff.2 rfl)
  exact h.trans (Quotient.out_eq a)

variable (k A) in
/-- The classes of simple objects of the skeletal pointed category are the labels. -/
noncomputable def classEquiv : SimpleClass (PointedSkel k A) ≃ A where
  toFun := classDeg
  invFun := classOf k
  left_inv := classOf_classDeg
  right_inv := classDeg_classOf

end Classes

section Boundary

variable {k : Type w} [Field k] {A : Type u} [Group A]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The label of the product of the colours of the strands that leave a face: the product of
the labels of the edges of its sides, inverted on the sides that are not positive. -/
theorem boundaryWord_as (X : E → PointedSkel k A) (f : F) :
    (boundaryWord M o base X f).as =
      ((walk M (base f)).map fun d =>
        if o.1 d = true then (X (M.edge d)).as else (X (M.edge d)).as⁻¹).prod := by
  rw [boundaryWord, listObj_as]
  exact congrArg List.prod (List.map_congr_left fun d _ => signed_as _ _)

/-- The space of vertex colours of a face is a line when the product of the labels along the
face is trivial, and is zero otherwise. -/
theorem finrank_unit_hom_boundaryWord [DecidableEq A] (X : E → PointedSkel k A) (f : F) :
    Module.finrank k (𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) =
      if ((walk M (base f)).map fun d =>
        if o.1 d = true then (X (M.edge d)).as else (X (M.edge d)).as⁻¹).prod = 1 then 1
      else 0 := by
  rw [finrank_hom, boundaryWord_as, tensorUnit_as]
  simp only [eq_comm]

end Boundary

end TensorCat.PointedSkel

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorCat.PointedSkel

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- The product of the scalars of the vertices of a coloured graph in the skeletal pointed
category of a group, as a linear function on the string-net space, when every face is walked
from one of its own sides: the sum of the coefficients `StringNet.pointedCoeff` of a class. -/
noncomputable def pointedWeight (hbase : ∀ f, M.face (base f) = f) :
    space k (PointedSkel k A) M o base →ₗ[k] k :=
  have : Finite F := Finite.of_surjective _ M.face_surjective
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite F
  Finsupp.linearCombination k (fun _ : E → A => (1 : k)) ∘ₗ pointedCoeff k M o base hbase

/-- The value of the weight on the class of a coloured graph: the product of the scalars of its
vertices. -/
@[simp]
theorem pointedWeight_mk (hbase : ∀ f, M.face (base f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedWeight hbase (mk k M o base X ψ) = ∏ᶠ f, (ψ f).1 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite F
  rw [pointedWeight, LinearMap.comp_apply, pointedCoeff_mk, Finsupp.linearCombination_single,
    smul_eq_mul, mul_one, finprod_eq_prod_of_fintype]

/-- The product of the scalars of the vertices of the coloured graphs whose strands have the
labels `c`, and zero on all other coloured graphs, as a linear function on the string-net
space, when every face is walked from one of its own sides: the coefficient
`StringNet.pointedCoeff` of a class at `c`. -/
noncomputable def pointedWeightAt (hbase : ∀ f, M.face (base f) = f) (c : E → A) :
    space k (PointedSkel k A) M o base →ₗ[k] k :=
  have : Finite F := Finite.of_surjective _ M.face_surjective
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite F
  Finsupp.lapply c ∘ₗ pointedCoeff k M o base hbase

open Classical in
/-- The value of the weight for the labels `c` on the class of a coloured graph: the product of
the scalars of its vertices when the strands have the labels `c`, and zero otherwise. -/
@[simp]
theorem pointedWeightAt_mk (hbase : ∀ f, M.face (base f) = f) (c : E → A)
    (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedWeightAt hbase c (mk k M o base X ψ) =
      if ∀ e, (X e).as = c e then ∏ᶠ f, (ψ f).1 else 0 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite F
  rw [pointedWeightAt, LinearMap.comp_apply, pointedCoeff_mk, Finsupp.lapply_apply,
    Finsupp.single_apply, finprod_eq_prod_of_fintype]
  by_cases h : ∀ e, (X e).as = c e
  · rw [if_pos h, if_pos (funext h)]
  · rw [if_neg h, if_neg fun h' => h (congrFun h')]

end StringNet
