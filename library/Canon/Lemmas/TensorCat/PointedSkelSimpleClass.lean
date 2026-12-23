/-
The isomorphism classes of simple objects of the skeletal pointed category.
-/
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Classes of simple objects of the skeletal pointed category

Every object of `TensorCat.PointedSkel k A` over a field is simple and two objects are isomorphic
exactly when their labels agree, so the isomorphism classes of simple objects are the labels.

## Main results

* `TensorCat.PointedSkel.simpleClassEquiv`: the labels are the classes of simple objects.
* `TensorCat.PointedSkel.out_simpleClassEquiv`: the chosen representative of the class of a label
  is the object with that label.
* `TensorCat.PointedSkel.finsum_simpleClass`: a sum over the classes of simple objects of a
  function of the chosen representatives is a sum over the labels.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory

universe w u

variable (k : Type w) [Field k] (A : Type u)

/-- The classes of simple objects of the skeletal pointed category are the labels: a label `g`
gives the class of the object labelled `g`. -/
noncomputable def simpleClassEquiv : A ≃ SimpleClass (PointedSkel k A) where
  toFun g := SimpleClass.mk ⟨g⟩
  invFun a := a.out.as
  left_inv g := as_eq_of_iso (SimpleClass.nonempty_out_mk_iso (⟨g⟩ : PointedSkel k A)).some
  right_inv a := SimpleClass.mk_out a

variable {k A}

/-- The chosen representative of the class of a label is the object with that label. -/
theorem out_simpleClassEquiv (g : A) : (simpleClassEquiv k A g).out = ⟨g⟩ :=
  congrArg PointedSkel.mk ((simpleClassEquiv k A).left_inv g)

/-- The class of a label is the class whose chosen representative has that label. -/
theorem simpleClassEquiv_out_as (a : SimpleClass (PointedSkel k A)) :
    simpleClassEquiv k A a.out.as = a :=
  (simpleClassEquiv k A).right_inv a

/-- A sum over the classes of simple objects of a function of the chosen representatives is the
sum over the labels of the function of the objects. -/
theorem finsum_simpleClass {N : Type*} [AddCommMonoid N] (f : PointedSkel k A → N) :
    ∑ᶠ a : SimpleClass (PointedSkel k A), f a.out = ∑ᶠ g : A, f ⟨g⟩ := by
  rw [← finsum_comp_equiv (simpleClassEquiv k A)]
  exact finsum_congr fun g => by rw [out_simpleClassEquiv]

/-- A sum over the classes of simple objects of a function of the chosen representatives, for a
finite set of labels. -/
theorem finsum_simpleClass_eq_sum [Fintype A] {N : Type*} [AddCommMonoid N]
    (f : PointedSkel k A → N) :
    ∑ᶠ a : SimpleClass (PointedSkel k A), f a.out = ∑ g : A, f ⟨g⟩ := by
  rw [finsum_simpleClass, finsum_eq_sum_of_fintype]

end PointedSkel

end TensorCat
