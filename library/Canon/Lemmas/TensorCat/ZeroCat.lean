/-
The zero category as a finite abelian category.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The zero category

The category with one object and one morphism is abelian, linear over every ring and finite;
its object is a zero object.

* `TensorCat.ZeroCat`: the zero category, with its linear, abelian and finite structure.
* `TensorCat.isRightExactLinear_toZeroCat`: every functor into it is right exact linear.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The type of objects of the zero category: a type with one element. Its only field is a
trivial statement that mentions the universe `v` in which the morphisms will live, so that
the category structure is determined by the type. -/
structure ZeroCat : Type u where
  /-- A trivial statement, recording the universe of the morphisms. -/
  trivial_hom : ∀ _ : Sort v, True := fun _ => trivial


namespace ZeroCat

/-- The zero category: one object and one morphism. -/
instance category : Category.{v} ZeroCat.{v, u} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance subsingleton_hom (x y : ZeroCat.{v, u}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton PUnit.{v + 1})

instance subsingleton : Subsingleton ZeroCat.{v, u} :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

instance inhabited : Inhabited ZeroCat.{v, u} :=
  ⟨⟨fun _ => trivial⟩⟩

instance preadditive : Preadditive ZeroCat.{v, u} where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit.{v + 1})
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ := rfl

instance linear (k : Type w) [Semiring k] : Linear k ZeroCat.{v, u} where
  homModule _ _ := inferInstanceAs (Module k PUnit.{v + 1})
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ _ _ := rfl

/-- Every object of the zero category is a zero object. -/
theorem isZero (x : ZeroCat.{v, u}) : IsZero x :=
  (IsZero.iff_id_eq_zero x).2 (Subsingleton.elim _ _)

section Limits

variable {J : Type*} [Category J]

/-- Every cone in the zero category is a limit cone. -/
def isLimit {F : J ⥤ ZeroCat.{v, u}} (c : Cone F) : IsLimit c where
  lift _ := PUnit.unit
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- Every cocone in the zero category is a colimit cocone. -/
def isColimit {F : J ⥤ ZeroCat.{v, u}} (c : Cocone F) : IsColimit c where
  desc _ := PUnit.unit
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

instance hasLimitsOfShape : HasLimitsOfShape J ZeroCat.{v, u} :=
  ⟨fun F => ⟨⟨⟨⟨default, { app := fun _ => PUnit.unit }⟩, isLimit _⟩⟩⟩⟩

instance hasColimitsOfShape : HasColimitsOfShape J ZeroCat.{v, u} :=
  ⟨fun F => ⟨⟨⟨⟨default, { app := fun _ => PUnit.unit }⟩, isColimit _⟩⟩⟩⟩

end Limits

/-- The zero category is abelian. -/
instance abelian : Abelian ZeroCat.{v, u} where
  has_finite_products := ⟨fun _ => inferInstance⟩
  has_kernels := ⟨fun _ => inferInstance⟩
  has_cokernels := ⟨fun _ => inferInstance⟩
  normalMonoOfMono _ _ := ⟨⟨default, 0, Subsingleton.elim _ _, isLimit _⟩⟩
  normalEpiOfEpi _ _ := ⟨⟨default, 0, Subsingleton.elim _ _, isColimit _⟩⟩

/-- The zero category is a finite abelian category over every field: its only object is a
zero object, so it has no simple object. -/
instance isFiniteAbelian (k : Type w) [Field k] : IsFiniteAbelian k ZeroCat.{v, u} where
  abelian := ⟨abelian, rfl⟩
  finite_hom _ _ := inferInstanceAs (Module.Finite k PUnit.{v + 1})
  hasFiniteLength x := HasFiniteLength.zero x (isZero x)
  enoughProjectives :=
    ⟨fun x => ⟨{ p := x
                 projective := ⟨fun _ _ _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩
                 f := 𝟙 x }⟩⟩
  finite_simples := ⟨0, fun i => i.elim0, fun i => i.elim0,
    fun x _ => absurd (isZero x) (Simple.not_isZero x)⟩

end ZeroCat

section Functor

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]

/-- Every functor into the zero category is right exact linear. -/
theorem isRightExactLinear_toZeroCat (F : M ⥤ ZeroCat.{v, u}) : IsRightExactLinear k F :=
  ⟨⟨Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ _ => ⟨⟨fun _ => ⟨ZeroCat.isColimit _⟩⟩⟩⟩⟩

end Functor

end TensorCat
