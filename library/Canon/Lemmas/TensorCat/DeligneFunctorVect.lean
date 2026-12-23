/-
Functors of two variables on finite-dimensional vector spaces: the interchange isomorphism
of a braided monoidal category and zero functors.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.Vec
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors of two variables on vector spaces

* `TensorCat.tensorLeftTensorIso V W`: in a braided monoidal category the functors
  `(X, Y) ↦ (V ⊗ W) ⊗ (X ⊗ Y)` and `(X, Y) ↦ (V ⊗ X) ⊗ (W ⊗ Y)` are isomorphic.
* `TensorCat.isoOfForallIsZero`: two functors of two variables whose values are zero objects
  are isomorphic.
* For finite-dimensional vector spaces: tensoring with a space is right exact and linear
  (`fgModuleCat_isRightExactLinear_tensorLeft`), isomorphic spaces have the same dimension
  (`fgModuleCat_finrank_eq_of_iso`), the tensor product with a zero object is a zero object,
  the identity functor is not isomorphic to a zero functor and a zero functor is not an
  equivalence.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

open scoped ZeroObject

universe w v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The interchange isomorphism of a braided monoidal category as an isomorphism of functors
of two variables: `(V ⊗ W) ⊗ (X ⊗ Y) ≅ (V ⊗ X) ⊗ (W ⊗ Y)`, naturally in `X` and `Y`. -/
def tensorLeftTensorIso (V W : C) :
    curriedTensor C ⋙ (Functor.whiskeringRight C C C).obj (tensorLeft (V ⊗ W)) ≅
      tensorLeft V ⋙ curriedTensor C ⋙ (Functor.whiskeringLeft C C C).obj (tensorLeft W) :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents
      (fun Y => ⟨tensorμ V W X Y, tensorδ V W X Y, tensorμ_tensorδ V W X Y,
        tensorδ_tensorμ V W X Y⟩)
      (fun {Y Y'} g => by simpa using tensorμ_natural_right V W (𝟙 X) g))
    (fun {X X'} f => by
      ext Y
      simpa using tensorμ_natural_right V W f (𝟙 Y))

end Braided

section Zero

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]
variable {E : Type u} [Category.{v} E] [HasZeroMorphisms E]

/-- Two functors of two variables all of whose values are zero objects are isomorphic. -/
noncomputable def isoOfForallIsZero {S S' : A ⥤ B ⥤ E} (hS : ∀ X Y, IsZero ((S.obj X).obj Y))
    (hS' : ∀ X Y, IsZero ((S'.obj X).obj Y)) : S ≅ S' :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun Y => (hS X Y).iso (hS' X Y))
      (fun _ => (hS _ _).eq_of_src _ _))
    (fun _ => by
      ext Y
      exact (hS _ _).eq_of_src _ _)

end Zero

section Vect

variable (k : Type w) [Field k]

/-- Tensoring with a finite-dimensional vector space is a right exact linear functor. -/
theorem fgModuleCat_isRightExactLinear_tensorLeft (V : FGModuleCat.{w} k) :
    IsRightExactLinear k (tensorLeft V) :=
  (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory).1 V

variable {k}

/-- Isomorphic finite-dimensional vector spaces have the same dimension. -/
theorem fgModuleCat_finrank_eq_of_iso {X Y : FGModuleCat.{w} k} (i : X ≅ Y) :
    finrank k X = finrank k Y :=
  (FGModuleCat.isoToLinearEquiv i).finrank_eq

/-- The tensor product of a zero object with a finite-dimensional vector space is a zero
object. -/
theorem fgModuleCat_isZero_tensor_left {X : FGModuleCat.{w} k} (hX : IsZero X)
    (Y : FGModuleCat.{w} k) : IsZero (X ⊗ Y : FGModuleCat.{w} k) := by
  rw [fgModuleCat_isZero_iff_finrank] at hX ⊢
  rw [Witnesses.fgModuleCat_finrank_tensor, hX, zero_mul]

variable (k)

/-- The identity functor of finite-dimensional vector spaces is not isomorphic to the zero
functor. -/
theorem fgModuleCat_isEmpty_iso_id_const_zero :
    IsEmpty (𝟭 (FGModuleCat.{w} k) ≅ (Functor.const (FGModuleCat.{w} k)).obj 0) :=
  ⟨fun i => Witnesses.fgModuleCat_not_isZero_unit
    ((isZero_zero _).of_iso (i.app (𝟙_ (FGModuleCat.{w} k))))⟩

/-- The zero functor of finite-dimensional vector spaces is not an equivalence. -/
theorem fgModuleCat_not_isEquivalence_const_zero :
    ¬ ((Functor.const (FGModuleCat.{w} k)).obj (0 : FGModuleCat.{w} k)).IsEquivalence := by
  intro h
  obtain ⟨X, ⟨i⟩⟩ := h.essSurj.mem_essImage (𝟙_ (FGModuleCat.{w} k))
  exact Witnesses.fgModuleCat_not_isZero_unit ((isZero_zero _).of_iso i.symm)

end Vect

end TensorCat
