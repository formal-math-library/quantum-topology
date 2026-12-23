/-
The monoidal category of a system of 6j-symbols.
-/
import Canon.Lemmas.Links3.TensorCat.SixjCoherence
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal category of a system of 6j-symbols

The families of finite-dimensional vector spaces indexed by the labels of a system of 6j-symbols
are a monoidal category, with the tensor product, the associativity isomorphism and the unit
isomorphisms defined in `Canon.Published3.TensorCat`. It is linear over the ground field.
-/

open CategoryTheory

universe u w

noncomputable section

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- The families of vector spaces over a system of 6j-symbols with their tensor product. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct D.Cat where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft A _ _ f := tensorHom (𝟙 A) f
  whiskerRight f B := tensorHom f (𝟙 B)
  tensorUnit := tensorUnit D
  associator A B C := ⟨associatorHom A B C, associatorInv A B C,
    associatorHom_comp_associatorInv A B C, associatorInv_comp_associatorHom A B C⟩
  leftUnitor A := ⟨leftUnitorHom A, leftUnitorInv A, (leftUnitor_inverse A).1,
    (leftUnitor_inverse A).2⟩
  rightUnitor A := ⟨rightUnitorHom A, rightUnitorInv A, (rightUnitor_inverse A).1,
    (rightUnitor_inverse A).2⟩

/-- The families of vector spaces over a system of 6j-symbols are a monoidal category. -/
instance monoidalCategory : MonoidalCategory D.Cat :=
  .ofTensorHom tensorHom_id (fun _ _ _ _ => rfl) (fun _ _ => rfl) tensorHom_comp
    associatorHom_naturality leftUnitorHom_naturality rightUnitorHom_naturality
    associatorHom_pentagon associatorHom_triangle

/-- Families of linear maps are added label by label. -/
instance preadditive : Preadditive D.Cat where
  homGroup A B := inferInstanceAs (AddCommGroup (∀ a, A.space a →ₗ[k] B.space a))
  add_comp _ _ _ f f' g := funext fun a => LinearMap.comp_add (f a) (f' a) (g a)
  comp_add _ _ _ f g g' := funext fun a => LinearMap.add_comp (f a) (g' a) (g a)

/-- Families of linear maps are multiplied by scalars label by label. -/
instance linear : Linear k D.Cat where
  homModule A B := inferInstanceAs (Module k (∀ a, A.space a →ₗ[k] B.space a))
  smul_comp _ _ _ r f g := funext fun a => LinearMap.comp_smul (g a) r (f a)
  comp_smul _ _ _ f r g := funext fun a => LinearMap.smul_comp r (g a) (f a)

/-- The tensor product is additive. -/
instance monoidalPreadditive : MonoidalPreadditive D.Cat where
  whiskerLeft_zero := funext fun c => split_ext fun _ _ ξ x y => by
    refine (tensorHom_split _ _ ξ x y).trans ?_
    exact (congrArg (split ξ) (TensorProduct.tmul_zero _ _)).trans (map_zero _)
  zero_whiskerRight := funext fun c => split_ext fun _ _ ξ x y => by
    refine (tensorHom_split _ _ ξ x y).trans ?_
    exact (congrArg (split ξ) (TensorProduct.zero_tmul _ _)).trans (map_zero _)
  whiskerLeft_add f g := tensorHom_add_right _ f g
  add_whiskerRight f g := tensorHom_add_left f g _

/-- The tensor product is linear. -/
instance monoidalLinear : MonoidalLinear k D.Cat where
  whiskerLeft_smul A _ _ r f := funext fun c => split_ext fun _ _ ξ x y => by
    refine (tensorHom_split _ _ ξ x y).trans ?_
    refine (congrArg (split ξ) (TensorProduct.tmul_smul r x (f _ y))).trans ?_
    exact (map_smul _ _ _).trans (congrArg (r • ·) (tensorHom_split (𝟙 A) f ξ x y).symm)
  smul_whiskerRight r _ _ f A := funext fun c => split_ext fun _ _ ξ x y => by
    refine (tensorHom_split _ _ ξ x y).trans ?_
    refine (congrArg (split ξ) (TensorProduct.smul_tmul' r (f _ x) y).symm).trans ?_
    exact (map_smul _ _ _).trans (congrArg (r • ·) (tensorHom_split f (𝟙 A) ξ x y).symm)

end Published3.SixjSymbols
