/-
The zero transformation between two bimodule functors of finite bimodule categories, and the
scalar transformations of a bimodule functor.
-/
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The zero 3-morphism and the scalar 3-morphisms

The zero natural transformation between two right exact bimodule functors of finite
bimodule categories is a bimodule transformation, because the two actions on the target are
additive in the module variable. It is the zero 3-morphism between two 2-morphisms of the
3-category of finite tensor categories. The multiples of the identity transformation of a
bimodule functor by scalars are bimodule transformations as well, because the two actions
are linear in the module variable.

* `TensorCat.FinBimodCat.zeroHom F G`: the zero 3-morphism from `F` to `G`.
* `TensorCat.FinBimodCat.smulHom a F`: the 3-morphism of `F` with components `a • 𝟙`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k A B}

/-- The zero 3-morphism between two 2-morphisms `F` and `G` of the 3-category of finite
tensor categories: the zero natural transformation between the underlying functors. -/
def zeroHom (F G : M ⟶ N) : F ⟶ G :=
  ⟨0, fun a m => by
      have := (N.leftAction_bilinear.1 a).1
      have h : a ⊴ₗ (0 : F.toFunctor.obj m ⟶ G.toFunctor.obj m) = 0 :=
        ((MonoidalLeftAction.curriedAction A.carrier N.carrier).obj a).map_zero _ _
      simp [h],
    fun m b => by
      have := (N.rightAction_bilinear.1 b).1
      have h : (0 : F.toFunctor.obj m ⟶ G.toFunctor.obj m) ⊵ᵣ b = 0 :=
        ((MonoidalRightAction.curriedAction B.carrier N.carrier).obj b).map_zero _ _
      simp [h]⟩

@[simp]
theorem zeroHom_val_app (F G : M ⟶ N) (m : M.carrier) : (zeroHom F G).1.app m = 0 :=
  rfl

/-- The scalar 3-morphism of a 2-morphism `F` of the 3-category of finite tensor categories:
the natural transformation of the underlying functor whose components are the multiples
`a • 𝟙` of the identity. -/
def smulHom (a : k) (F : M ⟶ N) : F ⟶ F :=
  ⟨a • 𝟙 F.toFunctor, fun c m => by
      have hl := (N.leftAction_bilinear.1 c).2.1
      have h : c ⊴ₗ (a • 𝟙 (F.toFunctor.obj m)) = a • 𝟙 (c ⊙ₗ F.toFunctor.obj m) := by
        have h1 := hl.map_smul (𝟙 (F.toFunctor.obj m)) a
        rw [CategoryTheory.Functor.map_id] at h1
        exact h1
      simp [h],
    fun m b => by
      have hr := (N.rightAction_bilinear.1 b).2.1
      have h : (a • 𝟙 (F.toFunctor.obj m)) ⊵ᵣ b = a • 𝟙 (F.toFunctor.obj m ⊙ᵣ b) := by
        have h1 := hr.map_smul (𝟙 (F.toFunctor.obj m)) a
        rw [CategoryTheory.Functor.map_id] at h1
        exact h1
      simp [h]⟩

@[simp]
theorem smulHom_val_app (a : k) (F : M ⟶ N) (m : M.carrier) :
    (smulHom a F).1.app m = a • 𝟙 (F.toFunctor.obj m) :=
  rfl

end FinBimodCat

end TensorCat
