/-
Sums of copies of an object of a linear category, as values of the left adjoint of its Hom functor.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The functors `Hom(X, -)` to vector spaces have left adjoints

Let `X` be an object of a `k`-linear category with small coproducts. The value at a vector space `V`
of a left adjoint of `Hom(X, -)` is the coproduct of copies of `X` indexed by a basis of `V`.

* `Published3.TensorCat.copowerHomEquiv`: morphisms out of this coproduct are linear maps from `V`.
* `Published3.TensorCat.isRightAdjoint_linearCoyoneda_obj`: the functor `Hom(X, -)` is a right
  adjoint.
-/

universe u v

namespace Published3.TensorCat

open CategoryTheory Limits Opposite

variable (k : Type u) [Field k] {A : Type v} [Category.{u} A] [Preadditive A] [Linear k A]
  [HasCoproducts.{u} A]

/-- Morphisms out of the coproduct of copies of `X` indexed by a basis of `V` are the linear maps
from `V` to the morphisms out of `X`. -/
noncomputable def copowerHomEquiv (X : A) (V : ModuleCat.{u} k) (Y : A) :
    ((∐ fun _ : Module.Free.ChooseBasisIndex k V => X) ⟶ Y) ≃ (V ⟶ ModuleCat.of k (X ⟶ Y)) where
  toFun g := ModuleCat.ofHom
    ((Module.Free.chooseBasis k V).constr k fun i => Sigma.ι (fun _ => X) i ≫ g)
  invFun h := Sigma.desc fun i => h.hom (Module.Free.chooseBasis k V i)
  left_inv g := Sigma.hom_ext _ _ fun i => by simp
  right_inv h := by
    ext : 1
    exact (Module.Free.chooseBasis k V).ext fun i => by simp

/-- The linear map of a morphism sends a basis vector to the restriction of the morphism to the
corresponding summand. -/
theorem copowerHomEquiv_apply (X : A) (V : ModuleCat.{u} k) (Y : A)
    (g : (∐ fun _ : Module.Free.ChooseBasisIndex k V => X) ⟶ Y)
    (i : Module.Free.ChooseBasisIndex k V) :
    (copowerHomEquiv k X V Y g).hom (Module.Free.chooseBasis k V i) =
      Sigma.ι (fun _ => X) i ≫ g :=
  (Module.Free.chooseBasis k V).constr_basis k _ i

/-- The bijection is natural in the target. -/
theorem copowerHomEquiv_comp (X : A) (V : ModuleCat.{u} k) (Y Z : A) (g : Y ⟶ Z)
    (h : (∐ fun _ : Module.Free.ChooseBasisIndex k V => X) ⟶ Y) :
    copowerHomEquiv k X V Z (h ≫ g) =
      copowerHomEquiv k X V Y h ≫ ((linearCoyoneda k A).obj (op X)).map g := by
  ext : 1
  refine (Module.Free.chooseBasis k V).ext fun i => ?_
  refine (copowerHomEquiv_apply k X V Z (h ≫ g) i).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) ?_)
  exact (copowerHomEquiv_apply k X V Y h i).symm

/-- The coproducts of copies of `X` are the values of a left adjoint of `Hom(X, -)`. -/
noncomputable def copowerAdjunction (X : A) :
    Adjunction.leftAdjointOfEquiv (G := (linearCoyoneda k A).obj (op X)) (copowerHomEquiv k X)
      (copowerHomEquiv_comp k X) ⊣ (linearCoyoneda k A).obj (op X) :=
  Adjunction.adjunctionOfEquivLeft (G := (linearCoyoneda k A).obj (op X)) (copowerHomEquiv k X)
    (copowerHomEquiv_comp k X)

/-- In a linear category with small coproducts the functor `Hom(X, -)` to vector spaces has a left
adjoint. -/
instance isRightAdjoint_linearCoyoneda_obj (X : A) :
    ((linearCoyoneda k A).obj (op X)).IsRightAdjoint :=
  ⟨_, ⟨copowerAdjunction k X⟩⟩

/-- A left adjoint of `Hom(X, -)` sends a vector space with a basis to the coproduct of copies of
`X` indexed by the basis. -/
theorem nonempty_leftAdjoint_obj_iso {X : A} {F : ModuleCat.{u} k ⥤ A}
    (adj : F ⊣ (linearCoyoneda k A).obj (op X)) {ι : Type u} {V : ModuleCat.{u} k}
    (b : Module.Basis ι k V) : Nonempty (F.obj V ≅ ∐ fun _ : ι => X) := by
  let e := (Module.Free.chooseBasis k V).indexEquiv b
  let i : F.obj V ≅ ∐ fun _ : Module.Free.ChooseBasisIndex k V => X :=
    (adj.leftAdjointUniq (copowerAdjunction k X)).app V
  exact ⟨i ≪≫ Sigma.whiskerEquiv e fun _ => Iso.refl X⟩

/-- The linear maps from `k` to a vector space are its vectors. -/
noncomputable def homSelfIso : (linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k k)) ≅
    𝟭 (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun V => (ModuleCat.homLinearEquiv (S := k) ≪≫ₗ LinearMap.ringLmapEquivSelf k k V).toModuleIso)
    fun f => by
      ext g
      rfl

/-- On vector spaces a left adjoint of `Hom(k, -)` is isomorphic to the identity. -/
theorem nonempty_iso_id {F : ModuleCat.{u} k ⥤ ModuleCat.{u} k}
    (adj : F ⊣ (linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k k))) :
    Nonempty (F ≅ 𝟭 (ModuleCat.{u} k)) :=
  ⟨adj.leftAdjointUniq (Adjunction.id.ofNatIsoRight (homSelfIso k).symm)⟩

end Published3.TensorCat
