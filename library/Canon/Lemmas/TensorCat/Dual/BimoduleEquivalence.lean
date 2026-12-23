/-
A bimodule functor between finite bimodule categories that is an equivalence of categories
has an inverse bimodule functor.
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.Bimodule
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.TC.Bicategory

/-!
# Equivalences of finite bimodule categories

`TensorCat.FinBimodCat.exists_inverse_of_isEquivalence`: a 2-morphism `a : X ⟶ Y` of finite
bimodule categories whose underlying functor is an equivalence of categories is invertible
up to isomorphism of bimodule functors.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k]

/-- A 2-morphism between finite bimodule categories whose underlying functor is an equivalence
of categories has an inverse up to isomorphism of bimodule functors: the inverse equivalence
is its adjoint, hence a bimodule functor, and the unit and the counit are bimodule
transformations. -/
theorem FinBimodCat.exists_inverse_of_isEquivalence {A B : FinTensorCat.{w, v, u} k}
    {X Y : FinBimodCat k A B} (a : X ⟶ Y) (ha : a.toFunctor.IsEquivalence) :
    ∃ a' : Y ⟶ X, Nonempty (a ≫ a' ≅ 𝟙 X) ∧ Nonempty (a' ≫ a ≅ 𝟙 Y) := by
  obtain ⟨rA⟩ := A.rigid
  obtain ⟨rB⟩ := B.rigid
  let e := a.toFunctor.asEquivalence
  have hG : IsRightExactLinear k e.inverse := IsRightExactLinear.inverse e a.isRightExactLinear
  let a' : Y ⟶ X := BimoduleFunctor.rightAdjoint a e.toAdjunction hG
  let u : 𝟙 X ⟶ a ≫ a' :=
    ⟨e.toAdjunction.unit, BimoduleFunctor.isBimoduleTransformation_unit_rightAdjoint a _ hG⟩
  let c : a' ≫ a ⟶ 𝟙 Y :=
    ⟨e.toAdjunction.counit, BimoduleFunctor.isBimoduleTransformation_counit_rightAdjoint a _ hG⟩
  have hu : IsIso u := BimoduleFunctor.isIso_of_isIso_val u
    (by change IsIso e.toAdjunction.unit; infer_instance)
  have hc : IsIso c := BimoduleFunctor.isIso_of_isIso_val c
    (by change IsIso e.toAdjunction.counit; infer_instance)
  exact ⟨a', ⟨(asIso u).symm⟩, ⟨asIso c⟩⟩

end TensorCat
