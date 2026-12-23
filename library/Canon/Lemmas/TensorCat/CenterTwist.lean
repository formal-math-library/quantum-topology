/-
Monoidal natural endomorphisms of the identity functor of a dual category, at the braiding of
two central objects.
-/
import Canon.Lemmas.TensorCat.CenterAction
import Canon.Lemmas.TensorCat.GradingTwist

/-!
# Twists of the dual category and the braiding of the centre

Let `C` act on `M`. The Drinfeld centre of `C` is braided, and its objects act on `M` by
module endofunctors (`TensorCat.centerObj`). The braiding of two central objects `Z` and `Z'`
gives a morphism of module endofunctors between the two composites of `Z ⊙ₗ -` and `Z' ⊙ₗ -`
(`TensorCat.centerBraid`); its components are the module structure of `Z ⊙ₗ -` at the object
`Z'`. A monoidal natural endomorphism of the identity functor of the dual category is natural
at this morphism, which is the relation `TensorCat.twist_centerBraid` between its values on
`Z ⊙ₗ -` and `Z' ⊙ₗ -`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- The braiding of two central objects `Z` and `Z'`, as a morphism of module endofunctors
from the composite of `Z ⊙ₗ -` and `Z' ⊙ₗ -` to the composite in the other order. -/
noncomputable def centerBraid (Z Z' : Center C) :
    centerObj k M Z ⊗ centerObj k M Z' ⟶ centerObj k M Z' ⊗ centerObj k M Z :=
  (centerTensorIso k M Z Z').hom ≫ centerMap k M (β_ Z Z').hom ≫ (centerTensorIso k M Z' Z).inv

variable {M}

/-- The components of the braiding of two central objects are the inverse isomorphisms of
the half-braiding of the first at the second. -/
theorem natTrans_centerBraid_app (Z Z' : Center C) (m : M) :
    (ModuleEnd.natTrans (centerBraid k M Z Z')).app m = (centerAction Z Z'.1 m).inv := rfl

/-- Naturality of a monoidal natural endomorphism of the identity functor of the dual
category at the braiding of two central objects. -/
theorem twist_centerBraid (θ : 𝟭 (ModuleEnd k C M) ⟶ 𝟭 (ModuleEnd k C M))
    [NatTrans.IsMonoidal θ] (Z Z' : Center C) (m : M) :
    (ModuleEnd.natTrans (θ.app (centerObj k M Z))).app (Z'.1 ⊙ₗ m) ≫
        Z.1 ⊴ₗ (ModuleEnd.natTrans (θ.app (centerObj k M Z'))).app m ≫
        (centerAction Z Z'.1 m).inv =
      (centerAction Z Z'.1 m).inv ≫
        (ModuleEnd.natTrans (θ.app (centerObj k M Z'))).app (Z.1 ⊙ₗ m) ≫
        Z'.1 ⊴ₗ (ModuleEnd.natTrans (θ.app (centerObj k M Z))).app m := by
  have h := twist_comm θ (centerBraid k M Z Z')
  rw [twist_tensor, twist_tensor] at h
  have h' := congrArg (fun f => (ModuleEnd.natTrans f).app m) h
  simp only [ModuleEnd.natTrans_comp, NatTrans.comp_app, ModuleEnd.natTrans_tensorHom,
    natTrans_centerBraid_app, Functor.id_obj] at h'
  exact (Category.assoc _ _ _).symm.trans h'

end TensorCat
