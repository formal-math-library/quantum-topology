/-
The action of the generator of the group of order two, as a natural transformation of the
identity functor of its category of finite-dimensional representations.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep

/-!
# The generator of the group of order two acts naturally

The group of order two is commutative, so the action of its generator on a representation
commutes with the action of the group: it is an endomorphism of the representation, and
these endomorphisms form a natural transformation of the identity functor of
`FDRep k (Multiplicative (ZMod 2))`.

* `TensorCat.generatorAction k`: this natural transformation.
* `TensorCat.generatorAction_app_unit`: its component at the unit object, the trivial
  representation, is the identity.
* `TensorCat.generatorAction_app_swapPlane_ne`: its component at the regular representation
  is not the identity.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

variable (k : Type u) [Field k]

/-- The action of the generator of the group of order two on every finite-dimensional
representation: a natural transformation of the identity functor. -/
noncomputable def generatorAction :
    𝟭 (FDRep k (Multiplicative (ZMod 2))) ⟶ 𝟭 (FDRep k (Multiplicative (ZMod 2))) where
  app X :=
    { hom := Action.ρ X (Multiplicative.ofAdd 1)
      comm := fun g =>
        ((Action.ρ X).map_mul (Multiplicative.ofAdd 1) g).symm.trans
          ((congrArg (Action.ρ X) (mul_comm (Multiplicative.ofAdd (1 : ZMod 2)) g)).trans
            ((Action.ρ X).map_mul g (Multiplicative.ofAdd 1))) }
  naturality X Y f := by
    apply Action.Hom.ext
    exact (f.comm (Multiplicative.ofAdd 1)).symm

/-- The component of `generatorAction` at a representation is the action of the
generator. -/
theorem generatorAction_app_hom (X : FDRep k (Multiplicative (ZMod 2))) :
    ((generatorAction k).app X).hom = Action.ρ X (Multiplicative.ofAdd 1) :=
  rfl

/-- On the unit object, the trivial representation, the generator acts by the identity. -/
theorem generatorAction_app_unit :
    (generatorAction k).app (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) = 𝟙 _ := by
  apply Action.Hom.ext
  rfl

/-- On the regular representation the generator does not act by the identity. -/
theorem generatorAction_app_swapPlane_ne :
    (generatorAction k).app (swapPlane k) ≠ 𝟙 (swapPlane k) :=
  fun h => swapPlane_ρ_generator_ne_id k (congrArg Action.Hom.hom h)

end TensorCat
