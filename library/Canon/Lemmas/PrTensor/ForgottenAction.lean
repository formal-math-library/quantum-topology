/-
The vector spaces as a central algebra over the representations of a group.
-/
import Canon.Lemmas.PrTensor.InflatedFunctor
import Canon.Lemmas.PrTensor.RightRestrictedRegular
import Canon.PrTensor.Central

/-!
# The vector spaces over the representations of a group

* `PrTensorLemmas.forgetCentralAlg k G`: the vector spaces, as the representations of the trivial
  group, are a central algebra over the representations of a monoid `G`, which act on both sides
  through their underlying spaces.
* `PrTensorLemmas.forgetCentralAlgRightIso k G`: its right restriction forgets the action of `G`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

universe u

variable (k : Type u) [Field k] (G : Type) [Monoid G]

attribute [local instance] TensorCat.FunctorExamples.resMonoidal
  TensorCat.FunctorExamples.resBraided

/-- The functor that forgets the action of `G`, to the representations of the trivial group. -/
noncomputable abbrev forgetAction : Action (ModuleCat.{u} k) G ⥤ Action (ModuleCat.{u} k) Unit :=
  Action.res (ModuleCat.{u} k) (1 : Unit →* G)

/-- The vector spaces as a central algebra over the representations of `G`, which act on both
sides through their underlying spaces. -/
noncomputable def forgetCentralAlg : CentralAlg (repBrTensCat k G) (repBrTensCat k G) where
  toTensCat := (repBrTensCat k Unit).toTensCat
  functor := (restrictedRegularFunctor (forgetAction k G) :
    Action (ModuleCat.{u} k) G × Action (ModuleCat.{u} k) G ⥤ Center (Action (ModuleCat.{u} k) Unit))
  monoidal := restrictedRegularFunctorMonoidal (forgetAction k G)
  isProdBraided := isProdBraided_restrictedRegularFunctor (forgetAction k G)
  isCocontinuousBilinear :=
    isCocontinuousBilinear_restrictedRegularFunctor (repBrTensCat k G) (repBrTensCat k Unit)
      (forgetAction k G) (isCocontinuousLinear_res k _)

/-- The right restriction of `forgetCentralAlg k G` forgets the action of `G`. -/
noncomputable def forgetCentralAlgRightIso :
    (forgetCentralAlg k G).right ⋙ Center.forget (forgetCentralAlg k G).carrier ≅
      forgetAction k G :=
  sectRForgetIso (forgetAction k G) (forgetAction k G)

end PrTensorLemmas
