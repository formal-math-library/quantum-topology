import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.MainEquivalence.Hecke.ColourValues

/-!
# Values of one colour as actions

The values of one colour on modules are actions of the colour on each module, natural in the module.

## Main definitions

* `SatakeTheory.ColourValues.action`: the action on a module.
-/

universe u

open CategoryTheory LanglandsStatement SatakeTheory.MainEquivalence

noncomputable section

namespace SatakeTheory.ColourValues

variable {𝒳 𝒴 𝒦 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒦]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r s t : ℕ}
  {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {V : 𝒳} {M N : 𝒦 ⥤ 𝒴}
  (v : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} e l)) ((Functor.const 𝒦).obj V) M N)

/-- The colour acts on each module. -/
@[simps]
def action (a : 𝒦) : ModuleAction P P' c e l V (M.obj a) (N.obj a) where
  pair := v.pair.obj a
  colour := v.colour.app a
  isHomLift_colour := v.isHomLift_colour a
  module := v.toModule.app a
  isStronglyCocartesian_module := v.isStronglyCocartesian_toModule a
  value := v.act.app a
  isStronglyCocartesian_value := v.isStronglyCocartesian_act a

/-- The action is natural in the module. -/
theorem isMap_action {a b : 𝒦} (f : a ⟶ b) :
    (v.action a).IsMap (v.action b) (𝟙 V) (M.map f) (N.map f) :=
  ⟨v.pair.map f, v.isHomLift_pair f, v.colour.hom.naturality f, v.toModule.naturality f,
    (v.act.naturality f).symm⟩

end SatakeTheory.ColourValues
