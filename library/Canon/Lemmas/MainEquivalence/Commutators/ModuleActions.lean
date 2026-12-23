import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.MainEquivalence.Commutators.PairsInTurn
import Canon.Lemmas.SatakeTheory.Tori.Orbit.NewLabels

/-!
# Colours acting on modules

Let the objects of a category over the operators without scalars be pairs of colours and a module.
Then one colour acts on a module, at given labels, and maps of the colour and of the module give a
map of the values.  Two colours that act in turn act as their join.

## Main definitions

* `SatakeTheory.MainEquivalence.actAt`: one colour acts at given labels.
* `SatakeTheory.MainEquivalence.ModuleAction`: the values, with their maps
  `SatakeTheory.MainEquivalence.ModuleAction.IsMap`.
* `SatakeTheory.MainEquivalence.ActInTurn`: two colours act in turn as their join.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.ModuleFibre LanglandsTheory
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (pairObject actFirstMap moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- One colour acts on a module at the labels `e`, where the labels of the module go to `l`. -/
def actAt {r s t : ℕ} (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t) :
    (⟨wholeObj r, s⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject t :=
  (relabelModule _ l ≫ colourAction r e : ModuleFibre.withModule (wholeObj r) s ⟶ moduleObject t)

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] (P : 𝒳 ⥤ FactorisationOperad.{u + 1})
  (P' : 𝒴 ⥤ PlainOperator.{u + 1}) (c : 𝒴 ⥤ 𝒳) {r s t : ℕ}

/-- The module `M` is the value of the colour `V` on the module `N`: the colour acts at the labels
`e`, and the labels of `N` go to `l`. -/
structure ModuleAction (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t) (V : 𝒳) (N M : 𝒴) where
  /-- The colour beside the module. -/
  pair : 𝒴
  /-- Its colour. -/
  colour : c.obj pair ≅ V
  isHomLift_colour : P.IsHomLift (𝟙 (wholeObj.{u} r)) colour.hom
  /-- Its module. -/
  module : pair ⟶ N
  isStronglyCocartesian_module : P'.IsStronglyCocartesian
    (PlainOperator.toModule ⟨wholeObj.{u} r, s⟩) module
  /-- The action. -/
  value : pair ⟶ M
  isStronglyCocartesian_value : P'.IsStronglyCocartesian (actAt e l) value

variable {P P' c} {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {V V' : 𝒳} {N N' M M' : 𝒴}

/-- The map `f` of values is that of the map `v` of colours and the map `n` of modules. -/
def ModuleAction.IsMap (E : ModuleAction P P' c e l V N M) (E' : ModuleAction P P' c e l V' N' M')
    (v : V ⟶ V') (n : N ⟶ N') (f : M ⟶ M') : Prop :=
  ∃ u : E.pair ⟶ E'.pair, P'.IsHomLift (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)) u ∧
    c.map u ≫ E'.colour.hom = E.colour.hom ≫ v ∧ u ≫ E'.module = E.module ≫ n ∧
      E.value ≫ f = u ≫ E'.value

variable {q n : ℕ} {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (q + 1) → Fin (n + 1)}
  {A O T : 𝒳} {F : 𝒴}

/-- The colour `A` acts on the module `F` without labels, and then the colour `V` acts on the value
`M`: this is the action of their join `O`, given by the arrow `o` from the tuple `T` of both. -/
def ActInTurn (x : T ⟶ A) (y : T ⟶ V) (o : T ⟶ O)
    (E₁ : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A F M)
    (E₂ : ModuleAction P P' c ψ φ V M N)
    (E : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F N) : Prop :=
  ∃ (W : 𝒴) (a : W ⟶ E₁.pair) (b : W ⟶ E₂.pair) (d : W ⟶ E.pair) (t : c.obj W ⟶ T),
    P'.IsStronglyCocartesian (PlainOperator.besideModule.map (keepFirst r q)) a ∧
    P'.IsStronglyCocartesian (show PlainOperator.besideModule.obj (pairObject r q).points ⟶
      ⟨wholeObj q, r + 1⟩ from actFirstMap r q) b ∧
    P.IsHomLift (actingPair r q) t ∧ c.map a ≫ E₁.colour.hom = t ≫ x ∧
    c.map b ≫ E₂.colour.hom = t ≫ y ∧ c.map d ≫ E.colour.hom = t ≫ o ∧
    a ≫ E₁.value = b ≫ E₂.module ∧ a ≫ E₁.module = d ≫ E.module ∧ b ≫ E₂.value = d ≫ E.value

end SatakeTheory.MainEquivalence
