import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.SatakeTheory.DisjointAction.FinerClusters
import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions

/-!
# Operators that keep the colours of some positions

An operator may forget positions and keep the colours of the others.  The maps between its parts
then do the same, so they have the labels, the clusters and the Hecke inputs of the whole.

## Main definitions and results

* `SatakeTheory.KeepsColours f`: the operator forgets positions and keeps the colours of the others.
* `SatakeTheory.keepsColours_positionMap`: the colour at one position alone.
* `SatakeTheory.keepsColours_of_isPartArrow`: the maps between the parts.
* `SatakeTheory.keepsSteps_of_keepsColours`: maps of operations that keep the colours.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad FactorisationOperation
open LanglandsTheory

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- An operator forgets positions, puts no two of the others together and keeps their colours. -/
structure KeepsColours (f : X ⟶ Y) : Prop where
  eq_of_index : ∀ {a a' c}, f.index a = some c → f.index a' = some c → a = a'
  bijective_label : ∀ {a c} (h : f.index a = some c), Function.Bijective (f.label a c h)
  cluster : ∀ {a c} (h : f.index a = some c) {i i'}, (X.colour a).cluster i i' →
    (Y.colour c).cluster (f.label a c h i) (f.label a c h i')

/-- The identity keeps all colours. -/
theorem keepsColours_id (X : FactorisationOperad.{w}) : KeepsColours (𝟙 X) where
  eq_of_index h h' := (Option.some_injective _ h).trans (Option.some_injective _ h').symm
  bijective_label h := by
    obtain rfl := Option.some_injective _ h
    exact Function.bijective_id
  cluster h _ _ hi := by
    obtain rfl := Option.some_injective _ h
    exact hi

/-- **The colour at one position alone** is kept. -/
theorem keepsColours_positionMap (X : FactorisationOperad.{w}) (b : Fin X.index.card) :
    KeepsColours (positionMap X b) where
  eq_of_index h h' := (eq_of_positionIndex h).trans (eq_of_positionIndex h').symm
  bijective_label h := by
    obtain rfl := eq_of_positionIndex h
    exact Function.bijective_id
  cluster h _ _ hi := by
    obtain rfl := eq_of_positionIndex h
    exact hi

/-- The maps between the parts of an operator that keeps colours keep colours. -/
theorem keepsColours_of_isPartArrow {f : X ⟶ Y} (hf : KeepsColours f)
    {a : Arrow FactorisationOperation.{w}} (ha : IsPartArrow (ComposableArrows.mk₁ f) a) :
    KeepsColours a.hom.pre ∧ KeepsColours a.hom.post := by
  have key : ∀ {i j : Fin 2} (h : i ≤ j),
      KeepsColours ((ComposableArrows.mk₁ f).map (homOfLE h)) := fun {i j} h => by
    rcases h.eq_or_lt with rfl | hlt
    · exact (ComposableArrows.mk₁ f).map_id i ▸ keepsColours_id _
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hlt
      exact hf
  obtain ⟨x, y, h, rfl⟩ := ha
  exact ⟨key h.first_le, key h.last_le⟩

/-- **Maps of operations that keep the colours** have the labels and the Hecke inputs of the
whole. -/
theorem keepsSteps_of_keepsColours {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'}
    (h : KeepsColours f.pre) (h' : KeepsColours f.post) : KeepsSteps f where
  bijective := h'.bijective_label f.map_root
  subset_inputsBelow a ha := by
    obtain ⟨hk, ha⟩ := ha
    rw [fac_hom (f := f)] at ha
    obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some ha
    obtain ⟨c, hc, hd⟩ := exists_of_comp_eq_some hc
    exact ⟨hk, b, trivial, hb, h'.eq_of_index hd f.map_root ▸ hc⟩
  eq_of_index _ _ := h.eq_of_index

end SatakeTheory
