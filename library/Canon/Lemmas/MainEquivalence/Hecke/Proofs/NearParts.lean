import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels

/-!
# Parts that contain all that is near them

The steps of an operation without order near a label are those of every part that contains all
labels in the clusters of its own and all steps at them.  Examples are the operation that identifies
labels and makes those that are left disjoint, as a part at its input and at its output, and a step
at a label disjoint from the others.

## Main definitions

* `SatakeTheory.MainEquivalence.IsNearPart`: the parts that contain all that is near them.
* `SatakeTheory.MainEquivalence.identifyApart`: labels are identified, the others are disjoint.

## Main results

* `SatakeTheory.MainEquivalence.isNearPart_toStep`: a step at a label disjoint from the others.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement LanglandsTheory
open LanglandsStatement.FactorisationOperation (heckeInputs identity inputsBelow labelMap Near
  Reaches)
open SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

section Parts

variable {ρ σ : FactorisationOperation.{u + 1}}

/-- No step of an operation precedes another, and a part contains all labels in the clusters of its
labels and all steps at its labels. -/
structure IsNearPart (o : ρ ⟶ σ) : Prop where
  /-- The whole has no order. -/
  isParallel : IsParallel ρ
  /-- The clusters of the labels lie in the part. -/
  mem_range (j) : Near ρ (Set.range (labelMap o)) j → j ∈ Set.range (labelMap o)
  /-- The steps at the labels lie in the part. -/
  mem_inputsBelow (a) : a ∈ heckeInputs ρ → ∀ i, Reaches ρ a (labelMap o i) → a ∈ inputsBelow o

/-- The map between operations with other names. -/
theorem IsNearPart.of_eq {o : ρ ⟶ σ} (h : IsNearPart o) {ρ' σ' : FactorisationOperation.{u + 1}}
    (e : ρ' = ρ) (e' : σ = σ') : IsNearPart (eqToHom e ≫ o ≫ eqToHom e') := by
  subst e e'
  rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Parts that reach all labels and steps. -/
theorem IsNearPart.of_reachesSteps {o : ρ ⟶ σ} (hρ : IsParallel ρ) (h : ReachesSteps o) :
    IsNearPart o :=
  ⟨hρ, fun j _ => h.surjective j, fun _ ha _ _ => h.subset_inputsBelow ha⟩

/-- The output contains all that is near it. -/
theorem isNearPart_toOutputIdentity {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    {s : Fin Z.index.card} (h : IsParallel ⟨Y, Z, f, s⟩) : IsNearPart (toOutputIdentity s f) :=
  ⟨h, fun j _ => ⟨j, rfl⟩, fun _ ha _ _ => ⟨ha.1, s, trivial, ha.2, rfl⟩⟩

/-- A step at a label disjoint from the others contains all that is near it. -/
theorem isNearPart_toStep (r : ℕ) (j : Fin (r + 1)) : IsNearPart (toStep.{u} r j) where
  isParallel := isParallel_apartSteps r
  mem_range i := fun ⟨_, ⟨l, hl⟩, h⟩ => ⟨l, hl.trans (h : i = _).symm⟩
  mem_inputsBelow a ha i := fun ⟨_, l, h⟩ => by
    have e : a = j := (label_separateSteps r a l).symm.trans (h.trans (labelMap_toStep r j i))
    rw [(isInputPart_toStep r j).inputsBelow_eq]
    exact e

end Parts

variable {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q)

/-- The operation that identifies labels along a map and makes the labels that are left disjoint. -/
@[reducible] def identifyApart : FactorisationOperation.{u + 1} :=
  ⟨_, _, identifyLabels q hq ≫ separateLabels r, (0 : Fin 1)⟩

theorem isUnaryMap_identifyApart : IsUnaryMap (identifyLabels.{u + 1} q hq ≫ separateLabels r) :=
  (isUnaryMap_identifyLabels q hq).comp (isUnaryMap_separateLabels r)

theorem isParallel_identifyApart : IsParallel (identifyApart.{u} hq) :=
  isParallel_of_isUnaryMap (isUnaryMap_identifyApart hq) (0 : Fin 1) rfl

/-- The labels before they are identified. -/
@[reducible] def identifyStep : identifyApart.{u} hq ⟶ identity (heckeColour.{u} n) :=
  toInputIdentity (f := identifyLabels.{u + 1} q hq ≫ separateLabels r) (r := (0 : Fin 1)) rfl

theorem labelMap_identifyStep (i : Fin (n + 1)) : labelMap (identifyStep.{u} hq) i = q i :=
  FactorisationOperad.compLabel_eq (identifyLabels.{u + 1} q hq) (separateLabels r)
    (a := (0 : Fin 1)) (b := (0 : Fin 1)) (c := (0 : Fin 1)) rfl rfl i

end SatakeTheory.MainEquivalence

end
