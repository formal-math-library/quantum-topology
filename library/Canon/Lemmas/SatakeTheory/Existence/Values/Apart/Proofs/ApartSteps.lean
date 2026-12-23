import Canon.Lemmas.SatakeTheory.Existence.Disjoint.SeparateSteps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstFrames
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# Steps at disjoint labels

Steps with one label each join to one step with disjoint labels.  No two of them lie in one cluster,
so they have no order, and each is a part of the operation.

## Main definitions and results

* `SatakeTheory.LocalHecke.isParallel_of_isUnaryMap`: restrictions have no order.
* `SatakeTheory.LocalHecke.apartSteps`: the operation that joins steps at disjoint labels.
* `SatakeTheory.LocalHecke.isParallel_apartSteps`, `SatakeTheory.LocalHecke.isInputPart_toStep`: it has
  no order, and its steps are parts.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour heckeInputs labelMap Precedes Label)

namespace SatakeTheory.LocalHecke

open Factorisation (IsInputPart)

section Unary

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} (hf : IsUnaryMap f)
  (c : Fin Z.index.card)

include hf in
/-- A restriction has no order. -/
theorem isParallel_of_isUnaryMap (hc : (Z.colour c).isHecke = true) :
    IsParallel (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1}) where
  isHecke := hc
  not_precedes _ _ h := hf.not_before c _ _ _ h.choose_spec

end Unary

/-- Restriction to one position. -/
theorem isUnaryMap_positionMap (S : FactorisationOperad.{u + 1}) (r : Fin S.index.card) :
    IsUnaryMap (SatakeTheory.positionMap S r) where
  existsUnique c := ⟨r, positionIndex_self r c, fun _ => eq_of_positionIndex⟩
  surjective a c h i := by
    obtain rfl := eq_of_positionIndex h
    exact ⟨i, rfl⟩
  isHecke_eq a c h := by
    obtain rfl := eq_of_positionIndex h
    rfl

variable (n : ℕ)

/-- Steps at disjoint labels, one for each. -/
@[reducible] def separateSteps :
    steps.{u + 1} (n + 1) ⟶ FactorisationOperad.single (⟨n, ⊥, true⟩ : FactorisationColour) :=
  joinSteps n (Equiv.refl _) ≫ separateLabels n

/-- The label of a step. -/
theorem label_separateSteps (a : Fin (n + 1)) (i : Fin 1) :
    (separateSteps.{u} n).label a (0 : Fin 1) rfl i = a :=
  FactorisationOperad.compLabel_eq (joinSteps.{u + 1} n (Equiv.refl _)) (separateLabels n)
    (a := a) (b := (0 : Fin 1)) (c := (0 : Fin 1)) rfl rfl i

/-- The operation of steps at disjoint labels. -/
@[reducible] def apartSteps : FactorisationOperation.{u + 1} :=
  ⟨steps (n + 1), FactorisationOperad.single ⟨n, ⊥, true⟩, separateSteps n, (0 : Fin 1)⟩

/-- No two steps are in one cluster. -/
theorem eq_of_meets_apartSteps {i a b}
    (ha : FactorisationOperad.Meets (apartSteps.{u} n).hom.index (apartSteps.{u} n).hom.label
      (apartSteps.{u} n).root i a)
    (hb : FactorisationOperad.Meets (apartSteps.{u} n).hom.index (apartSteps.{u} n).hom.label
      (apartSteps.{u} n).root i b) : a = b := by
  obtain ⟨-, ha, i₁, h₁⟩ := ha
  obtain ⟨-, hb, i₂, h₂⟩ := hb
  exact (label_separateSteps n a i₁).symm.trans ((h₁ : _ = _).trans ((h₂ : _ = _).symm.trans
    (label_separateSteps n b i₂)))

theorem isParallel_apartSteps : IsParallel (apartSteps.{u} n) where
  isHecke := rfl
  not_precedes a b h := by
    obtain ⟨j, hj⟩ := h
    obtain ⟨ha, hb⟩ := (apartSteps.{u} n).hom.meets_of_before _ j a b hj
    obtain rfl := eq_of_meets_apartSteps n ha hb
    exact (apartSteps.{u} n).hom.before_irrefl _ _ _ hj

/-- Every step goes to the output. -/
theorem positionMap_separateSteps (a : Fin (n + 1)) :
    InfinityCat.positionMap FactorisationOperad.toFinPtd (separateSteps.{u} n) a =
      some (0 : Fin 1) :=
  rfl

/-- A step as a part. -/
@[reducible] def toStep (a : Fin (n + 1)) : apartSteps.{u} n ⟶ colourIdentity (steps (n + 1)) a :=
  toInputIdentity (f := separateSteps.{u} n) (r := a) (positionMap_separateSteps n a)

theorem labelMap_toStep (a : Fin (n + 1)) (i) : labelMap (toStep.{u} n a) i = a :=
  label_separateSteps n a i

theorem isInputPart_toStep (a : Fin (n + 1)) : IsInputPart (toStep.{u} n a) a where
  inputsBelow_eq := Set.Subset.antisymm
    (fun _ ⟨_, _, _, h, h'⟩ => Option.some_injective _ (h.trans h'))
    (Set.singleton_subset_iff.2 ⟨rfl, a, trivial, rfl, rfl⟩)
  injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  cluster_map {i i'} _ := (congrArg (fun i => (colour (apartSteps.{u} n)).cluster _ (labelMap _ i))
    (Subsingleton.elim (α := Fin 1) i i')).mp ((colour (apartSteps.{u} n)).cluster.refl _)

end SatakeTheory.LocalHecke

end
