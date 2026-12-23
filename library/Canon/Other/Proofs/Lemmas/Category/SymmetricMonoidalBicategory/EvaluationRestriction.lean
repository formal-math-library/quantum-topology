import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition

/-!
# Evaluation at the value of an object of a presentation

Evaluation in a model `I : P.Model M` takes a dual with an adjoint of its evaluation, and a
trivialisation of the Serre automorphism, to such data in `M`. A homomorphism out of `M`
transports the latter as its restriction along evaluation transports the former, so an evaluation
at an object of `P.Free`, after restriction, is an evaluation at its value.

## Main results

* `SymmetricMonoidalPresentation.Free.trivialisationImage_restrict`.
* `SymmetricMonoidalPresentation.Free.isEvaluationAt_restriction`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] (I : P.Model M)

/-- The values of an adjunction of sentences. -/
def evalAdjunction {x y : P.Free} {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g) :
    I.evalHom f ⊣ I.evalHom g where
  unit := evalCell I adj.unit
  counit := evalCell I adj.counit
  left_triangle := by
    obtain ⟨η, ε, hl, hr⟩ := adj
    induction η using Quotient.inductionOn with | _ η => ?_
    induction ε using Quotient.inductionOn with | _ ε => ?_
    exact congrArg (evalCell I) hl
  right_triangle := by
    obtain ⟨η, ε, hl, hr⟩ := adj
    induction η using Quotient.inductionOn with | _ η => ?_
    induction ε using Quotient.inductionOn with | _ ε => ?_
    exact congrArg (evalCell I) hr

/-- The value of an invertible 2-morphism. -/
abbrev evalIso {x y : P.Free} {f g : x ⟶ y} (e : f ≅ g) : I.evalHom f ≅ I.evalHom g :=
  (evalPseudofunctor I).map₂Iso e

/-- The values of a dual, its evaluation and the right adjoint of the evaluation. -/
def evalSerreData {x : P.Free} (d : SerreData x) : SerreData (I.evalObj x.word) where
  dual := I.evalObj d.dual.word
  ev := I.evalHom d.ev
  coev := I.evalHom d.coev
  zigzag := ⟨evalIso I d.zigzag.some⟩
  zigzag' := ⟨evalIso I d.zigzag'.some⟩
  evRight := I.evalHom d.evRight
  adj := evalAdjunction I d.adj

/-- The value of a trivialisation of a Serre automorphism. -/
def evalTrivialisation {x : P.Free} {d : SerreData x} (t : serreAutomorphism d ≅ 𝟙 x) :
    serreAutomorphism (evalSerreData I d) ≅ 𝟙 (I.evalObj x.word) :=
  evalIso I t

variable {C : Type t'} [Bicategory.{w', v'} C] [SymmetricMonoidalBicategory C]

set_option maxHeartbeats 4000000 in
-- The two comparisons agree cell by cell, up to unfolding evaluation.
/-- A homomorphism transports the value of a trivialisation as its restriction transports the
trivialisation. -/
theorem trivialisationImage_restrict (Z : SymmetricMonoidalHomomorphism M C) {x : P.Free}
    {d : SerreData x} (t : serreAutomorphism d ≅ 𝟙 x)
    (h : IsFullyDualizableObject (Z.obj (I.evalObj x.word))) :
    (restrict I Z).trivialisationImage h t =
      Z.trivialisationImage h (evalTrivialisation I t) :=
  rfl

omit [SymmetricMonoidalBicategory C] in
/-- Two 2-cells that are identities up to equality of their ends compose to an identity. -/
theorem comp_heq_id₂ {a b a' b' : C} (ha : a = a') (hb : b = b') {f g h : a ⟶ b} {k : a' ⟶ b'}
    (hf : HEq f k) (hg : HEq g k) (hh : HEq h k) {η : f ⟶ g} {θ : g ⟶ h} (hη : HEq η (𝟙 k))
    (hθ : HEq θ (𝟙 k)) : HEq (η ≫ θ) (𝟙 k) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hη
  obtain rfl := eq_of_heq hθ
  exact heq_of_eq (Category.id_comp _)

set_option maxHeartbeats 2000000 in
-- The conditions are compared through the restriction.
/-- An evaluation at an object of `P.Free`, after restriction along evaluation in a model, is an
evaluation at the value of the object. -/
theorem isEvaluationAt_restriction {x : P.Free} {d : SerreData x}
    {t : serreAutomorphism d ≅ 𝟙 x}
    {F : SymmetricMonoidalHomomorphism P.Free C ⥤ᵖ CalabiYauObject C}
    (hF : IsEvaluationAt t F) :
    IsEvaluationAt (evalTrivialisation I t) ((restrictionPseudofunctor I C).comp F) where
  obj_eq Z := by
    obtain ⟨h, e⟩ := hF.obj_eq (restrict I Z)
    exact ⟨h, e.trans (congrArg (CalabiYauObject.mk _ h) (trivialisationImage_restrict I Z t h))⟩
  map_eq θ := hF.map_eq (restrictTransformation I θ)
  map₂_eq m := hF.map₂_eq (restrictModification I m)
  mapId_eq Z := by
    have e : (F.obj (restrict I Z)).obj = Z.obj (I.evalObj x.word) := by
      obtain ⟨h, e⟩ := hF.obj_eq (restrict I Z)
      rw [e]
    exact comp_heq_id₂ e e (hF.map_eq (restrictTransformation I (𝟙 Z)))
      (hF.map_eq (𝟙 (restrict I Z))) (congr_arg_heq (fun c : C ↦ 𝟙 c) e)
      (hF.map₂_eq ((restrictionPseudofunctor I C).mapId Z).hom) (hF.mapId_eq (restrict I Z))
  mapComp_eq {Z Z' Z''} θ θ' := by
    have e : ∀ W, (F.obj (restrict I W)).obj = W.obj (I.evalObj x.word) := fun W ↦ by
      obtain ⟨h, e⟩ := hF.obj_eq (restrict I W)
      rw [e]
    refine comp_heq_id₂ (e Z) (e Z'') (hF.map_eq (restrictTransformation I (θ ≫ θ')))
      (hF.map_eq (restrictTransformation I θ ≫ restrictTransformation I θ')) ?_
      (hF.map₂_eq ((restrictionPseudofunctor I C).mapComp θ θ').hom)
      (hF.mapComp_eq (restrictTransformation I θ) (restrictTransformation I θ'))
    exact comp_heq (e Z) (e Z') (e Z'') (hF.map_eq (restrictTransformation I θ))
      (hF.map_eq (restrictTransformation I θ'))

end SymmetricMonoidalPresentation.Free

end Canon
