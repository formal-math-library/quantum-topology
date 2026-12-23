import Canon.Lemmas.SatakeTheory.Existence.Joins.JoinClasses

/-!
# Joins over all tuples

Let a functor be given on the tuples with separate labels, with an exchange of the two orders in
which two steps are joined.  The join over a tuple of colours is the universal image of the value at
as many steps as there are labels of Hecke kind.  Maps from it to another join, or to a quotient of
one, exist over all maps of tuples, with given restrictions to separate labels; they are unique as
soon as such maps from steps are.

## Main definitions and results

* `SatakeTheory.IsJoin`: the universal images of values at steps along the join of all labels.
* `SatakeTheory.IsJoin.existsUnique_isMap`.
-/

universe w v u

open CategoryTheory LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {K : SeparateTuple.{w} ⥤ 𝒳}

/-- The labels of Hecke kind in their order. -/
def heckeLabels (X : FactorisationOperad.{w}) : Fin (labelCount X) ≃ HeckeLabel X :=
  (labelOrder X).toEquiv.trans ofLex

/-- The join of the labels is a word. -/
theorem joinLabels_eq_word (X : FactorisationOperad.{w}) :
    joinLabels X = word (heckeLabels X) (heckeLabels X).surjective 1 :=
  hom_ext_of_before rfl (fun _ _ _ _ _ => rfl) fun _ _ _ _ h => h

open StratifiedObject

/-- A stratified object is the join over a tuple if it is the universal image of the value at steps,
one for each label of Hecke kind. -/
def IsJoin (hK : IsExteriorFunctor P K) {X : FactorisationOperad.{w}} (J : StratifiedObject P K X) :
    Prop :=
  ∃ p, IsMap (stratifiedSteps hK _) J (joinLabels X) p ∧ P.IsStronglyCocartesian (joinLabels X) p

/-- Joins exist over all tuples. -/
theorem exists_isJoin (himg : HasImages P) (hK : IsExteriorFunctor P K)
    (X : FactorisationOperad.{w}) : ∃ J : StratifiedObject P K X, IsJoin hK J := by
  obtain ⟨F, p, hp⟩ := himg (joinLabels X) (stratifiedSteps hK _).obj (hK.obj_eq _)
  exact ⟨(stratifiedSteps hK _).push hK.isHomLift_map hp, p, isMap_push _ hK.isHomLift_map hp, hp⟩

variable {X Y : FactorisationOperad.{w}}

/-- **Maps from joins** to a quotient of a join exist and are unique over each map of tuples if maps
from steps to this quotient are known from their restrictions to separate labels. -/
theorem IsJoin.existsUnique_isMap (E : PairExchange P K) (hP : HasMembers P) (himg : HasImages P)
    {hK : IsExteriorFunctor P K} {J : StratifiedObject P K X} (hJ : IsJoin hK J)
    {J' B : StratifiedObject P K Y} (hJ' : IsJoin hK J') {q : J'.obj ⟶ B.obj}
    (hq : IsMap J' B (𝟙 Y) q)
    (hB : ∀ {m : ℕ} (g : steps m ⟶ Y) (χ χ' : (stratifiedSteps hK m).obj ⟶ B.obj),
      IsMap (stratifiedSteps hK m) B g χ → IsMap (stratifiedSteps hK m) B g χ' → χ = χ')
    (f : X ⟶ Y) : ∃! φ, IsMap J B f φ := by
  obtain ⟨p, hp, hp'⟩ := hJ
  obtain ⟨p', hp₁, -⟩ := hJ'
  rw [joinLabels_eq_word] at hp₁
  obtain ⟨χ, hχ⟩ := exists_isMap_of_enumeration E hP himg hK (heckeLabels Y) ⟨p', hp₁⟩
    (joinLabels X ≫ f)
  have hχ' := hχ.comp hq
  rw [Category.comp_id] at hχ'
  obtain ⟨φ, hφ, -⟩ := hp.exists_lift hp' hχ'
  exact ⟨φ, hφ, fun φ' hφ' => eq_of_factor hp' hφ'.isHomLift hφ.isHomLift
    (hB (joinLabels X ≫ f) _ _ (hp.comp hφ') (hp.comp hφ))⟩

end SatakeTheory
