import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.SeparatedValues

/-!
# Units of images of functors of one label

Let a functor keep universal arrows and take the values of a functor of one label to those of a
second one.  Joins of the values of the second are images of joins of those of the first, and units
can be dropped from them as from these.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.nonempty_iso`: joins of the same values are isomorphic.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.exists_map`: joins of images of values.
* `SatakeTheory.OneLabelFunctor.KeepsUnitsFirst.of_map`: dropping units.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒴 : Type u₃} [Category.{v₃} 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {Q : 𝒴 ⥤ FactorisationOperad.{w}} {r : OneLabelFunctor C P} {S : OneLabelFunctor C Q}
  {p : ℕ} {V : Fin p → C} {X : FactorisationOperad.{w}} {f : steps p ⟶ X}

/-- **Joins of the same values are isomorphic.** -/
theorem IsValueJoin.nonempty_iso (hP : HasTuples P) {J J' : 𝒳} (hJ : r.IsValueJoin V f J)
    (hJ' : r.IsValueJoin V f J') : ∃ i : J ≅ J', P.IsHomLift (𝟙 X) i.hom := by
  obtain ⟨T, a, hT, ha⟩ := hJ
  obtain ⟨T', a', hT', ha'⟩ := hJ'
  obtain ⟨t, ht⟩ := hT.exists_hom hP hT'
  have h := isStronglyCocartesian_comp ht ha' (Category.id_comp f).symm
  obtain ⟨i, hi, e⟩ := exists_fac ha h.toIsHomLift (Category.comp_id f).symm
  have hi' := isStronglyCocartesian_of_fac ha hi (e ▸ h) (Category.comp_id f).symm
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 X) i
  exact ⟨asIso i, hi⟩

variable {T : 𝒳 ⥤ 𝒴} (hP : HasTuples P) (hQ : HasTuples Q)
  (hk : ∀ ⦃Y Z : FactorisationOperad.{w}⦄ (f : Y ⟶ Z) x, KeepsAt P Q T f x)
  (h : ∀ V, ∃ i : S.toFunctor.obj V ≅ T.obj (r.toFunctor.obj V), Q.IsHomLift (𝟙 (steps 1)) i.hom)

include hP hQ hk h

/-- **Joins of images of values** are images of joins. -/
theorem IsValueJoin.exists_map {J' : 𝒴} (hJ' : S.IsValueJoin V f J') :
    ∃ J, r.IsValueJoin V f J ∧ ∃ i : T.obj J ≅ J', Q.IsHomLift (𝟙 X) i.hom := by
  obtain ⟨U, hU⟩ := OneLabelFunctor.exists_isValueTuple (F := r) hP V
  obtain ⟨J, a, ha⟩ := hP.hasImages f U hU.1
  have hJ : r.IsValueJoin V f J := ⟨U, a, hU, ha⟩
  exact ⟨J, hJ, (hJ.map hk h).nonempty_iso hQ hJ'⟩

/-- **Units can be dropped** from joins of images of values. -/
theorem KeepsUnitsFirst.of_map (hr : r.KeepsUnitsFirst hP) : S.KeepsUnitsFirst hQ := by
  intro c hc j p V f J' hJ'
  obtain ⟨J, hJ, i, hi⟩ := hJ'.exists_map hP hQ hk h
  obtain ⟨v, hv⟩ := hr hc j hJ
  obtain ⟨e, he⟩ := h (𝟙_ C)
  have hb := hk _ _ _ (r.isStronglyCocartesian_base hP (V := 𝟙_ C) hJ.obj_eq)
  have ha := hk _ _ _ (r.isStronglyCocartesian_added hP (V := 𝟙_ C) hJ.obj_eq)
  have hb' := S.isStronglyCocartesian_base hQ (V := 𝟙_ C) hJ'.obj_eq
  have ha' := S.isStronglyCocartesian_added hQ (V := 𝟙_ C) hJ'.obj_eq
  have hi' : Q.IsStronglyCocartesian (𝟙 (single c)) i.inv := .of_isIso Q _ i.inv
  have he' : Q.IsStronglyCocartesian (𝟙 (steps 1)) e.hom := .of_isIso Q _ e.hom
  have h₁ := isStronglyCocartesian_comp hb' hi'
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₂ := isStronglyCocartesian_comp ha' he'
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨θ, ⟨hθ, e₁, e₂⟩, -⟩ := hQ.existsUnique_added hb ha h₁.toIsHomLift h₂.toIsHomLift
  have hθ' := hQ.isStronglyCocartesian_added hb ha hθ (e₁ ▸ h₁) (e₂ ▸ h₂)
  have hv' := isStronglyCocartesian_comp (hk _ _ _ hv) (.of_isIso Q (𝟙 (single c)) i.hom)
    (Category.comp_id _).symm
  exact ⟨_, isStronglyCocartesian_comp hθ' hv' (Category.id_comp _).symm⟩

end SatakeTheory.OneLabelFunctor
