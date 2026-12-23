import Canon.Lemmas.MainEquivalence.Families.LabelActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.TransferredValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LabelArrows

/-!
# Symmetric colours that act on modules, in other families

Let permutations act on a colour with labels.  A functor that keeps lifts takes the action of this
colour on a module to the action of a Hecke colour with the same permutations.

## Main result

* `SatakeTheory.MainEquivalence.SymmetricAction.exists_image`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.ModuleFibre LanglandsTheory
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (heckeObject heckeMap ofPoints moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem conj_eqToHom_comp {C : Type*} [Category* C] {a b d : C} (e : a = b) {x : b ⟶ b}
    {f : b ⟶ d} {g : d ⟶ d} (h : x ≫ f = f ≫ g) :
    (eqToHom e ≫ x ≫ eqToHom e.symm) ≫ eqToHom e ≫ f = (eqToHom e ≫ f) ≫ g := by
  subst e
  simpa using h

variable {𝒳 𝒳' 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒳'] [Category* 𝒴] [Category* 𝒵]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒳' ⥤ FactorisationOperad.{u + 1}}
  {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {c' : 𝒵 ⥤ 𝒳'}
  {n : ℕ} {V : Deck.ActedOver P fun σ : Equiv.Perm (Fin (n + 1)) => (NewLabels.colour.map
    (permutation (Equiv.ulift.{u}.permCongr.symm σ⁻¹)) : wholeObj.{u} n ⟶ wholeObj n)} {v : 𝒴}

/-- **Images of actions of symmetric colours** are actions of Hecke colours. -/
theorem SymmetricAction.exists_image
    (E : SymmetricAction P₀ c V (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule ⇑σ⁻¹) v)
    {F : 𝒴 ⥤ 𝒵} (hF : KeepsLifts P₀ P₁ PlainOperator.toHecke F) {s : 𝒳 ⥤ 𝒳'} (hs : s ⋙ P' = P)
    (h : F ⋙ c' = c ⋙ s) :
    ∃ (A : Deck.ActedOver P₁ fun σ : Equiv.Perm (Fin (n + 1)) =>
        ofPoints (permuteColour.{u + 1} σ⁻¹) (id : Fin 0 → Fin 0))
      (i : c'.obj A.obj ≅ s.obj V.obj) (_ : P'.IsHomLift (𝟙 (heckeObject.{u + 1} n).points) i.hom)
      (_ : ∀ σ, c'.map (A.move σ).hom ≫ i.hom = i.hom ≫ s.map (V.move σ).hom)
      (t : A.obj ⟶ F.obj v)
      (_ : P₁.IsStronglyCocartesian (forgetColours (heckeObject.{u + 1} n).points 0) t)
      (_ : ∀ σ, (A.move σ).hom ≫ t = t)
      (B : Deck.ActedOver P₁ fun σ : Equiv.Perm (Fin (n + 1)) => permuteModule.{u + 1} σ⁻¹)
      (f : A.obj ⟶ B.obj) (_ : P₁.IsStronglyCocartesian (heckeMap.{u + 1} n) f)
      (_ : ∀ σ, (A.move σ).hom ≫ f = f ≫ (B.move σ).hom) (b : F.obj E.value.obj ≅ B.obj),
      P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (n + 1))) b.hom ∧
        ∀ σ, F.map (E.value.move σ).hom ≫ b.hom = b.hom ≫ (B.move σ).hom := by
  subst hs
  have e := Functor.congr_obj h E.pair.obj
  refine ⟨E.pair.map hF, eqToIso e ≪≫ s.mapIso E.colour, ?_, fun σ => ?_, F.map E.module,
    hF.isStronglyCocartesian E.isStronglyCocartesian_module, fun σ => ?_, E.value.map hF,
    F.map E.act, ?_, fun σ => ?_, Iso.refl _, ?_, fun σ => ?_⟩
  · have := E.isHomLift_colour
    exact (IsHomLift.comp_eqToHom_lift_iff _ _ _ e).2
      (isHomLift_map_of_comp s P' (𝟙 (wholeObj.{u} n)) E.colour.hom)
  · have h' := s.congr_map (E.map_move σ)
    rw [Functor.map_comp, Functor.map_comp] at h'
    exact (congrArg (· ≫ _) (Functor.congr_hom h (E.pair.move σ).hom)).trans
      (conj_eqToHom_comp e h')
  · exact (F.map_comp _ _).symm.trans (congrArg F.map (E.move_module σ))
  · exact relabelModule_comp_colourAction n ▸ hF.isStronglyCocartesian E.isStronglyCocartesian_act
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map (E.move_act σ)).trans (F.map_comp _ _))
  · exact IsHomLift.id (E.value.map hF).obj_eq
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end SatakeTheory.MainEquivalence

end
