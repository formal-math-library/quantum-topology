import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingCopowers

/-!
# Colimits of values of words under a functor that commutes with words

A functor that commutes with the action of words sends the values of a family of words on an object
to their values on its image, naturally in the words.  So it preserves the colimits of the former
values that are preserved by the latter ones.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.wordValuesIso`: the images of the values of words.
* `SatakeTheory.preservesColimitsOfShape_wordValues_comp`: their colimits are preserved.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category SegalAction Limits

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  {𝒢 : Type*} [Category* 𝒢] (F : LinearHom q r r') (hr : IsTensored q r o T)
  (hr' : IsTensored q r' o T) (w : 𝒢 ⥤ Word q o T) {x : (r ⋙ q).Fiber o} {m : (r' ⋙ q).Fiber o}

/-- The images of the values of words are the values on the image. -/
def wordValuesIso (j : F.fibreFunctor.obj x ≅ m) :
    wordValues hr w x ⋙ F.fibreFunctor ≅ wordValues hr' w m :=
  NatIso.ofComponents (fun G =>
      @asIso _ _ _ _ (F.comp hr hr' (w.obj G) x) (F.isIso_comp hr hr' _ _) ≪≫
        (act hr' (w.obj G)).mapIso j)
    fun t => map_word_comp_actHom F hr hr' (w.map t) j.hom

/-- The values of words on one object of a family. -/
def sectLWordActionIso {𝒦 : Type*} [Category* 𝒦] (J : 𝒦 ⥤ (r ⋙ q).Fiber o) (O : 𝒦) :
    CategoryTheory.Prod.sectL 𝒢 O ⋙ wordAction hr w J ≅ wordValues hr w (J.obj O) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (comp_id _).trans ((congrArg (valueMap hr (w.map f)) (J.map_id O)).trans (id_comp _).symm)

/-- **Colimits of values of words** are preserved if those of the values on the image are. -/
theorem preservesColimitsOfShape_wordValues_comp (j : F.fibreFunctor.obj x ≅ m) {J : Type*}
    [Category* J] [PreservesColimitsOfShape J (wordValues hr' w m)] :
    PreservesColimitsOfShape J (wordValues hr w x ⋙ F.fibreFunctor) :=
  preservesColimitsOfShape_of_natIso (wordValuesIso F hr hr' w j).symm

end SatakeTheory
