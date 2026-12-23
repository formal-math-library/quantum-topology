import Canon.Lemmas.MainEquivalence.Hecke.ColourValues

/-!
# Values of colours at other objects

Values of colours on modules stay such at the objects of another category, and when the colours and
the values are replaced by isomorphic ones.

## Main definitions

* `SatakeTheory.ColourValues.restrict`: the values at the objects of another category.
* `SatakeTheory.ColourValues.ofIso`: isomorphic colours and values.
-/

universe w

open CategoryTheory LanglandsStatement

noncomputable section

namespace SatakeTheory.ColourValues

variable {𝒳 𝒴 𝒜 ℬ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒜] [Category* ℬ]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}
  {X Y : 𝒜 ⥤ PlainOperator.{w}} {α : X ⟶ Y} {F F' : 𝒜 ⥤ 𝒳} {M N N' : 𝒜 ⥤ 𝒴}
  (v : ColourValues P P' c α F M N)

/-- The values at the objects of another category. -/
@[simps]
def restrict (G : ℬ ⥤ 𝒜) :
    ColourValues P P' c (Functor.whiskerLeft G α) (G ⋙ F) (G ⋙ M) (G ⋙ N) where
  pair := G ⋙ v.pair
  toModule := Functor.whiskerLeft G v.toModule
  colour := Functor.isoWhiskerLeft G v.colour
  act := Functor.whiskerLeft G v.act
  isHomLift_pair _ := v.isHomLift_pair _
  isHomLift_value _ := v.isHomLift_value _
  isStronglyCocartesian_toModule _ := v.isStronglyCocartesian_toModule _
  isHomLift_colour _ := v.isHomLift_colour _
  isStronglyCocartesian_act _ := v.isStronglyCocartesian_act _

/-- Isomorphic colours have the same values, up to isomorphism. -/
@[simps]
def ofIso (e : F ≅ F') (he : ∀ a, P.IsHomLift (𝟙 (X.obj a).points) (e.hom.app a)) (i : N ≅ N')
    (hi : ∀ a, P'.IsHomLift (𝟙 (Y.obj a)) (i.hom.app a)) : ColourValues P P' c α F' M N' where
  pair := v.pair
  toModule := v.toModule
  colour := v.colour ≪≫ e
  act := v.act ≫ i.hom
  isHomLift_pair := v.isHomLift_pair
  isHomLift_value {a b} f := by
    have := hi b
    have := v.isHomLift_value f
    have : P'.IsHomLift (𝟙 (Y.obj a)) (i.app a).symm.hom :=
      @IsHomLift.lift_id_inv _ _ _ _ P' _ _ _ (i.app a) (hi a)
    have h : P'.IsHomLift (𝟙 (Y.obj a) ≫ Y.map f ≫ 𝟙 (Y.obj b))
      ((i.app a).symm.hom ≫ N.map f ≫ i.hom.app b) := inferInstance
    rw [Category.id_comp, Category.comp_id] at h
    exact (congrArg (P'.IsHomLift _) ((congrArg (_ ≫ ·) (i.hom.naturality f)).trans
      (Iso.inv_hom_id_assoc (i.app a) _))).mp h
  isStronglyCocartesian_toModule := v.isStronglyCocartesian_toModule
  isHomLift_colour a := by
    have := he a
    have := v.isHomLift_colour a
    exact inferInstanceAs (P.IsHomLift _ (v.colour.hom.app a ≫ e.hom.app a))
  isStronglyCocartesian_act a := by
    have := v.isStronglyCocartesian_act a
    have : P'.IsHomLift (𝟙 (Y.obj a)) (i.app a).hom := hi a
    have := Functor.IsStronglyCocartesian.of_iso P' (𝟙 (Y.obj a)) (i.app a)
    have h : P'.IsStronglyCocartesian (α.app a ≫ 𝟙 (Y.obj a)) (v.act.app a ≫ (i.app a).hom) :=
      inferInstance
    rwa [Category.comp_id] at h

end SatakeTheory.ColourValues

end
