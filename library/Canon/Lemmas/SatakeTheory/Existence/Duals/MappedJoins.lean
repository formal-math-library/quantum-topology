import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalAction
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullFunctor
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidStrata
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap

/-!
# Images and lifts of joins of values

A functor that keeps universal arrows takes joins of values to joins of values.  Let the values of a
functor of one label belong to a class of objects that contains the universal images and the tuples
of its objects.  Then it lifts along every fully faithful functor onto this class, with the same
joins of values.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.map`: joins of values go to joins of values.
* `SatakeTheory.isStronglyCocartesian_of_map`: fully faithful functors reflect universal arrows.
* `SatakeTheory.OneLabelFunctor.exists_lift`: lifts of functors of one label.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴]

/-- **Fully faithful functors reflect universal arrows.** -/
theorem isStronglyCocartesian_of_map {𝒮 : Type*} [Category* 𝒮] {I : 𝒴 ⥤ 𝒳} [I.Full] [I.Faithful]
    {P : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x y : 𝒴} {φ : x ⟶ y}
    (h : P.IsStronglyCocartesian f (I.map φ)) : (I ⋙ P).IsStronglyCocartesian f φ where
  toIsHomLift := SegalAction.isHomLift_of_map f φ
  universal_property' {z} g ψ hψ := by
    have := isHomLift_map_of_comp I P (f ≫ g) ψ
    obtain ⟨χ, ⟨hχ, e⟩, hu⟩ := h.universal_property' g (I.map ψ)
    obtain ⟨χ, rfl⟩ := I.map_surjective χ
    refine ⟨χ, ⟨SegalAction.isHomLift_of_map g χ, I.map_injective ((I.map_comp _ _).trans e)⟩,
      fun χ' ⟨h', e'⟩ => I.map_injective (hu _ ⟨isHomLift_map_of_comp I P g χ', ?_⟩)⟩
    rw [← I.map_comp, e']

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒬 : ObjectProperty 𝒳}

/-- **Joins of values** go to joins of values. -/
theorem OneLabelFunctor.IsValueJoin.map {Q : 𝒴 ⥤ FactorisationOperad.{w}}
    {r : OneLabelFunctor C P} {S : OneLabelFunctor C Q} {F : 𝒳 ⥤ 𝒴}
    (hF : ∀ ⦃Y Z : FactorisationOperad.{w}⦄ (f : Y ⟶ Z) x, KeepsAt P Q F f x)
    (h : ∀ V, ∃ i : S.toFunctor.obj V ≅ F.obj (r.toFunctor.obj V), Q.IsHomLift (𝟙 (steps 1)) i.hom)
    {p : ℕ} {V : Fin p → C} {Y : FactorisationOperad.{w}} {f : steps p ⟶ Y} {J : 𝒳}
    (hJ : r.IsValueJoin V f J) : S.IsValueJoin V f (F.obj J) := by
  obtain ⟨T, a, hT, ha⟩ := hJ
  have ha' := hF f T a ha
  refine ⟨F.obj T, F.map a, ⟨IsHomLift.domain_eq Q f (F.map a), fun b => ?_⟩, ha'⟩
  obtain ⟨i, hi⟩ := h (V b)
  obtain ⟨π, hπ⟩ := hT.2 b
  exact ⟨F.map π ≫ i.inv, isStronglyCocartesian_comp (hF _ _ _ hπ)
    (Functor.IsStronglyCocartesian.of_isIso _ (𝟙 (steps 1)) i.inv) (Category.comp_id _).symm⟩

/-- **A functor of one label with values in a class** lifts along a fully faithful functor
onto the class. -/
theorem OneLabelFunctor.exists_lift (F : OneLabelFunctor C P) (h𝒬 : IsTupleClass P 𝒬)
    (hP : HasTuples P) (hF : ∀ V, 𝒬 (F.toFunctor.obj V)) {I : 𝒴 ⥤ 𝒳} [I.Full] [I.Faithful]
    (hI : ∀ y, 𝒬 (I.obj y)) (hI' : ∀ x, 𝒬 x → ∃ y, I.obj y = x) (hQ : HasTuples (I ⋙ P)) :
    ∃ F' : OneLabelFunctor C (I ⋙ P), ∀ {p : ℕ} {V : Fin p → C} {Z : FactorisationOperad.{w}}
      {f : steps p ⟶ Z} {J : 𝒴}, F.IsValueJoin V f (I.obj J) → F'.IsValueJoin V f J := by
  choose s hs using hI'
  let T : 𝒬.FullSubcategory ⥤ 𝒴 :=
    { obj x := s x.obj x.property
      map f := I.preimage (eqToHom (hs _ _) ≫ f.hom ≫ eqToHom (hs _ _).symm)
      map_id x := I.map_injective (by simp)
      map_comp f g := I.map_injective (by simp) }
  have hT : T ⋙ I = 𝒬.ι := CategoryTheory.Functor.ext (fun x => hs x.obj x.property)
    fun x y f => I.map_preimage _
  have hTP : T ⋙ I ⋙ P = 𝒬.ι ⋙ P := congrArg (· ⋙ P) hT
  have hk ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒬.FullSubcategory) :
      KeepsAt (𝒬.ι ⋙ P) (I ⋙ P) T f x := fun y φ hφ => by
    refine isStronglyCocartesian_of_map ?_
    have := (h𝒬.isStronglyCocartesian_iff hP.hasImages).1 hφ
    exact (hT ▸ this : P.IsStronglyCocartesian f ((T ⋙ I).map φ))
  refine ⟨(F.full h𝒬 hF).map hTP hk (h𝒬.hasTuples hP) hQ, fun {p V Z f J} hJ => ?_⟩
  have h := ((isValueJoin_full_iff (F := F) (h𝒬 := h𝒬) (hF := hF) hP.hasImages
    (J := ⟨I.obj J, hI J⟩)).2 hJ).map (S := (F.full h𝒬 hF).map hTP hk (h𝒬.hasTuples hP) hQ) hk
      fun V => ⟨Iso.refl _, IsHomLift.id (OneLabelFunctor.obj_toFunctor _ V)⟩
  let i : T.obj ⟨I.obj J, hI J⟩ ≅ J := I.preimageIso (eqToIso (hs _ _))
  have : P.IsHomLift (𝟙 Z) (I.map i.hom) := by
    rw [show I.map i.hom = eqToHom (hs _ _) from I.map_preimage _]
    exact IsHomLift.eqToHom_codomain_lift_id (hs _ _) hJ.obj_eq
  exact h.of_iso (i := i) (SegalAction.isHomLift_of_map _ _)

end SatakeTheory
