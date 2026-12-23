import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.SmoothExternal
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor

/-!
# Products of sheaves with D-modules on the base

A sheaf on a prestack over the de Rham prestack of a smooth scheme has tensor products with the
crystals of the D-modules on the scheme.  At a window in a product of schemes these are the crystals
of external products, when the sheaf is the crystal of a D-module on the second factor.

## Main definitions and results

* `SatakeTheory.TakesExternalFunctors`: crystals of external products.
* `SatakeTheory.moduleTwists`: the products with D-modules on the base.
* `SatakeTheory.nonempty_moduleTwists_window_iso`: at windows.
-/

universe w u

open CategoryTheory Limits Opposite SSet AlgebraicGeometry DerivedGeometry
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (QCoh SheafClasses pullbackClass pullbackClass_sheafClass qcohHo
  schemeDeRham sheafClass sheafClass_eq_iff sheafPullback sheafPullback_comp)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory

/-- Functors `A ⋙ G ⋙ T` after which `T` can be changed. -/
theorem nonempty_comp_twist_iso {C D₁ D₂ D₃ : Type*} [Category* C] [Category* D₁] [Category* D₂]
    [Category* D₃] (A : C ⥤ D₁) {G : D₁ ⥤ D₂} {T : D₂ ⥤ D₂} {q : D₂ ⥤ D₃} {T' : D₃ ⥤ D₃}
    {G' : D₁ ⥤ D₃} (h : Nonempty (T ⋙ q ≅ q ⋙ T')) (e : G' = G ⋙ q) :
    Nonempty ((A ⋙ G ⋙ T) ⋙ q ≅ A ⋙ G' ⋙ T') := by
  subst e
  exact h.map fun i => Functor.associator A (G ⋙ T) q ≪≫ Functor.isoWhiskerLeft A
    (Functor.associator G T q ≪≫ Functor.isoWhiskerLeft G i ≪≫ (Functor.associator G q T').symm)

/-- Isomorphic composites, with the last functors in another form. -/
theorem nonempty_comp_iso_of_eq {C D₁ D₂ D₃ D₄ D₅ : Type*} [Category* C] [Category* D₁]
    [Category* D₂] [Category* D₃] [Category* D₄] [Category* D₅] {F : C ⥤ D₁} {q q' : D₁ ⥤ D₅}
    {A : C ⥤ D₂} {S : D₂ ⥤ D₃} {E : D₃ ⥤ D₄} {p p' : D₄ ⥤ D₅}
    (h : Nonempty (F ⋙ q ≅ (A ⋙ S ⋙ E) ⋙ p)) (hq : q = q') (hp : p = p') :
    Nonempty (F ⋙ q' ≅ A ⋙ S ⋙ E ⋙ p') := by
  subst hq hp
  exact h.map fun i => i ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (Functor.associator _ _ _)

variable {k : Type u} [Field k] [CharZero k]

section Classes

variable {P Q : Prestack k}

/-- The class of the pullback of an object of the homotopy category. -/
theorem pullbackClass_as (f : Q ⟶ P) (J : qcohHo.obj (op P)) :
    pullbackClass f (sheafClass J.as.as) = sheafClass ((sheafPullback f).obj J).as.as :=
  pullbackClass_sheafClass f J.as.as

/-- Objects of the homotopy category have one class exactly when they are isomorphic. -/
theorem sheafClass_as_eq_iff {J K : qcohHo.obj (op P)} :
    sheafClass J.as.as = sheafClass K.as.as ↔ Nonempty (J ≅ K) :=
  sheafClass_eq_iff

variable {A B : ClassicalPrestack k} (q : A.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- The two forms of pullback of crystals. -/
theorem sheafPullback_deRhamMap : sheafPullback (deRhamMap q) = hoPullback q :=
  rfl

/-- The class of the pullback of a crystal. -/
theorem pullbackClass_deRhamMap (J : HoCrystals B) :
    pullbackClass (deRhamMap q) (sheafClass J.as.as) = sheafClass ((hoPullback q).obj J).as.as :=
  pullbackClass_as (deRhamMap q) J

end Classes

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {X Y : (smoothSeparatedFiniteType k).FullSubcategory}

/-- External products with a D-module. -/
def externalRight (N : DModule Y.obj) : DModule X.obj ⥤ DModule (smoothProd X Y).obj :=
  (smoothExternalDModule X Y).flip.obj N

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}))

/-- The crystals of external products with a D-module are the tensor products with its crystals,
naturally in the other factor. -/
structure TakesExternalFunctors : Prop where
  /-- The crystals of the external products with one D-module. -/
  nonempty_iso {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (N : DModule Y.obj) (m n : ℤ) :
    Nonempty (externalRight (X := X) N ⋙ singleFunctor _ (m + n) ⋙ E (smoothProd X Y) ≅
      (singleFunctor _ m ⋙ E X) ⋙ sheafPullback ((schemeDeRham k).map prod.fst) ⋙
        Tori.tensorClass (pullCrystalClass prod.snd (dModuleClass E N n)))

variable {P Q : Prestack k} (g : P ⟶ (schemePrestack X.obj).deRham) (c : SheafClasses P) (m : ℤ)

/-- **The products of a class of sheaves with D-modules on the base**, placed in one degree. -/
def moduleTwists : DModule X.obj ⥤ qcohHo.obj (op P) :=
  (singleFunctor _ m ⋙ E X) ⋙ sheafPullback g ⋙ Tori.tensorClass c

variable {E g c m}

/-- The class of the crystals of a D-module. -/
theorem sheafClass_obj_eq_dModuleClass (M : DModule X.obj) :
    sheafClass ((E X).obj ((singleFunctor _ m).obj M)).as.as = dModuleClass E M m := by
  obtain ⟨F, hF⟩ := exists_isCrystalOfModule E M m
  rw [← sheafClass_eq_dModuleClass_iff.2 hF.nonempty_iso]
  exact (sheafClass_as_eq_iff (P := (schemePrestack X.obj).deRham) (J := hoObj F)
    (K := (E X).obj ((singleFunctor _ m).obj M)).2 hF.nonempty_iso).symm

/-- Pullback of products with D-modules on the base. -/
theorem nonempty_moduleTwists_comp_sheafPullback_iso (q : Q ⟶ P) :
    Nonempty (moduleTwists E g c m ⋙ sheafPullback q ≅
      moduleTwists E (q ≫ g) (pullbackClass q c) m) :=
  nonempty_comp_twist_iso (singleFunctor _ m ⋙ E X)
    (Tori.nonempty_tensorClass_comp_sheafPullback_iso q c) (sheafPullback_comp q g)

/-- **Products with D-modules on the base at a window** in a product of schemes. -/
theorem nonempty_moduleTwists_window_iso (hE : TakesExternalFunctors E) {q : Q ⟶ P}
    {p : Q ⟶ (schemePrestack (smoothProd X Y).obj).deRham}
    (hg : q ≫ g = p ≫ (schemeDeRham k).map prod.fst) {N : DModule Y.obj} {n : ℤ}
    (hc : pullbackClass q c = pullbackClass p (pullCrystalClass prod.snd (dModuleClass E N n))) :
    Nonempty (moduleTwists E g c m ⋙ sheafPullback q ≅
      (externalRight N ⋙ singleFunctor _ (m + n) ⋙ E (smoothProd X Y)) ⋙ sheafPullback p) := by
  obtain ⟨i⟩ := nonempty_moduleTwists_comp_sheafPullback_iso (E := E) (g := g) (c := c) (m := m) q
  obtain ⟨j⟩ := hE.nonempty_iso (X := X) N m n
  obtain ⟨l⟩ := nonempty_moduleTwists_comp_sheafPullback_iso (E := E)
    (g := (schemeDeRham k).map (prod.fst : X.obj ⨯ Y.obj ⟶ _))
    (c := pullCrystalClass prod.snd (dModuleClass E N n)) (m := m) p
  rw [hg, hc] at i
  exact ⟨i ≪≫ l.symm ≪≫ Functor.isoWhiskerRight j.symm (sheafPullback p)⟩

/-- **Products of a crystal with D-modules on the base at a window**: if the crystal is at the window
that of a D-module on the second factor, its products are those of external products. -/
theorem nonempty_moduleTwists_hoPullback_iso (hE : TakesExternalFunctors E)
    {A B : ClassicalPrestack k} {q : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {p : A.toBasedCategory ⥤ᵇ (schemePrestack (smoothProd X Y).obj).toBasedCategory}
    {f : B.toBasedCategory ⥤ᵇ (schemePrestack X.obj).toBasedCategory}
    (hf : q.comp f = p.comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map
      (prod.fst : X.obj ⨯ Y.obj ⟶ _)))) {J : HoCrystals B} {N : DModule Y.obj} {n : ℤ}
    (h : Nonempty ((hoPullback q).obj J ≅ (hoPullback p).obj
      ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
        (prod.snd : X.obj ⨯ Y.obj ⟶ _)))).obj ((E Y).obj ((singleFunctor _ n).obj N))))) :
    Nonempty (moduleTwists E (deRhamMap f) (sheafClass J.as.as) m ⋙ hoPullback q ≅
      externalRight N ⋙ singleFunctor _ (m + n) ⋙ E (smoothProd X Y) ⋙ hoPullback p) := by
  let K := (E Y).obj ((singleFunctor _ n).obj N)
  have h₁ : dModuleClass E N n = sheafClass K.as.as := (sheafClass_obj_eq_dModuleClass N).symm
  have h₂ := pullbackClass_deRhamMap (ofFunctorMap ((Scheme.schemePoints (.of k)).map
    (prod.snd : X.obj ⨯ Y.obj ⟶ _))) K
  have h₃ : pullbackClass (deRhamMap q) (sheafClass J.as.as) =
      pullbackClass (deRhamMap p) (pullCrystalClass prod.snd (dModuleClass E N n)) := by
    rw [h₁]
    exact (pullbackClass_deRhamMap q J).trans ((sheafClass_as_eq_iff.2 h).trans
      ((pullbackClass_deRhamMap p _).symm.trans (congrArg _ h₂.symm)))
  have e₁ : deRhamMap (q.comp f) = deRhamMap q ≫ deRhamMap f := rfl
  have e₂ : deRhamMap (p.comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map
    (prod.fst : X.obj ⨯ Y.obj ⟶ _)))) = deRhamMap p ≫ (schemeDeRham k).map prod.fst := rfl
  exact nonempty_comp_iso_of_eq (nonempty_moduleTwists_window_iso (m := m) hE
    (e₁.symm.trans ((congrArg deRhamMap hf).trans e₂)) h₃) (sheafPullback_deRhamMap q)
      (sheafPullback_deRhamMap p)

end SatakeTheory

end
