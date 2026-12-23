import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Maps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact

/-!
# Sheaves of maps are local

If a map of complexes becomes an isomorphism over a covering of an object `X` of a site, then it
induces a bijection between the sections over `X` of the sheaves of maps to a complex.

## Main results

* `WebsterWilliamson.bijective_sheafify_app`: a map of presheaves that is bijective on a covering.
* `WebsterWilliamson.bijective_sheafMaps_map`: the sheaves of maps.
-/

open CategoryTheory Limits MonoidalCategory Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

theorem map_app_map {P Q : Cᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ Q) {X Y Z : C} {s : Q.obj (op X)}
    {g : Y ⟶ X} {t : P.obj (op Y)} (h : f.app _ t = Q.map g.op s) (k : Z ⟶ Y) :
    f.app _ (P.map k.op t) = Q.map (k ≫ g).op s := by
  have h₁ := ConcreteCategory.congr_hom (f.naturality k.op) t
  have h₂ := ConcreteCategory.congr_hom (Q.map_comp g.op k.op) s
  exact h₁.trans ((congrArg (Q.map k.op) h).trans h₂.symm)

theorem exists_app_eq_of_locally {P Q : Sheaf J (ModuleCat.{0} R)} (f : P ⟶ Q) {X : C}
    (hf : ∀ ⦃Y : C⦄, (Y ⟶ X) → Function.Injective (f.hom.app (op Y)))
    (s : Q.obj.obj (op X)) (hs : Presheaf.imageSieve f.hom s ∈ J X) :
    ∃ t, f.hom.app (op X) t = s := by
  have hP : Presieve.IsSheaf J (P.obj ⋙ CategoryTheory.forget _) :=
    (isSheaf_iff_isSheaf_of_type J _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf (F := CategoryTheory.forget _) P.obj P.property)
  choose t ht using fun (Y : C) (g : Y ⟶ X) (hg : Presheaf.imageSieve f.hom s g) ↦ hg
  have hx : Presieve.FamilyOfElements.Compatible (P := P.obj ⋙ CategoryTheory.forget _)
      (R := (Presheaf.imageSieve f.hom s).arrows) t :=
    fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h ↦ hf (g₁ ≫ f₁) ((map_app_map f.hom (ht _ f₁ h₁) g₁).trans
      ((congrArg (fun k ↦ Q.obj.map k.op s) h).trans (map_app_map f.hom (ht _ f₂ h₂) g₂).symm))
  obtain ⟨u, hu, -⟩ := hP _ hs _ hx
  refine ⟨u, section_ext Q hs fun Y g hg ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (f.hom.naturality g.op) u).symm.trans
    ((congrArg (f.hom.app _) (hu g hg)).trans (ht _ g hg))

variable [EssentiallySmall.{0} C]

theorem sheafify_app_toSheafify {P Q : Cᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ Q) {X : C}
    (p : P.obj (op X)) : ((presheafToSheaf J _).map f).hom.app (op X)
      ((toSheafify J P).app (op X) p) = (toSheafify J Q).app (op X) (f.app (op X) p) :=
  (ConcreteCategory.congr_hom (congr_app (toSheafify_naturality J f) (op X)) p).symm

theorem injective_sheafify_app {P Q : Cᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ Q) {X : C} {S : Sieve X}
    (hS : S ∈ J X) (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → Function.Injective (f.app (op Y))) :
    Function.Injective (((presheafToSheaf J _).map f).hom.app (op X)) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ section_ext _
    (J.intersection_covering (Presheaf.imageSieve_mem J (toSheafify J P) t) hS) fun Y g hg ↦ ?_
  obtain ⟨⟨p, hp⟩, hg⟩ := hg
  rw [map_zero, ← hp]
  have h₁ : (toSheafify J Q).app (op Y) (f.app (op Y) p) = (toSheafify J Q).app (op Y) 0 := by
    rw [← sheafify_app_toSheafify, hp, map_zero]
    exact (ConcreteCategory.congr_hom (((presheafToSheaf J _).map f).hom.naturality g.op) t).trans
      ((congrArg (((presheafToSheaf J _).obj Q).obj.map g.op) ht).trans (map_zero _))
  refine section_ext _ (Presheaf.equalizerSieve_mem J (toSheafify J Q) _ _ h₁) fun Z k hk ↦ ?_
  have h₂ : P.map k.op p = 0 :=
    (injective_iff_map_eq_zero _).1 (h (k ≫ g) (S.downward_closed hg k)) _
      ((ConcreteCategory.congr_hom (f.naturality k.op) p).trans (hk.trans (map_zero _)))
  exact (ConcreteCategory.congr_hom ((toSheafify J P).naturality k.op) p).symm.trans
    ((congrArg ((toSheafify J P).app (op Z)) h₂).trans ((map_zero _).trans (map_zero _).symm))

theorem bijective_sheafify_app {P Q : Cᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ Q) {X : C} {S : Sieve X}
    (hS : S ∈ J X) (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → Function.Bijective (f.app (op Y))) :
    Function.Bijective (((presheafToSheaf J _).map f).hom.app (op X)) := by
  refine ⟨injective_sheafify_app f hS fun Y g hg ↦ (h g hg).1, fun s ↦ exists_app_eq_of_locally _
    (fun Y g ↦ injective_sheafify_app f (J.pullback_stable g hS) fun Z k hk ↦ (h _ hk).1) s
    (J.superset_covering (fun Y g hg ↦ ?_)
      (J.intersection_covering (Presheaf.imageSieve_mem J (toSheafify J Q) s) hS))⟩
  obtain ⟨⟨q, hq⟩, hg⟩ := hg
  obtain ⟨p, rfl⟩ := (h g hg).2 q
  exact ⟨(toSheafify J P).app (op Y) p, (sheafify_app_toSheafify f p).trans hq⟩

theorem sheafify_eq_zero {P : Cᵒᵖ ⥤ ModuleCat.{0} R} {X : C} {S : Sieve X} (hS : S ∈ J X)
    (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → ∀ p : P.obj (op Y), p = 0)
    (s : ((presheafToSheaf J _).obj P).obj.obj (op X)) : s = 0 := by
  refine section_ext _ (J.intersection_covering (Presheaf.imageSieve_mem J (toSheafify J P) s) hS)
    fun Y g hg ↦ ?_
  obtain ⟨⟨p, hp⟩, hg⟩ := hg
  rw [h g hg p, map_zero] at hp
  exact hp.symm.trans (map_zero _).symm

section

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] [LocallySmall.{0} D] (F : C ⥤ D ⥤ D)
  (L : D) {X : C} {S : Sieve X} (hS : S ∈ J X)

include hS

theorem bijective_mapsSheaf_map {K K' : D} {f : K ⟶ K'}
    (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → IsIso ((F.obj Y).map f)) :
    Function.Bijective ((((mapsSheaf J R F).obj L).map f.op).hom.app (op X)) :=
  bijective_sheafify_app (((mapsPresheaf R F).obj L).map f.op) hS fun Y g hg ↦ by
    have := h g hg
    exact ConcreteCategory.bijective_of_isIso (((mapsTo R).obj L).map ((F.obj Y).map f).op)

theorem mapsSheaf_eq_zero {K : D}
    (h : ∀ ⦃Y⦄ (g : Y ⟶ X), S g → ∀ x : (F.obj Y).obj K ⟶ L, x = 0)
    (s : (((mapsSheaf J R F).obj L).obj (op K)).obj.obj (op X)) : s = 0 :=
  sheafify_eq_zero (P := ((mapsPresheaf R F).obj L).obj (op K)) hS (fun _ g hg ↦
    (mapsToEquiv R).surjective.forall.2 fun p ↦
      (congrArg (mapsToEquiv R) (h g hg p)).trans (map_zero _)) s

end

variable (J R) in
theorem isIso_extendedRestriction_map {F G : Sheaf J (ModuleCat.{0} R)} (f : F ⟶ G) {X : C}
    (h : ∀ ⦃Y : C⦄, (Y ⟶ X) → Function.Bijective (f.hom.app (op Y))) :
    IsIso (((extendedRestriction J R).obj X).map f) := by
  have (Y : Cᵒᵖ) : IsIso (((yoneda.obj X ⋙ ModuleCat.free R) ◁ f.hom).app Y) := by
    by_cases hY : Nonempty (Y.unop ⟶ X)
    · have : IsIso (f.hom.app Y) := (ConcreteCategory.isIso_iff_bijective _).2 (h hY.some)
      exact inferInstanceAs (IsIso ((yoneda.obj X ⋙ ModuleCat.free R).obj Y ◁ f.hom.app Y))
    · have : IsEmpty (Y.unop ⟶ X) := not_nonempty_iff.1 hY
      have h (M : ModuleCat.{0} R) : IsZero ((yoneda.obj X ⋙ ModuleCat.free R).obj Y ⊗ M) :=
        have : Subsingleton ((Y.unop ⟶ X) →₀ R) := inferInstance
        have : Subsingleton (((yoneda.obj X ⋙ ModuleCat.free R).obj Y ⊗ M : ModuleCat.{0} R)) :=
          inferInstanceAs (Subsingleton (TensorProduct R ((Y.unop ⟶ X) →₀ R) M))
        ModuleCat.isZero_of_subsingleton _
      exact ⟨0, (h _).eq_of_src _ _, (h _).eq_of_src _ _⟩
  have := (NatTrans.isIso_iff_isIso_app ((yoneda.obj X ⋙ ModuleCat.free R) ◁ f.hom)).2 this
  exact inferInstanceAs
    (IsIso ((presheafToSheaf J _).map ((yoneda.obj X ⋙ ModuleCat.free R) ◁ f.hom)))

theorem isIso_mapDerivedPlus_map_iff {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {K K' : DerivedCategory.Plus A}
    (f : K ⟶ K') :
    IsIso (G.mapDerivedPlus.map f) ↔
      ∀ n, IsIso (G.map ((DerivedCategory.Plus.homologyFunctor A n).map f)) := by
  rw [DerivedCategory.Plus.isIso_iff]
  exact forall_congr' fun n ↦ NatIso.isIso_map_iff (G.mapDerivedPlusHomologyIso n) f

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]

theorem isIso_derivedRestriction_map {K K' : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R))}
    (f : K ⟶ K') {X : C} (h : ∀ n ⦃Y : C⦄, (Y ⟶ X) →
      Function.Bijective (((DerivedCategory.Plus.homologyFunctor _ n).map f).hom.app (op Y))) :
    IsIso (((derivedRestriction J R).obj X).map f) :=
  (isIso_mapDerivedPlus_map_iff _ f).2 fun n ↦ isIso_extendedRestriction_map J R _ (h n)

theorem isZero_derivedRestriction_obj {K : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R))} {X : C}
    (h : ∀ n ⦃Y : C⦄, (Y ⟶ X) →
      Subsingleton (((DerivedCategory.Plus.homologyFunctor _ n).obj K).obj.obj (op Y))) :
    IsZero (((derivedRestriction J R).obj X).obj K) := by
  have := isIso_derivedRestriction_map (0 : K ⟶ K) (X := X) fun n Y f ↦
    have := h n f
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  rw [show ((derivedRestriction J R).obj X).map (0 : K ⟶ K) = 0 from
    ((extendedRestriction J R).obj X).mapDerivedPlus.map_zero K K] at this
  exact ((isIsoZero_iff_source_target_isZero _ _).1 this).1

variable [LocallySmall.{0} (DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)))]
  (L : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)))

theorem bijective_sheafMaps_map {K K' : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R))}
    (f : K ⟶ K') {X : C} {S : Sieve X} (hS : S ∈ J X) (h : ∀ n ⦃Y : C⦄ (g : Y ⟶ X), S g →
      Function.Bijective (((DerivedCategory.Plus.homologyFunctor _ n).map f).hom.app (op Y))) :
    Function.Bijective ((((sheafMaps J R).obj L).map f.op).hom.app (op X)) :=
  bijective_mapsSheaf_map (derivedRestriction J R) L hS fun _ g hg ↦
    isIso_derivedRestriction_map f fun n _ k ↦ h n (k ≫ g) (S.downward_closed hg k)

end WebsterWilliamson
