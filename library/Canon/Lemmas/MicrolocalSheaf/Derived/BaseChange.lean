import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus
import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Canon.Lemmas.MicrolocalSheaf.Derived.Model
import Canon.Lemmas.MicrolocalSheaf.Derived.SquareGerms
import Canon.Lemmas.MicrolocalSheaf.SupportBridge

/-!
# Squares of maps and the base change morphism

The derived direct images along the two sides of a commutative square of spaces agree, computed on
complexes of injectives. The base change morphism `g^* Rq_* ⟶ Rq'_* g'^*` is the adjunct along `g`
of the unit of `g'`. It is invertible at an object supported on a closed set on which `q` is closed,
when `g'` maps the compact traces of the fibres of `q'` bijectively onto those of the fibres of `q`.

## Main definitions

* `TopCat.Sheaf.Microlocal.directImageSquareIso`, `TopCat.Sheaf.Microlocal.baseChange`.

## Main results

* `TopCat.Sheaf.Microlocal.isIso_baseChange_app`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y Z Z' Y' : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- A bounded below complex has zero terms in low degrees. -/
theorem exists_forall_lt_isZero {A : Type*} [Category* A] [Preadditive A]
    (K : HomotopyCategory.Plus A) : ∃ n₀ : ℤ, ∀ i < n₀, IsZero (K.obj.as.X i) := by
  obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff _).1 K.property
  exact ⟨n, fun i hi ↦ CochainComplex.isZero_of_isStrictlyGE K.obj.as n i hi⟩

/-- Every object of the bounded below derived category is a bounded below complex of injectives. -/
theorem exists_injective_model (G : DPlus R X) :
    ∃ K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X),
      (∀ n, Injective (K.obj.as.X n)) ∧ Nonempty (DerivedCategory.Plus.Qh.obj K ≅ G) :=
  let L := (DerivedCategory.Plus.modelFunctor _).objPreimage G
  ⟨(InjectiveObject.ι _).mapHomotopyCategoryPlus.obj L, fun n ↦ (L.obj.as.X n).property,
    ⟨(DerivedCategory.Plus.modelFunctor _).objObjPreimageIso G⟩⟩

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] in
/-- The direct image of an injective sheaf is injective. -/
theorem injective_pushforward (f : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{u} R) X) (hF : Injective F) :
    Injective ((pushforward (ModuleCat.{u} R) f).obj F) :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) f).map_injective F hF

/-- A chain map is invertible in the bounded below derived category exactly when it is a
quasi-isomorphism. -/
theorem isIso_Qh_map_iff {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K L : HomotopyCategory.Plus A} (f : K ⟶ L) (φ : K.obj.as ⟶ L.obj.as)
    (hf : f.hom = (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ) :
    IsIso (DerivedCategory.Plus.Qh.map f) ↔ QuasiIso φ := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
    ← NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) φ,
    ← isIso_iff_of_reflects_iso _ DerivedCategory.Plus.ι]
  change IsIso (DerivedCategory.Qh.map f.hom) ↔ _
  rw [hf]
  rfl

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] in
/-- The adjunct up to homotopy of a chain map is the class of its adjunct. -/
theorem adjunct_hom (f : X ⟶ Y) {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y)}
    {L : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (a : K ⟶ (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.obj L)
    (v : K.obj.as ⟶ ((pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj L.obj.as)
    (hv : a.hom = (HomotopyCategory.quotient _ _).map v) :
    (((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).mapHomotopyPlus.homEquiv K L).symm a).hom =
      (HomotopyCategory.quotient _ _).map
        (((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).mapComplexes.homEquiv _ _).symm v) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp]
  change ((pullback (ModuleCat.{u} R) f).mapHomotopyCategory _).map a.hom ≫ _ = _
  rw [hv]
  rfl

/-- The adjunct up to homotopy of a chain map is invertible in the derived category exactly when the
adjunct of the chain map is a quasi-isomorphism. -/
theorem isIso_Qh_map_adjunct_iff (f : X ⟶ Y)
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y)}
    {L : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (a : K ⟶ (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.obj L)
    (v : K.obj.as ⟶ ((pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj L.obj.as)
    (hv : a.hom = (HomotopyCategory.quotient _ _).map v) :
    IsIso (DerivedCategory.Plus.Qh.map
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).mapHomotopyPlus.homEquiv K L).symm a)) ↔
      QuasiIso
        (((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).mapComplexes.homEquiv _ _).symm v) :=
  isIso_Qh_map_iff _ _ (adjunct_hom f a v hv)

/-- A complex whose cohomology sheaf has zero stalk has exact stalk complex. -/
theorem exactAt_stalk_of_isZero {x : X} {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    {k : ℤ} (h : IsZero ((moduleStalk R x).obj
      ((DerivedCategory.Plus.homologyFunctor _ k).obj (DerivedCategory.Plus.Qh.obj K)))) :
    (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as).ExactAt k := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (h.of_iso ((moduleStalk R x).mapIso ?_)).of_iso
    ((K.obj.as.sc k).mapHomologyIso (moduleStalk R x))
  exact ((HomotopyCategory.homologyFunctorFactors _ _ k).app K.obj.as).symm ≪≫
    ((DerivedCategory.homologyFunctorFactorsh _ k).app K.obj).symm

section Square

variable (R)

/-- The units of two derived direct images in succession. -/
def directImageCompUnit (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus ⋙
        (pushforward (ModuleCat.{u} R) g).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ directImagePlus R f ⋙ directImagePlus R g where
  app K := (pushforward (ModuleCat.{u} R) g).rightDerivedFunctorPlusUnit.app _ ≫
    (directImagePlus R g).map ((pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlusUnit.app K)
  naturality K L φ := by
    have h₁ := (pushforward (ModuleCat.{u} R) g).rightDerivedFunctorPlusUnit.naturality
      ((pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.map φ)
    have h₂ := congrArg (directImagePlus R g).map
      ((pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlusUnit.naturality φ)
    dsimp at h₁ h₂ ⊢
    simp only [Functor.map_comp] at h₂
    rw [reassoc_of% h₁, h₂, Category.assoc]

/-- The units of two derived direct images in succession are invertible on complexes of
injectives. -/
theorem isIso_directImageCompUnit (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (h : ∀ n, Injective (K.obj.as.X n)) : IsIso ((directImageCompUnit R f g).app K) := by
  have := (pushforward (ModuleCat.{u} R) g).isIso_rightDerivedUnit_of_injective
    (K := (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.obj K)
    fun n ↦ injective_pushforward f _ (h n)
  have := (pushforward (ModuleCat.{u} R) f).isIso_rightDerivedUnit_of_injective h
  exact IsIso.comp_isIso' ‹_› ((directImagePlus R g).map_isIso _)

/-- Two derived direct images in succession, on complexes of injectives. -/
def directImageModelIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (InjectiveObject.ι _).mapHomotopyCategoryPlus ⋙
        (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus ⋙
          (pushforward (ModuleCat.{u} R) g).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.modelFunctor _ ⋙ directImagePlus R f ⋙ directImagePlus R g :=
  NatIso.ofComponents
    (fun L ↦ @asIso _ _ _ _ _ (isIso_directImageCompUnit R f g
      (K := (InjectiveObject.ι _).mapHomotopyCategoryPlus.obj L) fun n ↦ (L.obj.as.X n).property))
    fun φ ↦ (directImageCompUnit R f g).naturality ((InjectiveObject.ι _).mapHomotopyCategoryPlus.map φ)

variable {q : Z ⟶ Y} {g : Y' ⟶ Y} {q' : Z' ⟶ Y'} {g' : Z' ⟶ Z} (w : q' ≫ g = g' ≫ q)

/-- The direct images of complexes along the two sides of a square. -/
def pushforwardSquarePlusIso :
    (pushforward (ModuleCat.{u} R) g').mapHomotopyCategoryPlus ⋙
        (pushforward (ModuleCat.{u} R) q).mapHomotopyCategoryPlus ≅
      (pushforward (ModuleCat.{u} R) q').mapHomotopyCategoryPlus ⋙
        (pushforward (ModuleCat.{u} R) g).mapHomotopyCategoryPlus :=
  Functor.mapHomotopyCategoryPlusCompIso (pushforwardSquareIso R w) ≪≫
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).symm

/-- The derived direct images along the two sides of a square. -/
def directImageSquareIso :
    directImagePlus R g' ⋙ directImagePlus R q ≅ directImagePlus R q' ⋙ directImagePlus R g :=
  DerivedCategory.Plus.natIsoOfModel
    ((directImageModelIso R g' q).symm ≪≫
      Functor.isoWhiskerLeft (InjectiveObject.ι _).mapHomotopyCategoryPlus
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (pushforwardSquarePlusIso R w) DerivedCategory.Plus.Qh ≪≫
          Functor.associator _ _ _) ≪≫
      directImageModelIso R q' g)

/-- The square isomorphism on a complex of injectives. -/
theorem directImageCompUnit_app_directImageSquareIso
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z')}
    (h : ∀ n, Injective (K.obj.as.X n)) :
    (directImageCompUnit R g' q).app K ≫
        (directImageSquareIso R w).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((pushforwardSquarePlusIso R w).hom.app K) ≫
        (directImageCompUnit R q' g).app K := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.exists_injectiveObject_model h
  have := isIso_directImageCompUnit R g' q h
  have e : (directImageSquareIso R w).hom.app ((DerivedCategory.Plus.modelFunctor _).obj L) = _ :=
    DerivedCategory.Plus.natIsoOfModel_hom_app _ L
  refine (congrArg ((directImageCompUnit R g' q).app _ ≫ ·) e).trans ?_
  refine ((directImageModelIso R g' q).app L).hom_inv_id_assoc _ |>.trans ?_
  simp
  rfl

/-- The unit of `g'` moved to the other side of the square. -/
def baseChangeUnit :
    directImagePlus R q ⟶ inverseImagePlus R g' ⋙ directImagePlus R q' ⋙ directImagePlus R g :=
  Functor.whiskerRight (directImageAdjunction R g').unit (directImagePlus R q) ≫
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (inverseImagePlus R g') (directImageSquareIso R w).hom

/-- The base change morphism `g^* Rq_* ⟶ Rq'_* g'^*` of a commutative square. -/
def baseChange :
    directImagePlus R q ⋙ inverseImagePlus R g ⟶ inverseImagePlus R g' ⋙ directImagePlus R q' where
  app G := ((directImageAdjunction R g).homEquiv _ _).symm ((baseChangeUnit R w).app G)
  naturality _ _ φ :=
    ((directImageAdjunction R g).homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg ((directImageAdjunction R g).homEquiv _ _).symm
        ((baseChangeUnit R w).naturality φ)).trans
          ((directImageAdjunction R g).homEquiv_naturality_right_symm _ _))

end Square

section Transpose

variable {C : Type*} [Category* C]

/-- Four commutations give the transposed square of base change. -/
theorem comp_eq_of_four_squares {A B B' D M N P Q C₀ : C} {a : Q ⟶ A} {U : A ⟶ B} {s : B ⟶ C₀}
    {t : C₀ ⟶ D} {r' : B ⟶ B'} {s' : B' ⟶ D} (h₁ : r' ≫ s' = s ≫ t) {m : A ⟶ M} {η' : M ⟶ B'}
    (h₂ : U ≫ r' = m ≫ η') {qu : Q ⟶ N} {η : N ⟶ M} (h₃ : qu ≫ η = a ≫ m) {σ : N ⟶ P}
    {r : P ⟶ D} (h₄ : (η ≫ η') ≫ s' = σ ≫ r) : a ≫ (U ≫ s) ≫ t = (qu ≫ σ) ≫ r := by
  rw [Category.assoc, ← h₁, reassoc_of% h₂, ← reassoc_of% h₃, ← Category.assoc η, h₄,
    Category.assoc]

/-- If a morphism and one with invertible adjunct agree up to isomorphisms, the first has
invertible adjunct. -/
theorem isIso_homEquiv_symm {D : Type*} [Category* D] {L : C ⥤ D} {F : D ⥤ C} (adj : L ⊣ F)
    {X X' : C} {Y Y' Y'' : D} {η : X' ⟶ X} {a : X ⟶ F.obj Y} {b : Y ⟶ Y'} {c : X' ⟶ F.obj Y''}
    {d : Y'' ⟶ Y'} [IsIso η] [IsIso b] [IsIso d] (h : η ≫ a ≫ F.map b = c ≫ F.map d)
    (hc : IsIso ((adj.homEquiv X' Y'').symm c)) : IsIso ((adj.homEquiv X Y).symm a) := by
  have e := congrArg (adj.homEquiv X' Y').symm h
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
    adj.homEquiv_naturality_right_symm] at e
  have : IsIso (L.map η ≫ (adj.homEquiv X Y).symm a ≫ b) := e ▸ inferInstance
  have := IsIso.of_isIso_comp_left (L.map η) ((adj.homEquiv X Y).symm a ≫ b)
  exact IsIso.of_isIso_comp_right _ b

end Transpose

section Iso

variable {q : Z ⟶ Y} {g : Y' ⟶ Y} {q' : Z' ⟶ Y'} {g' : Z' ⟶ Z} (w : q' ≫ g = g' ≫ q)

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] in
/-- The chain map of the square is the direct image of the map followed by the square isomorphism. -/
theorem hom_map_comp_pushforwardSquarePlusIso
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z)}
    {K' : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z')}
    (u : K ⟶ (pushforward (ModuleCat.{u} R) g').mapHomotopyCategoryPlus.obj K')
    (v : K.obj.as ⟶ ((pushforward (ModuleCat.{u} R) g').mapHomologicalComplex _).obj K'.obj.as)
    (hv : u.hom = (HomotopyCategory.quotient _ _).map v) :
    ((pushforward (ModuleCat.{u} R) q).mapHomotopyCategoryPlus.map u ≫
      (pushforwardSquarePlusIso R w).hom.app K').hom =
        (HomotopyCategory.quotient _ _).map (squareMap w v) := by
  have e : ((pushforwardSquarePlusIso R w).hom.app K').hom =
      (HomotopyCategory.quotient _ _).map
        ((NatTrans.mapHomologicalComplex (pushforwardSquareIso R w).hom _).app K'.obj.as) := by
    simp [pushforwardSquarePlusIso, Functor.mapHomotopyCategoryPlusCompIso]
    rfl
  change ((pushforward (ModuleCat.{u} R) q).mapHomotopyCategory _).map u.hom ≫
    ((pushforwardSquarePlusIso R w).hom.app K').hom = _
  rw [hv, e]
  exact ((HomotopyCategory.quotient _ _).map_comp _ _).symm

/-- The derived adjunct of a chain map into a complex of injectives is invertible when its adjunct
is. -/
theorem isIso_adjunct_unit {f : X ⟶ Y} {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y)}
    {L : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (a : K ⟶ (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.obj L)
    (hL : ∀ n, Injective (L.obj.as.X n))
    (h : IsIso (DerivedCategory.Plus.Qh.map
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).mapHomotopyPlus.homEquiv K L).symm a))) :
    IsIso (((directImageAdjunction R f).homEquiv _ _).symm (DerivedCategory.Plus.Qh.map a ≫
      (pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlusUnit.app L)) := by
  rw [directImageAdjunction, (pullbackPushforwardAdjunction _ f).derivedPlus_homEquiv_symm hL]
  exact IsIso.comp_isIso' inferInstance h

/-- If the adjuncts of a map into `g'_*` and of the map it gives into `g_*` are invertible, so is
base change. -/
theorem isIso_baseChange_app_of_isIso
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z)}
    {K' : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z')}
    (hK : ∀ n, Injective (K.obj.as.X n)) (hK' : ∀ n, Injective (K'.obj.as.X n))
    (u : K ⟶ (pushforward (ModuleCat.{u} R) g').mapHomotopyCategoryPlus.obj K')
    (hu : IsIso (DerivedCategory.Plus.Qh.map
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').mapHomotopyPlus.homEquiv K K').symm u)))
    (hw : IsIso (DerivedCategory.Plus.Qh.map
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapHomotopyPlus.homEquiv _ _).symm
        ((pushforward (ModuleCat.{u} R) q).mapHomotopyCategoryPlus.map u ≫
          (pushforwardSquarePlusIso R w).hom.app K')))) :
    IsIso ((baseChange R w).app (DerivedCategory.Plus.Qh.obj K)) := by
  let ηq := (pushforward (ModuleCat.{u} R) q).rightDerivedFunctorPlusUnit.app K
  let ηq' := (pushforward (ModuleCat.{u} R) q').rightDerivedFunctorPlusUnit.app K'
  let ηg := (pushforward (ModuleCat.{u} R) g).rightDerivedFunctorPlusUnit.app
    ((pushforward (ModuleCat.{u} R) q').mapHomotopyCategoryPlus.obj K')
  have iq : IsIso ηq := (pushforward _ q).isIso_rightDerivedUnit_of_injective hK
  have iq' : IsIso ηq' := (pushforward _ q').isIso_rightDerivedUnit_of_injective hK'
  let e := (pullback (ModuleCat.{u} R) g').mapDerivedPlusFactors.hom.app K ≫
    DerivedCategory.Plus.Qh.map
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').mapHomotopyPlus.homEquiv K K').symm u)
  have ie : IsIso e := IsIso.comp_isIso' inferInstance hu
  have he : (directImageAdjunction R g').unit.app (DerivedCategory.Plus.Qh.obj K) ≫
      (directImagePlus R g').map e = DerivedCategory.Plus.Qh.map u ≫
        (pushforward (ModuleCat.{u} R) g').rightDerivedFunctorPlusUnit.app K' :=
    ((directImageAdjunction R g').homEquiv_unit _ _ _).symm.trans
      (((Equiv.eq_symm_apply _).1
        ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').derivedPlus_homEquiv_symm hK' u).symm))
  have h₁ : ηq ≫ (baseChangeUnit R w).app _ ≫
      (directImagePlus R g).map ((directImagePlus R q').map e) =
        (DerivedCategory.Plus.Qh.map ((pushforward (ModuleCat.{u} R) q).mapHomotopyCategoryPlus.map u ≫
          (pushforwardSquarePlusIso R w).hom.app K') ≫ ηg) ≫ (directImagePlus R g).map ηq' := by
    have h₀ := comp_eq_of_four_squares
      ((directImageSquareIso R w).hom.naturality e)
      (((directImagePlus R q).map_comp _ _).symm.trans
        ((congrArg (directImagePlus R q).map he).trans ((directImagePlus R q).map_comp _ _)))
      ((pushforward (ModuleCat.{u} R) q).rightDerivedFunctorPlusUnit.naturality u)
      (directImageCompUnit_app_directImageSquareIso R w hK')
    dsimp [baseChangeUnit, directImageCompUnit] at h₀ ⊢
    simp only [Functor.map_comp, Category.assoc, Category.id_comp] at h₀ ⊢
    exact h₀
  exact isIso_homEquiv_symm (directImageAdjunction R g) h₁ (isIso_adjunct_unit _
    (fun n ↦ injective_pushforward q' _ (hK' n)) hw)

variable {S : Set Z}

/-- **Base change.** At an object with no stalks off a closed set `S` on which `q` is closed, base
change is invertible when `g'` maps the compact traces of the fibres of `q'` bijectively onto
those of the fibres of `q`. -/
theorem isIso_baseChange_app [T2Space Z] [T2Space Z'] (G : DPlus R Z) (hS : IsClosed S)
    (hG : ∀ n, ∀ z ∉ S,
      IsZero ((moduleStalk R z).obj ((DerivedCategory.Plus.homologyFunctor _ n).obj G)))
    (hq : IsClosedMap (S.domRestrict q)) (hq' : IsClosedMap ((g' ⁻¹' S).domRestrict q'))
    (hK : ∀ y', IsCompact (q' ⁻¹' {y'} ∩ g' ⁻¹' S))
    (hinj : ∀ y', Set.InjOn g' (q' ⁻¹' {y'} ∩ g' ⁻¹' S))
    (hsurj : ∀ y', Set.SurjOn g' (q' ⁻¹' {y'} ∩ g' ⁻¹' S) (q ⁻¹' {g y'} ∩ S)) :
    IsIso ((baseChange R w).app G) := by
  obtain ⟨K, hKi, ⟨eK⟩⟩ := exists_injective_model G
  rw [← NatTrans.isIso_app_iff_of_iso (baseChange R w) eK]
  obtain ⟨K', hK'i, ⟨eK'⟩⟩ :=
    exists_injective_model ((inverseImagePlus R g').obj (DerivedCategory.Plus.Qh.obj K))
  obtain ⟨u, hu⟩ := (pullbackPushforwardAdjunction (ModuleCat.{u} R) g').exists_eq_homEquiv_symm
    hK'i eK'.inv
  have hu' : IsIso (DerivedCategory.Plus.Qh.map
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').mapHomotopyPlus.homEquiv K K').symm
        u)) := by
    have : IsIso ((pullback (ModuleCat.{u} R) g').mapDerivedPlusFactors.hom.app K ≫
      DerivedCategory.Plus.Qh.map
        (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').mapHomotopyPlus.homEquiv K K').symm
          u)) := hu ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((pullback (ModuleCat.{u} R) g').mapDerivedPlusFactors.hom.app K) _
  refine isIso_baseChange_app_of_isIso w hKi hK'i u hu' ?_
  obtain ⟨v, hv⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective u.hom
  obtain ⟨n₀, hn₀⟩ := exists_forall_lt_isZero K
  obtain ⟨m₀, hm₀⟩ := exists_forall_lt_isZero K'
  have hoff : ∀ z ∉ S, ∀ k, (((moduleStalk R z).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj.as).ExactAt k := fun z hz k ↦
    exactAt_stalk_of_isZero ((hG k z hz).of_iso ((moduleStalk R z).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ k).mapIso eK)))
  refine (isIso_Qh_map_adjunct_iff g _ (squareMap w v)
    (hom_map_comp_pushforwardSquarePlusIso w u v hv.symm)).2 ?_
  have hflK : ∀ i, (K.obj.as.X i).IsFlasque := fun i ↦
    haveI := hKi i; MicrolocalSheaf.isFlasque_of_injective _
  have hflK' : ∀ i, (K'.obj.as.X i).IsFlasque := fun i ↦
    haveI := hK'i i; MicrolocalSheaf.isFlasque_of_injective _
  exact quasiIso_adjunct_square w v hflK hn₀ hflK' hm₀
    ((isIso_Qh_map_adjunct_iff g' u v hv.symm).1 hu') hS hq hq' hoff hK hinj hsurj

end Iso

end TopCat.Sheaf.Microlocal
