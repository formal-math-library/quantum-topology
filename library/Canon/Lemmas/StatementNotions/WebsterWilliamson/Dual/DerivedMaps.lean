import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RepresentedSections

/-!
# Sheaves of maps as a right derived functor

Let `E X` be exact functors that depend on an object `X` of a site, and let `K` be an object in
degree zero. The sheaf of the maps from the objects `E X K` to a complex is the cohomology of the
right derived functor of the sheaf of the maps to an object.

## Main results

* `WebsterWilliamson.nonempty_mapsSheaf_rightDerived_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {R : Type} [CommRing R] {D D' : Type*} [Category* D] [Category* D'] [Preadditive D]
  [Preadditive D'] [Linear R D] [Linear R D'] [LocallySmall.{0} D] [LocallySmall.{0} D']
  (G : D' ⥤ D) [G.Full] [G.Faithful] [G.Additive] [G.Linear R]

theorem mapsToFullyFaithful_app {K L : D'} (x : K ⟶ L) :
    (mapsToFullyFaithful R G L).hom.app (op K) (mapsToEquiv R (G.map x)) = mapsToEquiv R x := by
  let e : (K ⟶ L) ≃ₗ[R] (G.obj K ⟶ G.obj L) :=
    .ofBijective (G.mapLinearMap R) ⟨G.map_injective, G.map_surjective⟩
  exact (congrArg (fun y ↦ mapsToEquiv R (e.symm y)) ((mapsToEquiv R).symm_apply_apply _)).trans
    (congrArg (mapsToEquiv R) (e.symm_apply_apply x))

/-- A fully faithful functor does not change the modules of maps, as functors of both objects. -/
def mapsToFullyFaithfulIso {C : Type*} [Category* C] (P : C ⥤ D') :
    G ⋙ mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj (P ⋙ G).op ≅
      mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj P.op :=
  NatIso.ofComponents (fun L ↦ Functor.isoWhiskerLeft P.op (mapsToFullyFaithful R G L))
    fun {L L'} f ↦ NatTrans.ext (funext fun X ↦ mapsTo_ext R fun x ↦ by
      obtain ⟨x, rfl⟩ := G.map_surjective x
      refine (congrArg ((mapsToFullyFaithful R G L').hom.app (op (P.obj X.unop)))
        ((map_app_mapsToEquiv (G.map f) (G.map x)).trans
          (congrArg (mapsToEquiv R) (G.map_comp x f).symm))).trans ?_
      exact (mapsToFullyFaithful_app G (x ≫ f)).trans ((map_app_mapsToEquiv f x).symm.trans
        (congrArg (((mapsTo R).map f).app (op (P.obj X.unop))) (mapsToFullyFaithful_app G x).symm)))

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {A : Type*} [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  [LocallySmall.{0} A] [LocallySmall.{0} (Plus A)] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)] {K : A}
  {M : ℤ → (Plus A)ᵒᵖ ⥤ Plus A ⥤ Sheaf J (ModuleCat.{0} R)}

omit [LocallySmall.{0} A] in
/-- If the sheaf of the maps to a complex depends on its cohomology in degree zero, then the sheaf
of the maps of degree `j` depends in the same way on its cohomology in degree `j`. -/
theorem nonempty_mapsSheaf_homology_iso
    (hM : ∀ j, M j = (shiftFunctor _ j ⋙ mapsSheaf J R (derivedFamily E)).flip) {K : Plus A}
    {T : A ⥤ Sheaf J (ModuleCat.{0} R)} (i : (mapsSheaf J R (derivedFamily E)).flip.obj (op K) ≅
      Plus.homologyFunctor _ 0 ⋙ T) (j : ℤ) :
    Nonempty ((M j).obj (op K) ≅ Plus.homologyFunctor _ j ⋙ T) :=
  ⟨(eqToIso (hM j)).app (op K) ≪≫ Functor.isoWhiskerLeft (shiftFunctor _ j) i ≪≫
    Functor.isoWhiskerRight ((Plus.homologyFunctor _ 0).shiftIso j 0 j (add_zero j)) T⟩

variable [EnoughInjectives A] [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]

theorem nonempty_mapsSheaf_zero_iso {H : A ⥤ Sheaf J (ModuleCat.{0} R)} [H.Additive]
    (h : (mapsSheaf J R E).flip.obj (op K) ≅ H) :
    Nonempty ((mapsSheaf J R (derivedFamily E)).flip.obj (op ((Plus.singleFunctor A 0).obj K)) ≅
      H.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0) := by
  let := HasDerivedCategory.standard (Cᵒᵖ ⥤ ModuleCat.{0} R)
  let P := E.flip.obj K
  let G := mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj P.op
  have hG {L L' : A} (f : L ⟶ L') {X : C} (x : P.obj X ⟶ L) :
      (G.map f).app (op X) (mapsToEquiv R x) = mapsToEquiv R (x ≫ f) := map_app_mapsToEquiv f x
  have : G.Additive :=
    ⟨fun {L L'} f g ↦ NatTrans.ext (funext fun X ↦ mapsTo_ext R fun x ↦ (hG (f + g) x).trans
      ((congrArg (mapsToEquiv R) (Preadditive.comp_add _ _ _ x f g)).trans
        ((map_add (mapsToEquiv R) _ _).trans (congrArg₂ (· + ·) (hG f x) (hG g x)).symm)))⟩
  have : G.Linear R :=
    ⟨fun {L L'} f r ↦ NatTrans.ext (funext fun X ↦ mapsTo_ext R fun x ↦ (hG (r • f) x).trans
      ((congrArg (mapsToEquiv R) (Linear.comp_smul _ _ _ x r f)).trans
        ((map_smul (mapsToEquiv R) r _).trans (congrArg (r • ·) (hG f x)).symm)))⟩
  obtain ⟨i₁⟩ := nonempty_mapsTo_iso (G := G) (P := P) (e := fun X ↦ mapsToEquiv R (𝟙 (P.obj X)))
    (fun X I ↦ (funext fun f ↦ ((hG f (𝟙 (P.obj X))).trans
      (congrArg (mapsToEquiv R) (Category.id_comp f))).symm :
        ⇑(mapsToEquiv (K := P.obj X) (L := I) R) = _) ▸ (mapsToEquiv R).bijective) fun {X Y} a ↦
          (map_mapsToEquiv (P.map a) (𝟙 (P.obj Y))).trans ((congrArg (mapsToEquiv R)
            ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
              (hG (P.map a) (𝟙 (P.obj X))).symm)
  let i₂ := derivedSquareIso (𝟭 _) (presheafToSheaf J _) (F' := G) (F := H)
    ((mapsSheafObjIso J (.refl P)).symm ≪≫ h ≪≫ H.leftUnitor.symm)
  exact ⟨mapsSheafSingleIso E K J ≪≫ Functor.isoWhiskerRight i₁ (presheafToSheaf J _) ≪≫
    Functor.isoWhiskerLeft G.rightDerivedFunctorPlus
      ((presheafToSheaf J (ModuleCat.{0} R)).mapDerivedPlusHomologyIso 0).symm ≪≫
    Functor.isoWhiskerRight (i₂ ≪≫ Functor.isoWhiskerRight (Functor.mapDerivedPlusId _)
      H.rightDerivedFunctorPlus ≪≫ H.rightDerivedFunctorPlus.leftUnitor) (Plus.homologyFunctor _ 0)⟩

attribute [local instance] Functor.rightDerivedPlusCommShift

/-- For an object `K` in degree zero, the sheaf of the maps of degree `j` to a complex is the
cohomology in degree `j` of the right derived functor of the sheaf of the maps to an object. -/
theorem nonempty_mapsSheaf_rightDerived_iso
    (hM : ∀ j, M j = (shiftFunctor _ j ⋙ mapsSheaf J R (derivedFamily E)).flip) (K : A)
    [((M 0).obj (op ((Plus.singleFunctor A 0).obj K))).Additive] (j : ℤ) :
    Nonempty ((M j).obj (op ((Plus.singleFunctor A 0).obj K)) ≅
      (Plus.singleFunctor A 0 ⋙ (M 0).obj
        (op ((Plus.singleFunctor A 0).obj K))).rightDerivedFunctorPlus ⋙
          Plus.homologyFunctor _ j) := by
  let K' := op ((Plus.singleFunctor A 0).obj K)
  let S := (mapsSheaf J R (derivedFamily E)).flip.obj K'
  let H := Plus.singleFunctor A 0 ⋙ (M 0).obj K'
  have e (j : ℤ) : (M j).obj K' ≅ shiftFunctor _ j ⋙ S := (eqToIso (hM j)).app K'
  let e₀ : Plus.singleFunctor A 0 ⋙ S ≅ (mapsSheaf J R E).flip.obj (op K) :=
    Functor.isoWhiskerLeft _ (mapsSheafSingleIso E K J) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (mapsToFullyFaithfulIso (Plus.singleFunctor A 0) (E.flip.obj K)) _ ≪≫
        (mapsSheafObjIso J (.refl _)).symm
  obtain ⟨i⟩ := nonempty_mapsSheaf_zero_iso (H := H) (e₀.symm ≪≫ Functor.isoWhiskerLeft _
    (S.leftUnitor.symm ≪≫ Functor.isoWhiskerRight (shiftFunctorZero _ ℤ).symm S ≪≫ (e 0).symm))
  exact ⟨e j ≪≫ Functor.isoWhiskerLeft (shiftFunctor _ j) i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (H.rightDerivedFunctorPlus.commShiftIso j) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        ((Plus.homologyFunctor _ 0).shiftIso j 0 j (add_zero j))⟩

end WebsterWilliamson
