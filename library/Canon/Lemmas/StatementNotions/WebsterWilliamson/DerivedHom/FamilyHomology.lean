import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.Criterion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomologyMap

/-!
# The derived functor of the complex of the sheaves of maps

Let `E X` be exact functors on an abelian category that depend on an object `X` of a site, and
`H(K, L)` a complex of sheaves that is a functor of two complexes `K` and `L`, with the complexes of
the maps from `E X K` to `L` as sections. Then the right derived functor of `H` exists, and its
cohomology sheaves are the sheaves of the maps from `E X K` to `L⟦j⟧` in the derived category.

## Main definitions and results

* `WebsterWilliamson.sheafHomology`: the map from the cohomology sheaves of `H(K, L)` to the sheaves
  of maps in the derived category.
* `WebsterWilliamson.hasRightDerivedFunctor_sheafMaps`: the right derived functor exists.
* `WebsterWilliamson.exists_homology_sheafMaps_iso`: its cohomology sheaves.
-/

open CategoryTheory Functor Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson

/-- The composition of a transformation to a functor of two variables with a functor. -/
def compTransformation {C D₁ D₂ D₃ P V : Type*} [Category* C] [Category* D₁] [Category* D₂]
    [Category* D₃] [Category* P] [Category* V] {F : C ⥤ P} {L : C ⥤ D₁ × D₂} {s : D₂ ⥤ D₃}
    {T : D₃ ⥤ D₁ ⥤ P} (τ : F ⟶ L ⋙ uncurry.obj (s ⋙ T).flip) (S : P ⥤ V) :
    F ⋙ S ⟶ L ⋙ uncurry.obj (s ⋙ T ⋙ (whiskeringRight _ _ _).obj S).flip where
  app X := S.map (τ.app X)
  naturality _ _ f := (S.map_comp _ _).symm.trans ((congrArg S.map (τ.naturality f)).trans
    ((S.map_comp _ _).trans (congrArg (S.map (τ.app _) ≫ ·) (S.map_comp _ _))))

variable {C : Type 1} [Category.{0} C] {A : Type 1} [Category.{1} A] [Abelian A] {R : Type}
  [CommRing R] [Linear R A] [LocallySmall.{0} A] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
  {V : Type 1} [Category.{1} V] [Abelian V] {S : (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ V}
  {G : V ⥤ (Cᵒᵖ ⥤ ModuleCat.{0} R)} (adj : S ⊣ G) [IsIso adj.counit] [S.Additive] [G.Additive]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex V ℤ}
  (γ : H ⋙ G.mapHomologicalComplex _ ≅ mapsFunctor R E)

include adj in
/-- The cohomology of a complex of sheaves is the sheaf of that of the complex of presheaves. -/
def presheafHomologyIso (j : ℤ) : H ⋙ HomologicalComplex.homologyFunctor _ _ j ≅
    mapsFunctor R E ⋙ HomologicalComplex.homologyFunctor _ _ j ⋙ S :=
  isoWhiskerLeft H (isoWhiskerRight ((mapHomologicalComplexIdIso V _).symm ≪≫
    (mapHomologicalComplexCompIso (asIso adj.counit) _).symm)
      (HomologicalComplex.homologyFunctor V _ j)) ≪≫
    isoWhiskerLeft (H ⋙ G.mapHomologicalComplex _) (S.mapHomologicalComplexHomologyIso j) ≪≫
      isoWhiskerRight γ (HomologicalComplex.homologyFunctor _ _ j ⋙ S)

variable [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  [HasDerivedCategory A] [LocallySmall.{0} (Plus A)]

variable [HasDerivedCategory V] {T : ℤ → (Plus A)ᵒᵖ ⥤ Plus A ⥤ V}
  (ε : ∀ j, (shiftFunctor (Plus A) j ⋙ mapsPresheaf R (derivedFamily E) ⋙
    (whiskeringRight _ _ _).obj S).flip ≅ T j)

/-- The map from the cohomology sheaves of a complex of sheaves of maps to the sheaves of maps in
the derived category. -/
def sheafHomology (j : ℤ) :
    ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q) ⋙
      DerivedCategory.homologyFunctor V j ⟶ derivedPairs A ⋙ uncurry.obj (T j) :=
  whiskerLeft ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A))
    (whiskerLeft H (homologyFunctorFactors V j).hom ≫ (presheafHomologyIso adj γ j).hom) ≫
      compTransformation (homologyTransformation R E j) _ ≫
        whiskerLeft (derivedPairs A) (uncurry.map (ε j).hom)

theorem isIso_sheafHomology (j : ℤ) (K L : CochainComplex.Plus A)
    (hL : ∀ n, Injective (L.obj.X n)) : IsIso ((sheafHomology adj γ ε j).app (op K, L)) := by
  have : IsIso ((homologyTransformation R E j).app (op K, L)) :=
    isIso_homologyToMaps fun _ ↦ bijective_map_injective hL _
  have : IsIso ((compTransformation (homologyTransformation R E j) S).app (op K, L)) :=
    inferInstanceAs (IsIso (S.map ((homologyTransformation R E j).app _)))
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)

variable [EnoughInjectives A]

include adj γ in
/-- The right derived functor of the complex of the sheaves of maps exists. -/
theorem hasRightDerivedFunctor_sheafMaps :
    ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q).HasRightDerivedFunctor
      (quasiIsoPairs A) :=
  hasRightDerivedFunctor_of_isIso (sheafHomology adj γ fun _ ↦ Iso.refl _)
    (isIso_sheafHomology adj γ _)

/-- The sheaves of maps in the derived category are the cohomology of the right derived functor. -/
theorem exists_homology_sheafMaps_iso {RF : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory V}
    (α : (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q ⟶
      derivedPairs A ⋙ RF) [RF.IsRightDerivedFunctor α (quasiIsoPairs A)] (j : ℤ) :
    ∃ e : RF ⋙ DerivedCategory.homologyFunctor V j ≅ uncurry.obj (T j),
      whiskerRight α _ ≫ whiskerLeft (derivedPairs A) e.hom = sheafHomology adj γ ε j := by
  obtain ⟨e, he⟩ := exists_homology_rightDerived_iso (sheafHomology adj γ ε)
    (isIso_sheafHomology adj γ ε) RF α j
  exact ⟨e, NatTrans.ext (funext he)⟩

end WebsterWilliamson
