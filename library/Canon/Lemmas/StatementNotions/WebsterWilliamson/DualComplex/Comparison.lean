import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExtComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.FamilyHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.ExtModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.FullyFaithful
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.Subcategory
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.Comparison
import Canon.StatementNotions.WebsterWilliamson.Adic.SystemHom

/-!
# The sheaves `Ext^j(K, L)` of `ℓ`-adic systems as cohomology sheaves

The complex `Hom(K, L)` of two complexes of `ℓ`-adic systems has a right derived functor in both
variables. Its cohomology sheaves are the sheaves `Ext^j(K, L)`.

## Main results

* `WebsterWilliamson.Adic.hasRightDerivedFunctor_homSystem`
* `WebsterWilliamson.Adic.nonempty_homology_extSystem_iso`
-/

open CategoryTheory DerivedCategory Functor Limits Opposite

noncomputable section

namespace WebsterWilliamson

section

variable {A V W P : Type*} [Category* A] [Category* V] [Category* W] [Category* P] [Preadditive A]
  [Preadditive V] [Preadditive W] [Preadditive P] {ι : A ⥤ V} {Φ : W ⥤ V} {Ψ : V ⥤ W} {G : W ⥤ P}
  [ι.Additive] [Φ.Additive] [Ψ.Additive] [G.Additive] (η : Φ ⋙ Ψ ≅ 𝟭 W) (ε : Ψ ⋙ Φ ≅ 𝟭 V)
  {HV : (CochainComplex V ℤ)ᵒᵖ × CochainComplex V ℤ ⥤ CochainComplex V ℤ}
  {HW : (CochainComplex W ℤ)ᵒᵖ × CochainComplex W ℤ ⥤ CochainComplex W ℤ}
  (β : HW ⋙ Φ.mapHomologicalComplex _ ≅
    (Φ.mapHomologicalComplex _).op.prod (Φ.mapHomologicalComplex _) ⋙ HV)

/-- Complexes of maps that correspond to each other under an equivalence of categories. -/
def correspondingHomIso : ((ι.mapHomologicalComplex (.up ℤ)).op.prod (ι.mapHomologicalComplex _) ⋙
      HV) ⋙ (Ψ ⋙ G).mapHomologicalComplex _ ≅
    ((ι ⋙ Ψ).mapHomologicalComplex (.up ℤ)).op.prod ((ι ⋙ Ψ).mapHomologicalComplex _) ⋙
      HW ⋙ G.mapHomologicalComplex _ :=
  let e : (ι ⋙ Ψ).mapHomologicalComplex (.up ℤ) ⋙ Φ.mapHomologicalComplex _ ≅
      ι.mapHomologicalComplex _ :=
    mapHomologicalComplexCompIso (isoWhiskerLeft ι ε) _
  let e₁ : HW ≅ (Φ.mapHomologicalComplex _).op.prod (Φ.mapHomologicalComplex _) ⋙ HV ⋙
      Ψ.mapHomologicalComplex _ :=
    isoWhiskerLeft HW ((mapHomologicalComplexIdIso W _).symm ≪≫
      (mapHomologicalComplexCompIso η _).symm) ≪≫ isoWhiskerRight β (Ψ.mapHomologicalComplex _)
  let e₂ : HV ⋙ (Ψ ⋙ G).mapHomologicalComplex _ ≅
      (HV ⋙ Ψ.mapHomologicalComplex _) ⋙ G.mapHomologicalComplex _ :=
    isoWhiskerLeft HV (mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) _).symm
  isoWhiskerLeft ((ι.mapHomologicalComplex (.up ℤ)).op.prod (ι.mapHomologicalComplex _)) e₂ ≪≫
    isoWhiskerRight (NatIso.prod (NatIso.op e) e.symm)
      ((HV ⋙ Ψ.mapHomologicalComplex _) ⋙ G.mapHomologicalComplex _) ≪≫
    isoWhiskerLeft (((ι ⋙ Ψ).mapHomologicalComplex (.up ℤ)).op.prod
      ((ι ⋙ Ψ).mapHomologicalComplex _)) (isoWhiskerRight e₁.symm (G.mapHomologicalComplex _))

/-- A functor of two variables, composed with two functors. -/
def flipCompIso {B D D' P W V : Type*} [Category* B] [Category* D] [Category* D'] [Category* P]
    [Category* W] [Category* V] (s : B ⥤ D) (X : D ⥤ D' ⥤ P) (S : P ⥤ W) (T : W ⥤ V) :
    (s ⋙ X ⋙ (whiskeringRight _ _ _).obj (S ⋙ T)).flip ≅
      (s ⋙ X ⋙ (whiskeringRight _ _ _).obj S).flip ⋙ (whiskeringRight _ _ _).obj T :=
  Iso.refl _

end

namespace Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The restriction of an `ℓ`-adic system to a chart, extended by zero, as a sheaf on the charts. -/
def chartRestrictionIso : chartRestriction S F E ⋙ (whiskeringRight _ _ _).obj (chartSheaf S F E) ≅
    extendedRestriction (S.etaleTopology F) (IntegerRing E) ⋙
      (whiskeringLeft _ _ _).obj (chartSheaf S F E) :=
  (NatIso.ofComponents chartSheafSquare fun f ↦ chartSheafSquare_naturality f).symm

/-- The complex of the maps between two complexes of `ℓ`-adic systems, on the charts. -/
def weilHomIso : weilHom S F E ⋙
      ((toSystem S F _).inv ⋙ sheafToPresheaf (S.etaleTopology F) _).mapHomologicalComplex _ ≅
    mapsFunctor (IntegerRing E) (chartRestriction S F E) :=
  correspondingHomIso (Φ := toSystem S F _) (Ψ := (toSystem S F _).inv)
    (toSystem S F (IntegerRing E)).asEquivalence.unitIso.symm
    (toSystem S F (IntegerRing E)).asEquivalence.counitIso
      (Weil.homSystemIso S F (IntegerRing E)) ≪≫
    isoWhiskerLeft _ (homFunctorIso _ _) ≪≫
      (mapsFunctorIso (IntegerRing E) (chartRestrictionIso S F E)).symm

/-- This complex, as the Weil sheaves of a complex of `ℓ`-adic systems. -/
def homSystemModuleIso : (homSystem S F E ⋙ (IsModule ℓ).ι.mapHomologicalComplex _) ⋙
      ((toSystem S F _).inv ⋙ sheafToPresheaf (S.etaleTopology F) _).mapHomologicalComplex _ ≅
    mapsFunctor (IntegerRing E) (chartRestriction S F E) :=
  isoWhiskerRight (liftComplexesIso (weilHom S F E) (isModule_homSystem rfl)) _ ≪≫ weilHomIso S F E

/-- Sheaves on the charts, as Weil sheaves. -/
def chartAdjunction : presheafToSheaf (S.etaleTopology F) (ModuleCat.{0} (IntegerRing E)) ⋙
      toSystem S F _ ⊣ (toSystem S F _).inv ⋙ sheafToPresheaf _ _ :=
  (sheafificationAdjunction _ _).comp (toSystem S F _).asEquivalence.toAdjunction

/-- The sheaf `Ext^j(K, L)`, as an `ℓ`-adic system. -/
def extModule (j : ℤ) : (Plus (ModuleSystem S F E))ᵒᵖ × Plus (ModuleSystem S F E) ⥤
    ModuleSystem S F E :=
  ObjectProperty.lift _ (uncurry.obj (extSystem S F E j)) fun P ↦ isModule_extSystem j P.1 P.2

/-- The sheaves `Ext^j(K, L)` are the sheaves of maps for the restriction to the charts. -/
def extSystemIso (j : ℤ) : (shiftFunctor (Plus (ModuleSystem S F E)) j ⋙
      mapsPresheaf (IntegerRing E) (derivedFamily (chartRestriction S F E)) ⋙
        (whiskeringRight _ _ _).obj (presheafToSheaf (S.etaleTopology F) _ ⋙
          toSystem S F _)).flip ≅ extSystem S F E j :=
  flipCompIso _ _ _ _

/-- The right derived functor of the complex of the maps between two complexes of `ℓ`-adic systems
exists. -/
instance hasRightDerivedFunctor_homSystem :
    ((CochainComplex.Plus.ι (ModuleSystem S F E)).op.prod (CochainComplex.Plus.ι _) ⋙
      homSystem S F E ⋙ Q).HasRightDerivedFunctor (quasiIsoPairs _) :=
  hasRightDerivedFunctor_of_embedding (X := extModule S F E)
    (fun _ ↦ ObjectProperty.liftCompιIso _ _ _)
    (sheafHomology (chartAdjunction S F E) (homSystemModuleIso S F E) (extSystemIso S F E))
    (isIso_sheafHomology (chartAdjunction S F E) (homSystemModuleIso S F E) (extSystemIso S F E))

variable {RF : (Plus (ModuleSystem S F E))ᵒᵖ × Plus (ModuleSystem S F E) ⥤
    DerivedCategory (ModuleSystem S F E)}
  (α : (CochainComplex.Plus.ι (ModuleSystem S F E)).op.prod (CochainComplex.Plus.ι _) ⋙
    homSystem S F E ⋙ Q ⟶ derivedPairs _ ⋙ RF) [RF.IsRightDerivedFunctor α (quasiIsoPairs _)]

include α in
/-- The sheaves `Ext^j(K, L)` are its cohomology sheaves, naturally in `K` and `L`. -/
theorem nonempty_homology_extSystem_iso (j : ℤ) :
    Nonempty (RF ⋙ DerivedCategory.homologyFunctor _ j ⋙ (IsModule ℓ).ι ≅
      uncurry.obj (extSystem S F E j)) :=
  nonempty_homology_iso_of_embedding (X := extModule S F E)
    (fun _ ↦ ObjectProperty.liftCompιIso _ _ _)
    (sheafHomology (chartAdjunction S F E) (homSystemModuleIso S F E) (extSystemIso S F E))
    (isIso_sheafHomology (chartAdjunction S F E) (homSystemModuleIso S F E) (extSystemIso S F E))
      α j

end Adic

end WebsterWilliamson
