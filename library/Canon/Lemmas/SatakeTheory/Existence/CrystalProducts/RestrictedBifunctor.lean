import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExactTensor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TotalPairs

/-!
# Products of complexes of quasi-coherent D-modules

A functor of two D-modules that keeps quasi-coherent ones has total complexes of quasi-coherent
D-modules.  If it is exact in both variables, they keep quasi-isomorphisms.  If it is the tensor
product of two functors that keep K-flat complexes, its value on K-flat complexes is the tensor
product of K-flat complexes.

The functor is kept abstract because external products are expensive to unfold.

## Main definitions and results

* `SatakeTheory.restrictBifunctor`: functors of two variables on full subcategories.
* `SatakeTheory.isInvertedBy_totalPairs_restrictBifunctor`: total complexes keep quasi-isomorphisms.
* `SatakeTheory.nonempty_fromKFlat_iso_totalPairs`: the value on K-flat complexes.
-/

universe w u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry DerivedGeometry ClassicalLanglands
open ComplexShape (up)
open DerivedGeometry.SmoothCrystals (fromKFlat fromKFlatIso)

noncomputable section

namespace SatakeTheory

section Restrict

variable {A B D A' B' : Type*} [Category* A] [Category* B] [Category* D] [Category* A']
  [Category* B'] (P : ObjectProperty A) (Q : ObjectProperty B) {R : ObjectProperty D}
  {F : A ⥤ B ⥤ D} (h : ∀ M N, P M → Q N → R ((F.obj M).obj N))

/-- A functor of two variables on full subcategories. -/
def restrictBifunctor : P.FullSubcategory ⥤ Q.FullSubcategory ⥤ R.FullSubcategory where
  obj M := R.lift (Q.ι ⋙ F.obj M.obj) fun N => h _ _ M.property N.property
  map f :=
    { app := fun N => R.homMk ((F.map f.hom).app N.obj)
      naturality := fun _ _ g => R.hom_ext ((F.map f.hom).naturality g.hom) }
  map_id M := NatTrans.ext (funext fun N => R.hom_ext congr(($(F.map_id M.obj)).app N.obj))
  map_comp f g := NatTrans.ext (funext fun N =>
    R.hom_ext congr(($(F.map_comp f.hom g.hom)).app N.obj))

/-- A map to a functor of two variables, on full subcategories. -/
def restrictComparison {T : A' ⥤ B' ⥤ D} {G₁ : A ⥤ A'} {G₂ : B ⥤ B'}
    (ε : G₁ ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ⟶ F) :
    (P.ι ⋙ G₁) ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj (Q.ι ⋙ G₂) ⟶
      restrictBifunctor P Q h ⋙ (Functor.whiskeringRight _ _ _).obj R.ι where
  app M :=
    { app := fun N => (ε.app M.obj).app N.obj
      naturality := fun _ _ g => (ε.app M.obj).naturality g.hom }
  naturality _ _ f := NatTrans.ext (funext fun N => congr(($(ε.naturality f.hom)).app N.obj))

instance [Preadditive A] [Preadditive D] [F.Additive] : (restrictBifunctor P Q h).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun N =>
    R.hom_ext congr(($(F.map_add (f := f.hom) (g := g.hom))).app N.obj))

instance [Preadditive B] [Preadditive D] [∀ M, (F.obj M).Additive] (M : P.FullSubcategory) :
    ((restrictBifunctor P Q h).obj M).Additive where
  map_add {_ _ f g} := R.hom_ext ((F.obj M.obj).map_add (f := f.hom) (g := g.hom))

end Restrict

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
  {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)} [F.Additive] [∀ M, (F.obj M).Additive]
  (h : ∀ M N, isQuasicoherentDModule X M → isQuasicoherentDModule Y N →
    isQuasicoherentDModule Z ((F.obj M).obj N))

instance preservesSums_ι_isQuasicoherentDModule (J : Type) :
    PreservesColimitsOfShape (Discrete J) (isQuasicoherentDModule Z).ι :=
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} (isQuasicoherentDModule Z).ι
  inferInstance

section KFlat

variable {T : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)} [T.Additive] [∀ M, (T.obj M).Additive]
  {G₁ : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)} [G₁.Additive]
  {G₂ : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)} [G₂.Additive]
  (ε : G₁ ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ≅ F)
  {H₁ : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}
  (hH₁ : G₁.mapHomologicalComplex (up ℤ) = H₁)
  (h₁ : ∀ K, isKFlatDModuleComplex Z (((isKFlatDModuleComplex X).ι ⋙ H₁).obj K))
  {H₂ : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}
  (hH₂ : G₂.mapHomologicalComplex (up ℤ) = H₂)
  (h₂ : ∀ K, isKFlatDModuleComplex Z (((isKFlatDModuleComplex Y).ι ⋙ H₂).obj K))
  {m : (isKFlatDModuleComplex Z).FullSubcategory × (isKFlatDModuleComplex Z).FullSubcategory ⥤
    (isKFlatDModuleComplex Z).FullSubcategory}
  (hm : Nonempty (m ⋙ (isKFlatDModuleComplex Z).ι ≅
    (isKFlatDModuleComplex Z).ι.prod (isKFlatDModuleComplex Z).ι ⋙ totalPairs T))

include ε hH₁ hH₂ hm in
/-- The tensor product of two functors that keep K-flat complexes, on K-flat complexes. -/
theorem nonempty_fromKFlat_iso_totalPairs :
    Nonempty ((((isKFlatDModuleComplex Z).lift ((isKFlatDModuleComplex X).ι ⋙ H₁) h₁).prod
        ((isKFlatDModuleComplex Z).lift ((isKFlatDModuleComplex Y).ι ⋙ H₂) h₂) ⋙ m) ⋙
        fromKFlat Z ≅
      (fromKFlat X).prod (fromKFlat Y) ⋙ totalPairs
        (restrictBifunctor (isQuasicoherentDModule X) (isQuasicoherentDModule Y) h)) := by
  subst hH₁ hH₂
  exact nonempty_comp_iso_totalPairs
    (restrictComparison (isQuasicoherentDModule X) (isQuasicoherentDModule Y) h ε.hom)
    (fun A B => inferInstanceAs (IsIso ((ε.hom.app A.obj).app B.obj))) hm (fromKFlatIso Z)
    (Functor.isoWhiskerRight (fromKFlatIso X).symm (G₁.mapHomologicalComplex (up ℤ)))
    (Functor.isoWhiskerRight (fromKFlatIso Y).symm (G₂.mapHomologicalComplex (up ℤ)))

end KFlat

section Exact

/-- The stalk of a quasi-coherent D-module at a point, as a module over the integers. -/
@[reducible] def stalkDModule (z : Z.left) : DModule Z ⥤ ModuleCat.{u} ℤ :=
  (isQuasicoherentDModule Z).ι ⋙ RelativeBimodule.stalkModule (S := differentialOperatorSheaf Z) z

/-- A map of quasi-coherent D-modules is an isomorphism if it is one on all stalks. -/
theorem jointlyReflectIsomorphisms_stalkDModule :
    JointlyReflectIsomorphisms (stalkDModule (Z := Z)) where
  isIso g hg :=
    have (z : Z.left) : IsIso ((RelativeBimodule.stalkModule (S := differentialOperatorSheaf Z)
      z).map ((isQuasicoherentDModule Z).ι.map g)) := hg z
    have := (RelativeBimodule.jointlyReflectIsomorphisms_stalkModule
      (S := differentialOperatorSheaf Z)).isIso ((isQuasicoherentDModule Z).ι.map g)
    isIso_of_reflects_iso g (isQuasicoherentDModule Z).ι

variable [∀ M, PreservesFiniteLimits (F.obj M)] [∀ M, PreservesFiniteColimits (F.obj M)]
  [∀ N, PreservesFiniteLimits (F.flip.obj N)] [∀ N, PreservesFiniteColimits (F.flip.obj N)]
  [HasDerivedCategory.{w} (DModule Z)]

/-- Total complexes of a biexact functor of D-modules keep quasi-isomorphisms of complexes of
quasi-coherent D-modules. -/
theorem isInvertedBy_totalPairs_restrictBifunctor :
    ((quasiIso (DModule X) (up ℤ)).prod (quasiIso (DModule Y) (up ℤ))).IsInvertedBy
      (totalPairs (restrictBifunctor (isQuasicoherentDModule X) (isQuasicoherentDModule Y) h) ⋙
        DerivedCategory.Q) := by
  have (z : Z.left) : PreservesColimitsOfSize.{0, 0}
      (RelativeBimodule.stalkModule (S := differentialOperatorSheaf Z) z) :=
    have := SheafOfModules.preservesColimitsOfSize_stalkAb (R := differentialOperatorSheaf Z) z
    have := preservesColimitsOfSize_shrink.{0, u, 0, u}
      (SheafOfModules.stalkAb (differentialOperatorSheaf Z) z)
    inferInstance
  have (z : Z.left) (M : DModule X) : ((restrictBifunctor (isQuasicoherentDModule X)
      (isQuasicoherentDModule Y) h).obj M ⋙ stalkDModule z).PreservesHomology :=
    inferInstanceAs ((isQuasicoherentDModule Y).ι ⋙ F.obj M.obj ⋙
      RelativeBimodule.stalkModule (S := differentialOperatorSheaf Z) z).PreservesHomology
  have (z : Z.left) (N : DModule Y) : ((restrictBifunctor (isQuasicoherentDModule X)
      (isQuasicoherentDModule Y) h).flip.obj N ⋙ stalkDModule z).PreservesHomology :=
    inferInstanceAs ((isQuasicoherentDModule X).ι ⋙ F.flip.obj N.obj ⋙
      RelativeBimodule.stalkModule (S := differentialOperatorSheaf Z) z).PreservesHomology
  exact isInvertedBy_totalPairs _ (G := stalkDModule) jointlyReflectIsomorphisms_stalkDModule

end Exact

end SatakeTheory

end
