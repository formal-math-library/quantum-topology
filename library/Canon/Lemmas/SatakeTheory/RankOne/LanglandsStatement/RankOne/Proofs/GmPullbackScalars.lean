import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.GmOperators
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsInverseImage

/-!
# Pullback of the crystal of the functions from the point, with its scalars

For a smooth algebra over a field, pullback along the structure map carries the crystal of the
functions of the field to that of the algebra, and the multiples of the identity to the same
multiples.

## Main results

* `DerivedGeometry.exists_iso_pullback_crystals_smul`: the isomorphism.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet MonoidalCategory
open InfinityCat InfinityFoundations AlgebraicGeometry CobordismGeneral.Localisation
open LanglandsStatement (schemeDeRham)
open _root_.DerivedCategory (Q singleFunctor singleFunctorsPostcompQIso)

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

section Single

variable {C : Type*} [Category* C] [Abelian C] {k : Type*} [Semiring k] [Linear k C]

/-- Multiples of the identity of a complex in degree zero. -/
theorem single_map_smul_id (r : k) (M : C) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map (r • 𝟙 M) =
      r • 𝟙 ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) := by
  ext
  simp [HomologicalComplex.single_map_f_self]

end Single

/-- Families of endomorphisms carried to each other along a square of functors. -/
theorem exists_iso_map_comp {ι : Type*} {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {EA : D ⥤ C} {EB : D' ⥤ C'} {G : D ⥤ D'} {F : C ⥤ C'}
    (ν : G ⋙ EB ≅ EA ⋙ F) {N : D} {N' : D'} (β : G.obj N ≅ N') {x : C} {y : C'}
    (a : x ≅ EA.obj N) (b : EB.obj N' ≅ y) {fx : ι → (x ⟶ x)} {fN : ι → (N ⟶ N)}
    {fN' : ι → (N' ⟶ N')} {fy : ι → (y ⟶ y)} (ha : ∀ i, fx i ≫ a.hom = a.hom ≫ EA.map (fN i))
    (hβ : ∀ i, G.map (fN i) ≫ β.hom = β.hom ≫ fN' i)
    (hb : ∀ i, EB.map (fN' i) ≫ b.hom = b.hom ≫ fy i) :
    ∃ w : F.obj x ≅ y, ∀ i, F.map (fx i) ≫ w.hom = w.hom ≫ fy i := by
  refine ⟨F.mapIso a ≪≫ (ν.app N).symm ≪≫ EB.mapIso β ≪≫ b, fun i => ?_⟩
  have h := fun {z : C'} (m : EB.obj (G.obj N) ⟶ z) => ν.inv.naturality_assoc (fN i) m
  simp only [Functor.comp_map] at h
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← F.map_comp_assoc, ha, F.map_comp, Category.assoc, h, ← EB.map_comp_assoc, hβ,
    EB.map_comp, Category.assoc, hb]

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  {X Y : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X)
  (q : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ Y) [IsIso q]
  [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] (f : Y ⟶ X)
  (hf : q ≫ f =
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k k B)).op ≫ p)
  {cA : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k k)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham X)}
  (hcA : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k k)) (ComplexShape.up ℤ))) cA)
  (hA : AreNaturallyEquivalent (cA ≫ restrictSchemeDeRham p)
    (PointModels.crystalSections (PointModels.isResolved_standard k k) ≫ restrictFiniteType k k))
  {cB : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham Y)}
  (hcB : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k B)) (ComplexShape.up ℤ))) cB)
  (hB : AreNaturallyEquivalent (cB ≫ restrictSchemeDeRham q)
    (PointModels.crystalSections (PointModels.isResolved_standard k B) ≫ restrictFiniteType k B))

include hf hcA hA hcB hB in
/-- **Pullback of the crystal of the functions of the field**, with the scalars. -/
theorem exists_iso_pullback_crystals_smul :
    ∃ w : (hoFunctor.map (Prestack.underlyingPullback
          (ReductionPoint.schemeDeRhamPrestackMap f))).toFunctor.obj
        ((nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA)).obj
          (functionsComplex k k)) ≅
        (nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB)).obj
          (functionsComplex k B),
      ∀ r : k, (hoFunctor.map (Prestack.underlyingPullback
          (ReductionPoint.schemeDeRhamPrestackMap f))).toFunctor.map
        ((nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA)).map
          (r • 𝟙 (functionsComplex k k))) ≫ w.hom =
        w.hom ≫ (nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB)).map
          (r • 𝟙 (functionsComplex k B)) := by
  have := quasicategory_dgAlgebra k
  let : HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k k)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  let : HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := (Prestack.isStableCategory_qcoh (schemeDeRham X)).quasicategory
  have := (Prestack.isStableCategory_qcoh (schemeDeRham Y)).quasicategory
  let DA := differentialOperators k k
  let DB := differentialOperators k B
  let HA : CochainComplex (ModuleCat.{u} DA) ℤ ⥤
      hoFunctor.obj (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) := nerveToHo ⋙
        SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA)
  let HB : CochainComplex (ModuleCat.{u} DB) ℤ ⥤
      hoFunctor.obj (Prestack.QCoh (schemeDeRham Y) : SSet.{u + 1}) := nerveToHo ⋙
        SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB)
  have : HA.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hcA
  have : HB.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hcB
  let EA := (Localization.uniq Q HA (HomologicalComplex.quasiIso (ModuleCat.{u} DA) _)).functor
  let EB := (Localization.uniq Q HB (HomologicalComplex.quasiIso (ModuleCat.{u} DB) _)).functor
  let eA : Q ⋙ EA ≅ HA := Localization.compUniqFunctor Q HA _
  let eB : Q ⋙ EB ≅ HB := Localization.compUniqFunctor Q HB _
  obtain ⟨G, _, _, _, eG, heG, -, ⟨ν⟩⟩ := exists_inverseImage_crystals (A := k) (B := B) p q f hf
    (isEquivalence_toAnimated k) (EA := EA) (cA := cA) hA eA (EB := EB) (cB := cB) hB eB
  let F := (hoFunctor.map (Prestack.underlyingPullback
    (ReductionPoint.schemeDeRhamPrestackMap f))).toFunctor
  -- functions in degree zero as values of the two localisations
  let sA : singleFunctor (ModuleCat.{u} DA) 0 ⋙ EA ≅
      HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⋙ HA :=
    Functor.isoWhiskerRight ((SingleFunctors.evaluation _ _ 0).mapIso
        (singleFunctorsPostcompQIso (ModuleCat.{u} DA))) EA ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eA
  let sB : singleFunctor (ModuleCat.{u} DB) 0 ⋙ EB ≅
      HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⋙ HB :=
    Functor.isoWhiskerRight ((SingleFunctors.evaluation _ _ 0).mapIso
        (singleFunctorsPostcompQIso (ModuleCat.{u} DB))) EB ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eB
  obtain ⟨α⟩ := nonempty_functions_iso_free_base k
  obtain ⟨τ⟩ := nonempty_transfer_iso_functions k B
  have hα : ∀ r : k, (r • 𝟙 (ModuleCat.of DA k)) ≫ α.inv =
      α.inv ≫ FilteredAlgebra.rightScalar (MulOpposite.op (algebraMap k DA r)) := fun r => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change α.inv.hom (algebraMap k DA r • x) = α.inv.hom x * algebraMap k DA r
    rw [map_smul]
    exact Algebra.commutes r _
  have hτ : ∀ r : k, (DifferentialFrame.transferAction DB (transferOperators k k B)
      (MulOpposite.op (algebraMap k DA r))) ≫ τ.hom =
      τ.hom ≫ (r • 𝟙 (ModuleCat.of DB B)) := fun r => by
    refine ModuleCat.hom_ext (LinearMap.ext fun P => ?_)
    change τ.hom.hom (MulOpposite.op (algebraMap k DA r) • P) = algebraMap k DB r • τ.hom.hom P
    rw [← map_smul]
    refine congrArg τ.hom.hom (Subtype.ext (LinearMap.ext fun x => ?_))
    exact P.1.map_smul r x
  let SA := singleFunctor (ModuleCat.{u} DA) 0
  let SB := singleFunctor (ModuleCat.{u} DB) 0
  refine exists_iso_map_comp ν (N' := SB.obj (ModuleCat.of DB B)) (eG ≪≫ SB.mapIso τ)
    ((sA.app (ModuleCat.of DA k)).symm ≪≫ EA.mapIso (SA.mapIso α.symm))
    (sB.app (ModuleCat.of DB B))
    (fN := fun r => SA.map (FilteredAlgebra.rightScalar (MulOpposite.op (algebraMap k DA r))))
    (fN' := fun r : k => SB.map (r • 𝟙 (ModuleCat.of DB B))) (fun r => ?_) (fun r => ?_)
    fun r => ?_
  · rw [← single_map_smul_id]
    refine (sA.inv.naturality_assoc (r • 𝟙 (ModuleCat.of DA k)) (EA.map (SA.map α.inv))).trans ?_
    simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp, SA, hα, Iso.trans_hom,
      Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% (heG (algebraMap k DA r)), ← Functor.map_comp, hτ, Functor.map_comp]
  · rw [← single_map_smul_id]
    exact sB.hom.naturality (r • 𝟙 (ModuleCat.of DB B))

end SatakeTheory.RankOne.DerivedGeometry

end
