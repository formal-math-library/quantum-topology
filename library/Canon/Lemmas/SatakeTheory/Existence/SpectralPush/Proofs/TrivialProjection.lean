import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaConverse
import Canon.Lemmas.LanglandsTheory.Sections.ProjectionComposite
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColourPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.TrivialBundles

/-!
# The projection formula along the trivial bundles

Let `Y` be the classifying stack of an affine group.  Over one operation push-forward of sheaves
along the trivial bundles, from the tuples to the tuples with a point of `Y` for each class of
labels, preserves small colimits and satisfies the projection formula.

## Main results

* `SatakeTheory.exists_cocontinuous_projection_comp`: composites with equivalences.
* `SatakeTheory.exists_pushforward_trivialBundles`
-/

universe v u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves InfinityCat.Operators
open DerivedGeometry.Prestack (dgPoints.algebra)

namespace SatakeTheory

/-- A cocontinuous right adjoint with the projection formula passes to composites with
equivalences. -/
theorem exists_cocontinuous_projection_comp {C D E : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) {g : D.total ⟶ E.total}
    (hg : IsSymmetricMonoidalFunctor D E g) {h : C.total ⟶ E.total}
    (hh : IsSymmetricMonoidalFunctor C E h) (w : f ≫ g = h)
    (he : InfinityCat.IsEquivalence (underlyingMap g hg.1))
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G)
    (hG : SSet.PreservesSmallColimits.{v} G.hom) (hpf : SatisfiesProjectionFormula hf adj) :
    ∃ (R : underlyingQCat E ⟶ underlyingQCat C)
      (adj' : InfinityCat.Adjunction (underlyingFunctor hh) R),
      SSet.PreservesSmallColimits.{v} R.hom ∧ SatisfiesProjectionFormula hh adj' := by
  have := (underlyingQCat E).property
  obtain ⟨R, adj', hR⟩ := exists_cocontinuous_rightAdjoint_of_model adj hG (underlyingFunctor hh)
    (ΦC := 𝟙 _) (ΦD := underlyingFunctor hg)
    (@isEquivalence_of_isIso _ _ (𝟙 _) _ (ObjectProperty.FullSubcategory.property _)) he
    ((congrArg (AreNaturallyEquivalent · _) (underlyingFunctor_comp hf hg hh w)).mpr
      (areNaturallyEquivalent_refl _))
  have := isLeftAdjoint_colourFunctor hf adj
  have := isEquivalence_colourMap hg he
  let a := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hf)
  let b := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hg)
  refine ⟨R, adj', hR, satisfiesProjectionFormula_of_isIso_projectionMap hh adj'
    ((a.comp b).ofNatIsoLeft (colourMapComp hf hg hh w)) fun B A => ?_⟩
  have := isIso_projectionMap hf adj hpf a
  have := LanglandsTheory.Sections.isIso_projectionMap_of_isEquivalence b
  have := LanglandsTheory.Sections.isIso_projectionMap_comp a b B A
  exact LanglandsTheory.Sections.isIso_projectionMap_ofNatIsoLeft (a.comp b)
    (colourMapComp hf hg hh w) B A

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] {Y : Prestack k} {η : classifyingPoints k H ⟶ Y.obj}
  {π : Prestack.point k ⟶ Y}

/-- **Push-forward along the trivial bundles** over one operation exists, preserves small colimits
and satisfies the projection formula. -/
theorem exists_pushforward_trivialBundles (hη : IsClassifyingStack k H η)
    (hπ : IsTrivialTorsorPoint k H η π) {Z L : SSet.{u + 1}} {t : Z ⟶ (operationTuples X).left}
    {b : L ⟶ (spectralSpace X Y).left} {f : L ⟶ Z} (sq : IsPullback b f (spectralSpace X Y).hom t)
    {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} (hω : t ≫ (operationTuples X).hom ≫ fst _ _ = ω)
    {a : Z ⟶ animatedAlgebras k} (ha : t ≫ operationTuples.toAlgebras X = a)
    (hZ : leftFibrations (lift ω a)) {ω' : L ⟶ nerve FactorisationOperation.{u + 1}}
    (hω' : f ≫ ω = ω') {a' : L ⟶ animatedAlgebras k} (ha' : f ≫ a = a')
    (hL : leftFibrations (lift ω' a')) {s : Z ⟶ L} (hs : s ≫ f = 𝟙 _)
    (hsb : s ≫ b = t ≫ spectralSpace.ofPoint X π) (hsω : s ≫ ω' = ω) (hsa : s ≫ a' = a)
    (ρ : FactorisationOperation.{u + 1}) :
    ∃ (G : underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family
          (dgPoints.algebra (operationPrestack ω a hZ ρ))) ⟶
        underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family
          (dgPoints.algebra (operationPrestack ω' a' hL ρ))))
      (adj : InfinityCat.Adjunction (pullbackFunctor (isModuleFamily_moduleFamilyProj k).family
        (Prestack.dgPointsMap (operationPrestackMap hsω hsa hL hZ ρ))
          (Prestack.dgPointsMap_algebra _)) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
        (FamilySheaves.isSymmetricMonoidalFunctor_pullback
          (isModuleFamily_moduleFamilyProj k).family _ _) adj := by
  have := quasicategory_moduleFamily k
  have := innerFibration_moduleFamilyProj k
  obtain ⟨Q, l, g, hl, hg, hu, hlg⟩ :=
    exists_trivialBundles_factor hη hπ sq hω ha hZ hω' ha' hL hs hsb hsω hsa ρ
  obtain ⟨-, G, adj, hG, hpf⟩ := exists_pushforward_of_hasCompactUnits g
    (Prestack.leftFibrations_dgPointsMap g hg) hu
  refine exists_cocontinuous_projection_comp _
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback (isModuleFamily_moduleFamilyProj k).family
      (Prestack.dgPointsMap l) (Prestack.dgPointsMap_algebra l)) _ ?_
    (Prestack.isEquivalence_underlying_pullback_of_fibrewise l hl) adj hG hpf
  refine (FamilySheaves.pullback_comp _ _ _ _).trans (FamilySheaves.pullback_congr ?_ _)
  rw [← hlg, Prestack.dgPointsMap_comp]

end SatakeTheory
