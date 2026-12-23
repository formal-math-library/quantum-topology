import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSections

/-!
# Restriction to the Grassmannian of sheaves given by crystals

Let the chains with roots over the identity of the colour of `n + 1` points map to a prestack.  A
crystal on the prestack gives a sheaf on the local Hecke spaces over this colour, whose restriction
to the Grassmannian is the pullback of the crystal along the map that forgets the trivialisation of
the first bundle.

## Main definitions and results

* `SatakeTheory.grassmannianRooted`: the chains with roots of the points of the Grassmannian.
* `SatakeTheory.grassmannianParts_eq`: the dg points of the Grassmannian through these chains.
* `SatakeTheory.grassmannianRestriction_toFamily`: the restriction.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open LanglandsTheory.Sections (toParts)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (n : ℕ)

/-- **The chains with roots of the points of the Grassmannian**, without the trivialisation. -/
def grassmannianRooted : (grassmannianGerbe k H X n).toBasedCategory ⥤ᵇ
    (localFibre hL (identity (heckeColour n))).toBasedCategory where
  obj a := ⟨a.obj.point, a.obj.operation_eq⟩
  map {a b} f := ⟨f.hom.hom, IsHomLift.of_fac' _ _ _ a.obj.operation_eq b.obj.operation_eq
    (f.hom.operation_eq.trans (by simp; exact (eqToHom_trans _ _).symm))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The chains with roots of the points of the local Hecke spaces. -/
theorem toHeckeSpace_toChains :
    RootedGrassmannianPoint.toHeckeSpace k H X n ≫ automorphicPoints.toChains k H X =
      Prestack.Hom.points (deRhamMap (grassmannianRooted hL n)) ≫
        fibreChains (exists_isHomLift_of_leftFibrations hL)
          (existsUnique_factor_of_leftFibrations hL) (identity (heckeColour n)) := by
  refine (pullback.lift_snd _ _ _).trans ?_
  have h := (ClassicalPrestack.isPullback_deRhamPoints (grassmannianRooted hL n)).w
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).symm
  rfl

variable [CharZero k]

/-- **The dg points of the Grassmannian** map to the parts through the chains with roots. -/
theorem grassmannianParts_eq : grassmannianParts k H X n =
    (Prestack.dgPointsMap (deRhamMap (grassmannianRooted hL n)) ≫
      (localSpaceIso hL (identity (heckeColour n))).hom) ≫
        toParts (localOperations k H X)
          (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) (0 : Fin 1) := by
  let f := deRhamMap (grassmannianRooted hL n)
  let r := Prestack.dgPointsMap f ≫ (localSpaceIso hL (identity (heckeColour n))).hom
  obtain ⟨q, hq⟩ := exists_toParts_lift (ω := localOperations k H X)
    (σ₀ := ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) (r := (0 : Fin 1))
    (q := grassmannianParts k H X n) (pullback.lift_fst _ _ _)
  refine hq.symm.trans (congrArg (· ≫ toParts (localOperations k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) (0 : Fin 1)) ?_)
  have h₁ : q ≫ pullback.snd _ _ = pullback.lift
      ((Prestack.dgPoints (grassmannianGerbe k H X n).deRham).ι ≫ fst _ _ ≫
        RootedGrassmannianPoint.toHeckeSpace k H X n)
      ((Prestack.dgPoints (grassmannianGerbe k H X n).deRham).ι ≫ snd _ _) _ :=
    (_ ≫= (pullback.lift_snd _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd _ _) hq).trans (pullback.lift_snd _ _ _)))
  have h₂ : (q ≫ pullback.snd _ _) ≫ pullback.snd _ _ = (r ≫ pullback.snd _ _) ≫ pullback.snd _ _ :=
    (congrArg (· ≫ pullback.snd _ _) h₁).trans ((pullback.lift_snd _ _ _).trans
      ((Prestack.dgPointsMap_algebra f).symm.trans ((_ ≫= (fibreSpaceIso_hom_base
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        (isPullback_localChains k H X) (leftFibrations_localPoints hL)
        (identity (heckeColour n))).symm).trans
          ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))))
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ h₂)
  refine (isPullback_localChains k H X).hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · have h : Prestack.dgPointsMap f ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫ Prestack.Hom.points f := by
      rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    refine (congrArg (· ≫ _) ((congrArg (· ≫ pullback.fst _ _) h₁).trans
      (pullback.lift_fst _ _ _))).trans ?_
    refine ((Category.assoc _ _ _).trans (_ ≫= (Category.assoc _ _ _).trans
      (_ ≫= toHeckeSpace_toChains hL n))).trans ?_
    refine Eq.trans ((reassoc_of% h) _).symm ?_
    refine (_ ≫= (fibreSpaceIso_hom_chains
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      (isPullback_localChains k H X) (leftFibrations_localPoints hL)
      (identity (heckeColour n))).symm).trans ?_
    rfl
  · have key (x : (Prestack.dgPoints (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) ⟶
        operationPoints (localOperations k H X) (identity (heckeColour n))) :
        (((x ≫ pullback.snd _ _) ≫ pullback.fst _ _) ≫ lift (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)) ≫ fst _ _ =
            SSet.const (nerveEquiv.symm (identity (heckeColour n))) := by
      simp only [Category.assoc, lift_fst]
      exact (x ≫= pullback.condition.symm).trans ((_ ≫= SSet.comp_const _ _).trans
        (SSet.comp_const _ _))
    exact (key q).trans (key r).symm
  · have key {x y : (Prestack.dgPoints (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) ⟶
        dgPointsOver (automorphicPoints.toAlgebras k H X)}
        (h : x ≫ pullback.snd _ _ = y ≫ pullback.snd _ _) :
        ((x ≫ pullback.fst _ _) ≫ lift (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)) ≫ snd _ _ =
            ((y ≫ pullback.fst _ _) ≫ lift (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X)) ≫ snd _ _ := by
      simp only [Category.assoc, lift_snd, pullback.condition]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))
    exact key h₂

variable {n} in
/-- The modules of the restriction to the Grassmannian. -/
theorem grassmannianRestriction_val
    {s : partPoints (localOperations k H X)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) _ s) :
    (grassmannianRestriction (k := k) (H := H) (X := X) ⟨_, s, hs⟩ rfl).1.1.1 =
      homVertexEquiv _ _ (grassmannianParts k H X n ≫ s) :=
  rfl

variable {n} {Z : ClassicalPrestack k}
  (Φ : (localFibre hL (identity (heckeColour n))).toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- **The restriction to the Grassmannian of a sheaf given by a crystal** is the pullback of the
crystal. -/
theorem grassmannianRestriction_toFamily
    {v : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))) _⦋0⦌}
    {N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : (valueAt _ _ _ _ (0 : Fin 1)).app _ v =
      (colourSections hL (Y := FactorisationOperad.single (heckeColour n)) (r := (0 : Fin 1))
        Φ).app _ N)
    {M : (localHeckeSheaves k H X) _⦋0⦌} (hM)
    (e : M = (toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))).app _ v) :
    grassmannianRestriction M hM = (dmodPullback ((grassmannianRooted hL n).comp Φ)).app _ N := by
  obtain ⟨hs, hM'⟩ : ∃ hs, M = (⟨_, sectionValue v, hs⟩ : (localHeckeSheaves k H X) _⦋0⦌) :=
    ⟨(congrArg (IsCorrespondenceSection _ _ _ _) (LanglandsSpectral.toFibre_app_vertex v)).mp
      ((toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
        _).app _ v).2.2,
      e.trans (congrArg (Sigma.mk _) (Subtype.ext (LanglandsSpectral.toFibre_app_vertex v)))⟩
  subst hM'
  refine HeckeAction.sheaf_ext (Eq.trans ?_ (HeckeAction.sectionMap_underlyingPullback _ _).symm)
  refine ((Equiv.symm_apply_eq _).2 (grassmannianRestriction_val hs)).trans ?_
  rw [grassmannianParts_eq hL n]
  have h₁ := (sectionValue_restriction (toParts (localOperations k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) (0 : Fin 1)) rfl
      v).symm.trans ((congrArg sectionValue hv).trans (sectionValue_colourSections hL Φ N))
  have h₂ : (localSpaceIso hL (identity (heckeColour n))).hom ≫ localMap hL Φ =
    Prestack.dgPointsMap (deRhamMap Φ) := fibreSpaceIso_hom_fibreMap _ _ Φ
  have h₃ := (congrArg Prestack.dgPointsMap (deRhamMap_comp (grassmannianRooted hL n) Φ)).trans
    (Prestack.dgPointsMap_comp _ _)
  refine (Category.assoc _ _ _).trans ((_ ≫= h₁).trans ?_)
  rw [h₃, ← h₂]
  simp only [Category.assoc]
  exact Category.assoc _ _ _

end SatakeTheory

end
