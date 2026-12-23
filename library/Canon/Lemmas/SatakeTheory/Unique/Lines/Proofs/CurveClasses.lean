import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Pairs
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StructureSheaves
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryPoint
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.GraphTuples
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.LineClasses

/-!
# The classes of crystals on the curve as half-twisted sheaves

A map that is the identity on tuples takes a crystal on the curve, as a representation over the base
colour with one label, to a half-twisted sheaf; its class is that of the pullback of the crystal to
the local Hecke space.

## Main results

* `SatakeTheory.LocalHecke.localTuples_entryPoint`: the points of the curve at the labels of a base
  colour are the entries of its tuple.
* `SatakeTheory.LocalHecke.crystalClass_crystalColour`: the class of the image of a crystal.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap Label)

noncomputable section

namespace SatakeTheory

section Curve

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The entry of a tuple of points, over algebras. -/
theorem curvePoints_entryPoint {J : Type u} (j : J) :
    Prestack.Hom.points (Tori.entryPoint X j) ≫ ModuleLabels.curvePoints X = pullback.snd _ _ ≫
      nerveMap (NatTrans.mapElements (entryIncidence X j) ⋙ incidencePointFunctor X J) := by
  refine (Category.assoc _ _ _).trans ((congrArg (entrySection X j ≫ ·)
    (incidencePoint_curvePoints X J)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (incidencePointFunctor X J))
    (pullback.lift_snd _ _ _)).trans ?_)
  exact Category.assoc _ _ _

variable {X}

/-- Maps to the de Rham prestack of the curve with the same animated algebras and the same points at
vertices are equal. -/
theorem schemeDeRham_hom_ext {K : SSet.{u + 1}}
    {f g : K ⟶ (LanglandsStatement.schemeDeRham X).points}
    (h : f ≫ (LanglandsStatement.schemeDeRham X).proj =
      g ≫ (LanglandsStatement.schemeDeRham X).proj)
    (h₀ : ∀ v : K _⦋0⦌, nerveEquiv ((f ≫ ModuleLabels.curvePoints X).app _ v) =
      nerveEquiv ((g ≫ ModuleLabels.curvePoints X).app _ v)) : f = g := by
  ext d v
  induction d using Opposite.rec with | op d =>
  induction d using SimplexCategory.rec with | _ n =>
  have key : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v := fun v => by
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v
    exact Subtype.ext (Prod.ext (nerveEquiv.injective (h₀ v)) hv)
  refine (RanTuples.isDiscreteLeftFibration_schemeDeRham X).eq_of_app_eq
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) v) ?_
  exact (vertexOf_app f v 0).trans ((key _).trans (vertexOf_app g v 0).symm)

/-- The entry of a tuple over a colour with one cluster. -/
theorem entry_eq_of_oneColour {b : Bool} {n : ℕ} (i : Fin (n + 1))
    {ρ : FactorisationOperation.{u + 1}} (hρ : ρ = oneOperation n b) {R : CommAlgCat.{u} k}
    {x : OperationTuple X (ρ, R)} {e : (tupleFunctor X (ULift.{u} (Fin (n + 1)))).Elements}
    (h : (oneColourTupleFunctor X n b).obj e = ⟨(ρ, R), ⟨x⟩⟩) :
    (⟨e.1, e.2.down ⟨i⟩⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) =
      ⟨R, x.1 (labelMap (eqToHom hρ) i)⟩ := by
  subst hρ
  obtain ⟨R', y⟩ := e
  obtain rfl : R' = R := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) h
  refine congrArg (Sigma.mk R') ((congrFun (congrArg (fun z => z.down.1)
    (eq_of_heq (Sigma.mk.inj h).2)) i).trans (congrArg x.1 ?_))
  exact (FactorisationOperation.labelMap_id (ρ := oneOperation n b) i).symm

end Curve

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Points

variable [IsProper X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The point of the curve with a label of a chain over an operation. -/
theorem exists_toCurve_eq {σ : FactorisationOperation.{u + 1}} (i : Label σ)
    (x : (operationPrestack _ _ (leftFibrations_localPoints hL) σ).points _⦋0⦌) :
    ∃ (c : RootedChainPoint.{u} k H X) (h : c.chain.operation = σ),
      nerveEquiv ((pullback.snd _ _ ≫ automorphicPoints.toChains k H X).app _ x) = c ∧
      nerveEquiv ((ModuleLabels.curvePoints X).app _
          ((Prestack.Hom.points (toCurve hL i)).app _ x)) =
        ⟨c.chain.algebra, c.chain.points (labelMap (eqToHom h) i)⟩ := by
  let w := (Prestack.Hom.points (chainsIso hL σ).inv).app _ x
  let a : (localFibre hL σ).obj := nerveEquiv w.1.1
  have hw : (Prestack.Hom.points (chainsIso hL σ).hom).app _ w = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points
      (chainsIso hL σ).inv_hom_id) _) x
  refine ⟨a.1, a.2, ?_, rfl⟩
  exact (congrArg (fun x => nerveEquiv ((pullback.snd _ _ ≫
    automorphicPoints.toChains k H X).app _ x)) hw.symm).trans (congrArg nerveEquiv
      (ConcreteCategory.congr_hom (NatTrans.congr_app (operationFibreIso_hom_chains
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        (isPullback_localChains k H X) (leftFibrations_localPoints hL) σ) _) w))

variable {n : ℕ}

/-- The tuple of a base colour. -/
@[reducible] def baseTuple (n : ℕ) : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (oneColour.{u} n false)

/-- The points of the curve at the labels of a base colour, on the points over this colour. -/
@[reducible] def baseCurve (i : Fin (n + 1)) : positionPrestack (leftFibrations_localPoints hL)
    (baseTuple.{u} n) (alone _) ⟶ LanglandsStatement.schemeDeRham X :=
  toCurve hL i

/-- **The points of the curve at the labels of a base colour** are the entries of its tuple. -/
theorem localTuples_entryPoint (i : Fin (n + 1)) :
    localTuples k H X n ≫ Prestack.dgPointsMap (Tori.entryPoint X ⟨i⟩) =
      toPositionPrestack (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _) ≫
        Prestack.dgPointsMap (baseCurve hL i) := by
  have hp : toPositionPrestack (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _) ≫
      (Prestack.dgPoints _).ι ≫ fst _ _ = operationDGPointsForget _ _ _ :=
    (Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_forget _ _).symm
  have halg : (localTuples k H X n ≫ Prestack.dgPointsMap (Tori.entryPoint X ⟨i⟩)) ≫
      Prestack.dgPoints.algebra _ = (toPositionPrestack (leftFibrations_localPoints hL)
        (σ₀ := baseTuple n) (alone _) ≫ Prestack.dgPointsMap (baseCurve hL i)) ≫
          Prestack.dgPoints.algebra _ := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
      (localTuples_algebra X n))).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Prestack.dgPointsMap_algebra _)).trans ?_))
    exact toPositionPrestack_base (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _)
  refine dgPoints_hom_ext (schemeDeRham_hom_ext ?_ fun v => ?_) halg
  · have hw := (Prestack.isPullback_dgPoints (LanglandsStatement.schemeDeRham X)).w
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans ?_)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hw)).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toAnimated k) halg).trans (Category.assoc _ _ _))
  · let t := localTuples k H X n ≫ (Prestack.dgPoints _).ι ≫ fst _ _
    let F := operationDGPointsForget (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (Sections.positionOperation (baseTuple n) (alone _))
    obtain ⟨c, h, hFc, hc⟩ := exists_toCurve_eq hL i (F.app _ v)
    have h₁ : ((localTuples k H X n ≫ Prestack.dgPointsMap (Tori.entryPoint X ⟨i⟩)) ≫
        (Prestack.dgPoints _).ι ≫ fst _ _) ≫ ModuleLabels.curvePoints X =
          (t ≫ pullback.snd _ _) ≫ nerveMap (NatTrans.mapElements (entryIncidence X ⟨i⟩) ⋙
            incidencePointFunctor X _) := by
      refine Eq.trans (b := (t ≫ Prestack.Hom.points (Tori.entryPoint X ⟨i⟩)) ≫
        ModuleLabels.curvePoints X) (congrArg (· ≫ ModuleLabels.curvePoints X)
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_point _)).trans
            (Category.assoc _ _ _).symm))) ?_
      refine (Category.assoc t _ _).trans ((congrArg (t ≫ ·)
        (curvePoints_entryPoint X (⟨i⟩ : ULift.{u} (Fin (n + 1))))).trans ?_)
      exact (Category.assoc _ _ _).symm
    have h₂ : (toPositionPrestack (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _) ≫
        Prestack.dgPointsMap (baseCurve hL i)) ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
          F ≫ Prestack.Hom.points (toCurve hL i) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_point _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)))
    have h₃ : (t ≫ pullback.snd _ _) ≫ nerveMap (oneColourTupleFunctor X n false) =
        (F ≫ pullback.snd _ _ ≫ automorphicPoints.toChains k H X) ≫
          nerveMap (RootedChainPoint.toChain k H X ⋙ ChainPoint.toTuples X (hopfGroup k H)) := by
      have e := congrArg (· ≫ pullback.snd _ _) (localTuples_points (k := k) (H := H) X n)
      refine Eq.trans ?_ (e.trans ?_)
      · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (t ≫ ·) ?_)
          (Category.assoc _ _ _).symm)
        exact (pullback.lift_snd _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact congrArg (· ≫ automorphicPoints.toChains k H X)
          (operationDGPointsForget_snd _).symm
    refine (congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) v)).trans
      (Eq.trans ?_ (hc.symm.trans (congrArg (fun f => nerveEquiv ((f ≫
        ModuleLabels.curvePoints X).app _ v)) h₂.symm)))
    subst hFc
    exact entry_eq_of_oneColour i h (congrArg nerveEquiv
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌)) v))

/-- The class of the sheaf on the points over a base colour of a crystal on its tuples. -/
theorem sheafClass_baseSections [CharZero k]
    {R : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
      vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
        (baseTuple n)}
    (hR : R ≫ valueAt _ _ _ (baseTuple n) (alone _) =
      positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
        (σ₀ := baseTuple n) (r := alone _) (moduleFamilyProj k) (localTuples k H X n)
          (localTuples_algebra X n))
    {M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌}
    {i : Fin (n + 1)} {l : Prestack.SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hM : Prestack.sheafClass M = Prestack.pullbackClass (Tori.entryPoint X ⟨i⟩) l) :
    Prestack.sheafClass ((positionSheaf (leftFibrations_localPoints hL) (baseTuple n)
      (alone _)).app _ (R.app _ M)) = Prestack.pullbackClass (baseCurve hL i) l := by
  obtain ⟨E, rfl⟩ := Prestack.exists_sheafClass_eq l
  refine (sheafClass_eq_of_sectionMap ?_).trans (Prestack.pullbackClass_sheafClass _ E).symm
  let P := toPositionPrestack (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _)
  have h₁ : P ≫ Prestack.sectionMap _ ((positionSheaf (leftFibrations_localPoints hL)
      (baseTuple n) (alone _)).app _ (R.app _ M)) =
        localTuples k H X n ≫ Prestack.sectionMap _ M := by
    have e := congrArg LanglandsTheory.sectionValue (ConcreteCategory.congr_hom
      (NatTrans.congr_app hR (op ⦋0⦌)) M)
    refine (toPositionPrestack_sectionMap _ _ _).trans
      ((LanglandsTheory.sectionValue_restriction _ rfl (R.app _ M)).symm.trans (e.trans ?_))
    exact (sectionValue_positionSections _ _ M).trans
      (congrArg (localTuples k H X n ≫ ·) (Prestack.sectionMap_eq_qcohFamily M).symm)
  have h₂ : P ≫ Prestack.sectionMap _ ((Prestack.underlyingPullback (baseCurve hL i)).app _ E) =
      localTuples k H X n ≫ Prestack.sectionMap _
        ((Prestack.underlyingPullback (Tori.entryPoint X ⟨i⟩)).app _ E) := by
    rw [sectionMap_pullback, sectionMap_pullback]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.sectionMap _ E)
      (localTuples_entryPoint hL i)).symm.trans (Category.assoc _ _ _))
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left (localTuples k H X n)
    (areNaturallyEquivalentOver_sectionMap (hM.trans (Prestack.pullbackClass_sheafClass _ E)))
  rw [← h₁, ← h₂] at e
  have e' := CatTransfer.areNaturallyEquivalentOver_comp_left (inv P) e
  rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at e'

end Points

open SSet.Truncated (HomotopyCategory)

variable [CharZero k] [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]

/-- **The class of the image of a crystal on the curve** under a map that is the identity on
tuples. -/
theorem crystalClass_crystalColour {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsIdentityOnTuples S)
    {M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌}
    {l : Prestack.SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hM : Prestack.sheafClass M = Prestack.pullbackClass (Tori.entryPoint X ⟨0⟩) l)
    (hy : (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1}))
        (S.app _ ((crystalColour X BG 0).app _ M).1)) =
      FactorisationOperad.single (FactorisationColour.whole 0 false)) :
    crystalClass hL hy (alone _) = Prestack.pullbackClass (kindCurve hL false) l := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _
    (leftFibrations_dgLift (leftFibrations_localPoints hL)) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have hP : IsClosedUnderEquivalences (halfTwistedObjects k H X) :=
    isClosedUnderEquivalences_isHalfTwisted
  have : Quasicategory (sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀
      (FactorisationOperad.single (FactorisationColour.whole.{u + 1} 0 false))) : SSet.{u + 1}) :=
    (isEquivalence_toFullFibre hP _ hp).1
  obtain ⟨R, hR, hR'⟩ := exists_baseColourSections (k := k) (H := H) X 0
  let w : (sectionsInto (halfTwistedObjects k H X) (baseTuple 0) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨R.app _ M, (vertex_mem_fullSubcomplex_iff _).2 (isHalfTwisted_of_forall_base _ fun _ => rfl)⟩
  let t := (toFullFibre (halfTwistedObjects k H X) (baseTuple 0)).app _ w
  have ht : t.1 = S.app _ ((crystalColour X BG 0).app _ M).1 := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) M
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋0⦌))
      ((crystalTuples X 0).app _ M)
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (crystalColour_ι X BG 0) (op ⦋0⦌)) M
    exact Subtype.ext (h₁.trans (h₂.symm.trans (congrArg (fun z => (S.app _ z).1) h₃.symm)))
  have key : ∀ z, t.1 = z → ∀ hz : (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})) z) =
        FactorisationOperad.single (FactorisationColour.whole 0 false),
      crystalClass hL hz (alone _) = Prestack.pullbackClass (kindCurve hL false) l := by
    rintro _ rfl hz
    refine (objectClass_mk (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
      hP (v := t) hz (alone _)).trans ?_
    exact (sheafClass_app_eq (isPositionSheaf_fibreSheaf (leftFibrations_localPoints hL) hP
      (alone _)) w).trans (sheafClass_baseSections hL hR' hM)
  exact key _ ht hy

end LocalHecke

end SatakeTheory

end
