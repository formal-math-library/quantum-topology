import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ColourCrystals
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCrystals
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CurveClasses

/-!
# Crystals on tuples of points over a base colour

A map that is the identity on tuples takes a crystal on the tuples of points of a curve, as a
representation over a base colour, to a sheaf on the local Hecke spaces over this colour.  Its
crystal there is the pullback of the given one along the tuples of points of the chains, so at the
trivial chains it is the given one.

## Main definitions and results

* `SatakeTheory.tuplesDeRham_hom_ext`: tuples of points with the same entries are equal.
* `SatakeTheory.LocalHecke.labelTuple`: the tuple of points of a chain.
* `SatakeTheory.LocalHecke.sheafClass_trivialCrystal_crystalColour`: the crystal at the trivial
  chains.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory
open LanglandsStatement.FactorisationOperation (Label)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)

noncomputable section

namespace SatakeTheory

/-- Families of tuples of points are equal when their entries are. -/
theorem tuplesDeRham_hom_ext {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {J : Type u} [Nonempty J] {K : SSet.{u + 1}} {f g : K ⟶ (tuplesDeRham X J).points}
    (h : ∀ j, f ≫ Prestack.Hom.points (Tori.entryPoint X j) =
      g ≫ Prestack.Hom.points (Tori.entryPoint X j)) : f = g := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hp : f ≫ (tuplesDeRham X J).proj = g ≫ (tuplesDeRham X J).proj := by
    simpa using congrArg (· ≫ (LanglandsStatement.schemeDeRham X).proj) (h j₀)
  have hd : IsDiscreteLeftFibration (tuplesDeRham X J).proj :=
    isDiscreteLeftFibration_nerveElements _ _
  refine hd.hom_ext hp fun v => app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp _) v) (nerveEquiv.injective ?_)
  have key (j : J) : (NatTrans.mapElements (entryIncidence X j) ⋙ incidencePointFunctor X J).obj
      (nerveEquiv ((f ≫ pullback.snd _ _).app _ v)) =
        (NatTrans.mapElements (entryIncidence X j) ⋙ incidencePointFunctor X J).obj
          (nerveEquiv ((g ≫ pullback.snd _ _).app _ v)) := by
    have := congrArg (fun m => nerveEquiv ((m ≫ ModuleLabels.curvePoints X).app _ v)) (h j)
    simp only [Category.assoc, curvePoints_entryPoint] at this
    exact this
  change nerveEquiv ((f ≫ pullback.snd _ _).app _ v) = nerveEquiv ((g ≫ pullback.snd _ _).app _ v)
  generalize nerveEquiv ((f ≫ pullback.snd _ _).app _ v) = a at key
  generalize nerveEquiv ((g ≫ pullback.snd _ _).app _ v) = b at key
  obtain ⟨R, x⟩ := a
  obtain ⟨R', y⟩ := b
  obtain rfl : R = R' := congrArg Sigma.fst (key j₀)
  exact congrArg (Sigma.mk R) (ULift.ext _ _ (funext fun j =>
    eq_of_heq (Sigma.mk.inj (key j)).2))

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Points

variable [IsProper X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The tuple of points of the curve of a chain over an operation. -/
def labelTuple (σ : FactorisationOperation.{u + 1}) : (localFibre hL σ).toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Label σ))).toBasedCategory :=
  ClassicalPrestack.toFunctor
    (F := (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X (ULift.{u} (Label σ)))
    (fun a j => labelPoint hL j.down a) fun φ => funext fun j => labelPoint_map hL j.down φ

/-- The tuple of points of the curve under the points over a base colour. -/
def baseTuples (n : ℕ) :
    positionPrestack (leftFibrations_localPoints hL) (baseTuple.{u} n) (alone _) ⟶
      tuplesDeRham X (ULift.{u} (Fin (n + 1))) :=
  (chainsIso hL _).inv ≫ deRhamMap (labelTuple hL _) ≫ stackTuples X _

/-- Its entries are the points with the labels. -/
theorem baseTuples_entryPoint {n : ℕ} (i : Fin (n + 1)) :
    baseTuples hL n ≫ Tori.entryPoint X ⟨i⟩ = baseCurve hL i := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Tori.stackTuples_entryPoint X _)).trans ?_)))
  exact (LanglandsSpectral.deRhamMap_comp' _ _).symm

/-- The tuples of the points over a base colour. -/
theorem localTuples_eq (n : ℕ) : localTuples k H X n =
    toPositionPrestack (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _) ≫
      Prestack.dgPointsMap (baseTuples hL n) := by
  let P := toPositionPrestack (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _)
  refine dgPoints_hom_ext (tuplesDeRham_hom_ext fun i => ?_) ?_
  · have key {K : SSet.{u + 1}} {A B : Prestack k} (f : K ⟶ Prestack.dgPoints A) (g : A ⟶ B) :
        (f ≫ (Prestack.dgPoints A).ι ≫ fst _ _) ≫ Prestack.Hom.points g =
          (f ≫ Prestack.dgPointsMap g) ≫ (Prestack.dgPoints B).ι ≫ fst _ _ := by
      simp only [Category.assoc, Prestack.dgPointsMap_point]
    have e : localTuples k H X n ≫ Prestack.dgPointsMap (Tori.entryPoint X i) =
        (P ≫ Prestack.dgPointsMap (baseTuples hL n)) ≫ Prestack.dgPointsMap (Tori.entryPoint X i) :=
      (localTuples_entryPoint hL i.down).trans ((congrArg (P ≫ Prestack.dgPointsMap ·)
        (baseTuples_entryPoint hL i.down).symm).trans ((congrArg (P ≫ ·)
          (Prestack.dgPointsMap_comp _ _)).trans (Category.assoc _ _ _).symm))
    exact (key _ _).trans ((congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) e).trans
      (key _ _).symm)
  · refine (localTuples_algebra X n).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (P ≫ ·) (Prestack.dgPointsMap_algebra _)).trans ?_)))
    exact toPositionPrestack_base (leftFibrations_localPoints hL) (σ₀ := baseTuple n) (alone _)

/-- Crystals on tuples of points, as sections over a base colour. -/
theorem positionSections_localTuples [CharZero k] (n : ℕ) :
    positionSections (ω := Hecke.localOperations k H X) (β := localAlgebras k H X)
        (σ₀ := baseTuple n) (r := alone _) (moduleFamilyProj k) (localTuples k H X n)
          (localTuples_algebra X n) =
      Prestack.underlyingPullback (deRhamMap (labelTuple hL _) ≫ stackTuples X _) ≫
        crystalSections hL (oneColour.{u} n false) (0 : Fin 1) := by
  have h₁ := MarkedPair.whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (Prestack.whiskerLeft_underlyingPullback (baseTuples hL n))
    (positionSections_family (σ₀ := baseTuple n) (moduleFamilyProj k)
      (toPositionPrestack (σ₀ := baseTuple n) (leftFibrations_localPoints hL) (alone _))
      (toPositionPrestack_base (σ₀ := baseTuple n) (leftFibrations_localPoints hL) (alone _)))
  have h₂ := positionSections_family (σ₀ := baseTuple n) (r := alone _) (moduleFamilyProj k)
    (localTuples k H X n) (localTuples_algebra X n)
  refine (MarkedPair.sectionsAt_hom_ext (h₂.trans (Eq.trans ?_ h₁.symm))).trans ?_
  · exact congrArg (fun j => j ▷ _ ≫ MarkedPair.sectionFamily (moduleFamilyProj k) _ _)
      (localTuples_eq hL n)
  · exact (congrArg (· ≫ _) (Prestack.underlyingPullback_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (underlyingPullback_localPointsMap_ofPositionSheaf (Y := oneColour.{u} n false)
          (r := (0 : Fin 1)) hL)))

end Points

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

/-- The tuples of a base colour are all tuples of points. -/
def ofBaseTuples (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    (ofFunctor (colourTuples X (FactorisationColour.whole.{u + 1} n false))).toBasedCategory ⥤ᵇ
      (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory :=
  ofFunctorMap
    { app _ := ↾fun x i => x.1 i.down
      naturality _ _ _ := rfl }

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

/-- The tuples of points of the trivial chains over a base colour. -/
theorem trivialFibre_comp_labelTuple (n : ℕ) :
    (trivialFibre hL hH (colourIdentity (oneColour.{u} n false) (0 : Fin 1))).comp
      (labelTuple hL _) = ofBaseTuples X n := by
  let σ := colourIdentity (oneColour.{u} n false) (0 : Fin 1)
  refine ClassicalPrestack.ext_of_valueAt fun z => (ClassicalPrestack.valueAt_comp _ _ z).trans ?_
  have h (a : (localFibre hL σ).obj) : ClassicalPrestack.valueAt (labelTuple hL σ) a =
      fun j => labelPoint hL j.down a :=
    ClassicalPrestack.valueAt_toFunctor
      (F := (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X (ULift.{u} (Label σ)))
      (fun a j => labelPoint hL j.down a) (fun φ => funext fun j => labelPoint_map hL j.down φ) a
  refine congrArg _ ((h _).trans (funext fun j => ?_))
  exact congrArg z.2.1 (LanglandsStatement.FactorisationOperation.labelMap_id (ρ := σ) j.down)

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The image of a crystal on tuples of points**, at the trivial chains over a base colour, under
a map that is the identity on tuples. -/
theorem sheafClass_trivialCrystal_crystalColour (hS : IsIdentityOnTuples S) {n : ℕ}
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (oneColour.{u} n false)) :
        SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (S.app _ ((crystalColour X BG n).app _ M).1).1) :
    Prestack.sheafClass ((trivialCrystal hL hH (oneColour.{u} n false) (0 : Fin 1)).app _ x) =
      Prestack.pullbackClass (deRhamMap (ofBaseTuples X n) ≫ stackTuples X _)
        (Prestack.sheafClass M) := by
  obtain ⟨R, hR, hR'⟩ := exists_baseColourSections (k := k) (H := H) X n
  have e := areNaturallyEquivalent_toFibre_colourCrystal hL hH (oneColour.{u} n false)
    (hR'.trans (positionSections_localTuples hL n))
  have hx' : x = (R ≫ toFibre _ _ _ (ComposableArrows.mk₀ (oneColour.{u} n false))).app _ M := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) M
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋0⦌))
      ((crystalTuples X n).app _ M)
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (crystalColour_ι X BG n) (op ⦋0⦌)) M
    exact Subtype.ext (hx.trans ((congrArg (fun z => (S.app _ z).1) h₃).trans (h₂.trans h₁.symm)))
  subst hx'
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  refine (Prestack.pullbackClass_sheafClass _ _).symm.trans ((congrArg _
    ((sheafClass_app_eq e M).trans (Prestack.pullbackClass_sheafClass _ M).symm)).trans ?_)
  refine (Prestack.pullbackClass_pullbackClass _ _ _).trans
    (congrArg (fun g => Prestack.pullbackClass g (Prestack.sheafClass M)) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ stackTuples X _)
    ((LanglandsSpectral.deRhamMap_comp' _ _).symm.trans
      (congrArg deRhamMap (trivialFibre_comp_labelTuple hL hH n))))

end LocalHecke

end SatakeTheory

end
