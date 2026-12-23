import Canon.Lemmas.DerivedGeometry.IndProper.CoverSheaves
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ColourObjects
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FunctorOnMaps
import Canon.Lemmas.SatakeTheory.Existence.Representations.ValueFunctor

/-!
# The sheaves over one label of representations, with their maps

Let the points over one label of spaces over the operations have a value in `W`.  The sheaf over one
label that a representation gives on these spaces is its sheaf on `W`, pulled back along the value,
and likewise for maps of representations.

## Main definitions and results

* `SatakeTheory.operationValue`: the value of the points over an operation.
* `SatakeTheory.nonempty_toFiber_valueFunctor`: the functor on maps.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Value

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {T : SSet.{u + 1}} {ω : T ⟶ nerve (Operation π)} {a : T ⟶ animatedAlgebras k}
  (hT : leftFibrations (lift ω a)) {V : T.Subcomplex} {W : Prestack k}
  {v : (V : SSet.{u + 1}) ⟶ W.points} (hv : v ≫ W.proj = V.ι ≫ a) {ρ : Operation π}
  (hρ : Subcomplex.range (pullback.snd _ _ : operationPoints ω ρ ⟶ T) ≤ V)

/-- **The value of the points over an operation**, if all of them are in a part that maps to
`W`. -/
def operationValue : operationPrestack ω a hT ρ ⟶ W :=
  ObjectProperty.homMk (Over.homMk (Subcomplex.lift _ hρ ≫ v) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv).trans ?_)
    exact Subcomplex.lift_ι_assoc _ hρ a))

/-- The value at a dg point is that of the part. -/
theorem dgPointsMap_operationValue {K : SSet.{u + 1}}
    (x : K ⟶ operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ)
    (y : K ⟶ (dgPart a V : SSet.{u + 1})) (h : y ≫ (dgPart a V).ι = x ≫ pullback.snd _ _) :
    (x ≫ (operationDGPointsIso hT ρ).inv) ≫ Prestack.dgPointsMap (operationValue hT hv hρ) =
      y ≫ dgValue v hv := by
  have hd : Prestack.dgPointsMap (operationValue hT hv hρ) ≫ (Prestack.dgPoints W).ι =
      (Prestack.dgPoints _).ι ≫ (Subcomplex.lift _ hρ ≫ v) ▷ _ :=
    Subcomplex.lift_ι _ _
  have hi := (Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_forget hT ρ).symm
  have hb := (Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hT ρ).symm
  have hl : (x ≫ operationDGPointsForget ω a ρ) ≫ Subcomplex.lift _ hρ =
      y ≫ Subcomplex.fromPreimage _ _ := by
    refine (cancel_mono V.ι).1 ?_
    rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, operationDGPointsForget_snd,
      ← Category.assoc, ← h]
    rfl
  refine (cancel_mono (Prestack.dgPoints W).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [dgValue, Category.assoc y, Subcomplex.lift_ι, Category.assoc y, lift_fst, ← reassoc_of% hl,
      Category.assoc _ _ (Prestack.dgPoints W).ι, hd, ← hi]
    simp only [Category.assoc]
    rfl
  · refine Eq.trans ?_ (Eq.trans (congrArg (· ≫ pullback.snd _ _) h.symm) ?_)
    · refine (congrArg (x ≫ _ ≫ ·)
        (Prestack.dgPointsMap_algebra (operationValue hT hv hρ))).trans ?_
      exact (congrArg (x ≫ ·) hb).trans (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (dgValue_algebra v hv)).symm.trans
        (Category.assoc _ _ _).symm)

end Value

section Functor

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [Bialgebra k H]
  {T : SSet.{u + 1}} {ω : T ⟶ nerve FactorisationOperation.{u + 1}} {a : T ⟶ animatedAlgebras k}
  {V : T.Subcomplex} {W : Prestack k} {v : (V : SSet.{u + 1}) ⟶ W.points}
  (hv : v ≫ W.proj = V.ι ≫ a)
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hpart : HasPartitionExtensions (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj W))
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto (pullback.fst a (toAnimated k) ≫ ω) (dgPart a V)).obj (op ⦋n⦌))
  {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)
  (hW : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
  [Quasicategory (sheafFamily ω a)] (ht : HasTuples (indexFunctor (sheafFamily.proj ω a)))
  (hT : leftFibrations (lift ω a))
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card} (hi : ∀ s, s = i)
  (hρ : Subcomplex.range (pullback.snd _ _ : operationPoints ω (Operation.identity (steps 1) i) ⟶
    T) ≤ V)

/-- **The functor of representations on maps**: the sheaf on `W` is pulled back along the value of
the points over the label. -/
theorem nonempty_toFiber_valueFunctor :
    Nonempty ((valueFunctor hv hp hpart hq hV hg hW hO ht).toFiber ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg.1)) ⋙
        mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback
          (operationValue hT hv hρ))) ⋙ colourFiber hT hi) := by
  have : Quasicategory (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
    inferInstanceAs (Quasicategory (sheafFamily ω a))
  have hσ := hV (σ := wholeVertex 0) fun _ _ => rfl
  obtain ⟨R, hR⟩ := LanglandsTheory.LevelFibre.exists_restrictToTuple hi
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) (operationDGPointsIso hT (Operation.identity (steps 1) i)).inv
    ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hT _).symm)
  have hR' : partPoints _ (constantChain (wholeVertex 0) 0) ◁
      (Prestack.underlyingPullback (operationValue hT hv hρ) ≫ R) ≫
        vertexFamily _ _ _ (wholeVertex 0) = (partPoints.toPart hσ ≫ dgValue v hv) ▷ _ ≫
          MarkedPair.sectionFamily (moduleFamilyProj k)
            (Prestack.dgPoints.algebra W ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) := by
    refine ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hR))).trans ?_
    refine (whisker_exchange_assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Prestack.whiskerLeft_underlyingPullback_family _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) ?_)
    exact dgPointsMap_operationValue hT hv hρ _ _
      ((partPoints.toPart_ι hσ).trans (pullback.lift_snd _ _ _).symm)
  obtain ⟨e⟩ := nonempty_toFiber_iso hV (dgValue v hv) hp hq (dgValue_algebra v hv) hg
    (isCoCartesianEdge_evaluatedFamily _ _ hp _ _ _ hW hO hpart) ht.hasStepTuples hR'
  have h : (Prestack.underlyingPullback (operationValue hT hv hρ) ≫ R) ≫
      toFibre _ _ _ (wholeVertex 0) =
        Prestack.underlyingPullback (operationValue hT hv hρ) ≫ colourObjects hT hi :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (LanglandsTheory.LevelFibre.restrictToTuple_toFibre hi _ _ _ _ _ _ hR))
  have h' := (congrArg (fun f => mapHomotopyCategory ((truncation 2).map f)) h).trans
    (mapHomotopyCategory_comp _ _)
  exact ⟨e ≪≫ Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (eqToIso h') _ ≪≫ Functor.associator _ _ _))⟩

end Functor

end SatakeTheory
