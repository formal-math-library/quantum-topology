import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.PathsAffine
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AnimatedExcision
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SliceRestrictions
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPathsAffine
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialRestriction
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledRepresentations
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.OperationPower

/-!
# Bundles on the neighbourhoods of tuples over one operation have affine paths

Let `W` be the classifying stack of an affine group.  Over a space of tuples of points of a curve
the maps to `W` out of the neighbourhoods of the tuples have affine paths.  So do the spaces on
which representations live over every operation.

## Main results

* `SatakeTheory.isAffineMorphism_ends_overPower`: over a space of tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry
open InfinityCat LanglandsStatement LanglandsSpectral
open SSet (leftFibrations leftHornInclusions VerticalPath)

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory

/-- An isomorphism of targets is one of mapping objects. -/
theorem isIso_postcomp {S : SSet.{u}} (N : Over S) {V V' : Over S} (e : V ≅ V') :
    IsIso (mappingFibration.postcomp N e.hom) :=
  ⟨mappingFibration.postcomp N e.inv, Over.OverMorphism.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun x => congrArg (MappingSimplex.mk x.base)
      ((Category.assoc _ _ _).trans ((congrArg (x.map ≫ ·) e.hom_inv_id).trans
        (Category.comp_id _))))), Over.OverMorphism.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun x => congrArg (MappingSimplex.mk x.base)
      ((Category.assoc _ _ _).trans ((congrArg (x.map ≫ ·) e.inv_hom_id).trans
        (Category.comp_id _)))))⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)

include hη

/-- **Bundles on the neighbourhoods of a space of tuples** have affine paths. -/
theorem isAffineMorphism_ends_overPower {ι : Type u} [Finite ι] [Nonempty ι] {Z : SSet.{u + 1}}
    {σ : Z ⟶ (tuplesDeRham X ι).points} {p : Z ⟶ animatedAlgebras k}
    (hσ : σ ≫ (tuplesDeRham X ι).proj = p) (hp : IsDiscreteLeftFibration p)
    {N : Over Z} {g : N.left ⟶ (incidenceDeRham X ι).left}
    (sq : IsPullback g N.hom (incidenceDeRham X ι).hom σ) :
    IsAffineMorphism (VerticalPath.ends (mappingFibration N
      ((Over.pullback p).obj W.obj)).hom) := by
  subst hσ
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  refine isAffineMorphism_ends_mappingFibration_of_cuts (π := animatedAlgebras.piZero k)
    (τ := σ ≫ (tuplesDeRham X ι).proj) (N := N) (V := W.obj)
    (hasLocalisations_piZero hT) (restricts_unitArrows_slice hT) (hasGluedAlgebras_piZero hT)
    hp hp.leftFibrations (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
      (isDiscreteLeftFibration_incidenceDeRham X ι).leftFibrations) W.property
    (restricts_unitArrows_of_isDerivedStack hT hη.2.1) (hasAffineDiagonal_of_isClassifyingStack hη)
    isAffineMorphism_partInclusion_nilArrows_animated
    (restricts_ι_of_isNilpotent_mul_animated fun _ _ hv _ hx a _ hP hPa _ hW hw =>
      isAffineMorphism_partInclusion_of_isStronglyInitial hv hx a hP hPa hW hw) fun t => ?_
  obtain ⟨n, r, c, hsum, hloc⟩ := exists_incidenceCuts (σ.app _ t)
  refine ⟨n, r, c, hsum, ?_⟩
  intro j t' e he K l _ x hx hxt
  have h := hloc j (σ.app _ t') (e.map σ) he K (l ≫ σ) x hx (congrArg (σ.app _) hxt) _
    (pullback.fst N.hom l ≫ g) (pullback.snd _ _)
    (IsPullback.paste_vert (IsPullback.of_hasPullback N.hom l).flip sq.flip).flip
  rw [Category.assoc] at h
  exact h

/-- The spaces over an operation with Hecke output have affine diagonal over the tuples. -/
theorem hasAffineDiagonal_toTuples_of_isHecke {ρ : FactorisationOperation.{u + 1}}
    (hρ : (FactorisationOperation.colour ρ).isHecke = true) :
    HasAffineDiagonal
      (pullback.snd (representationPoints X W).hom (operationPower.toTuples X ρ)) := by
  have := animatedAlgebras.quasicategory k
  let s := operationPower.toTuples X ρ
  let p := (operationPower X ρ).hom
  have hp : IsDiscreteLeftFibration p := isDiscreteLeftFibration_nerveElements _ _
  have := DerivedGeometry.quasicategory_of_leftFibrations hp.leftFibrations
  let g : (Over.map s).obj (operationPower.incidence X ρ) ⟶ operationIncidence X :=
    Over.homMk (U := (Over.map s).obj (operationPower.incidence X ρ))
      (operationPower.incidenceToIncidence X hρ) (operationPower.incidenceToIncidence_comm X hρ)
  let V := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj
  have hE := isEquivalenceOver_comap_atOperation (operationPower.isPullback_toTuples X ρ) (g := g)
    (operationPower.isPullback_incidenceToIncidence X hρ) W
  have hs : s ≫ operationTuples.toAlgebras X = p :=
    toAlgebras_atOperation (operationPower.isPullback_toTuples X ρ)
  have hends := isAffineMorphism_ends_overPower (X := X) hη (σ := operationPower.toPower X ρ)
    (p := s ≫ operationTuples.toAlgebras X) ((Over.w (elementsOverMap _ _)).trans hs.symm)
    (hs.symm ▸ hp) (operationPower.isPullback_incidenceToPower X ρ)
  let i := mappingFibration.postcomp (operationPower.incidence X ρ)
    ((Over.pullbackComp s (operationTuples.toAlgebras X)).app W.obj).hom
  have hi : IsIso i := isIso_postcomp _ _
  have hi' : IsIso (inv i).left := inferInstanceAs (IsIso ((Over.forget _).map (inv i)))
  have hR : leftFibrations (pullback.snd (representationPoints X W).hom s) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _
      (leftFibrations_representationPoints_hom X W)
  have hM : leftFibrations (mappingFibration (operationPower.incidence X ρ)
      ((Over.pullback (s ≫ operationTuples.toAlgebras X)).obj W.obj)).hom :=
    mappingFibration.leftFibrations_hom
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ W.property)
  have hM' : leftFibrations (mappingFibration (operationPower.incidence X ρ)
      ((Over.pullback s).obj V)).hom :=
    mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
      (P := leftHornInclusions.rlp) _ _
        (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ W.property))
  have : SSet.Quasicategory ((Over.pullback s).obj (representationPoints X W)).left :=
    DerivedGeometry.quasicategory_of_leftFibrations hR
  have := DerivedGeometry.quasicategory_of_leftFibrations hM
  have := DerivedGeometry.quasicategory_of_leftFibrations hM'
  exact HasAffineDiagonal.of_isEquivalence hR hM
    (e := (mappingFibration.comap s g V).left ≫ (inv i).left)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (inv i))).trans
      (Over.w (mappingFibration.comap s g V))))
    (hE.isEquivalence.comp (isEquivalence_of_isIso _))
    (hasAffineDiagonal_of_isAffineMorphism_ends hM hends)

omit hη [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Over an operation with base output the spaces are the tuples. -/
theorem mono_toTuples_of_isBase {ρ : FactorisationOperation.{u + 1}}
    (hρ : (FactorisationOperation.colour ρ).isHecke = false) :
    Mono (pullback.snd (representationPoints X W).hom (operationPower.toTuples X ρ)) := by
  refine ⟨fun {K} f g h => pullback.hom_ext ?_ h⟩
  let b := (f ≫ pullback.snd (representationPoints X W).hom (operationPower.toTuples X ρ)) ≫
    operationPower.toTuples X ρ
  have hb : ∀ f' : K ⟶ pullback (representationPoints X W).hom (operationPower.toTuples X ρ),
      f' ≫ pullback.snd _ _ = f ≫ pullback.snd _ _ →
        (f' ≫ pullback.fst _ _) ≫ (representationPoints X W).hom = b := fun f' hf' => by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf']
  refine congrArg CommaMorphism.left (eq_of_noSupport (b := b) (fun e t z h₀ h₁ => ?_)
    (Over.homMk (f ≫ pullback.fst _ _) (hb f rfl))
    (Over.homMk (g ≫ pullback.fst _ _) (hb g h.symm)))
  refine not_incidence_of_base X e z ?_ h₁
  rw [h₀]
  have h' : b ≫ operationTuples.toOperation X = SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toOperation_atOperation
      (operationPower.isPullback_toTuples X ρ))).trans (SSet.comp_const _ _))
  refine (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (FactorisationOperation.colour (c.obj 0)).isHecke)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) t)).trans hρ

/-- **The spaces over one operation have affine diagonal** over the tuples. -/
theorem hasAffineDiagonal_toTuples (ρ : FactorisationOperation.{u + 1}) :
    HasAffineDiagonal
      (pullback.snd (representationPoints X W).hom (operationPower.toTuples X ρ)) := by
  cases hρ : (FactorisationOperation.colour ρ).isHecke with
  | true => exact hasAffineDiagonal_toTuples_of_isHecke hη hρ
  | false =>
    have := mono_toTuples_of_isBase (X := X) (W := W) hρ
    have := animatedAlgebras.quasicategory k
    have : SSet.Quasicategory (operationPower X ρ).left :=
      DerivedGeometry.quasicategory_of_leftFibrations
        (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
    have hR : leftFibrations
        (pullback.snd (representationPoints X W).hom (operationPower.toTuples X ρ)) :=
      MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _
        (leftFibrations_representationPoints_hom X W)
    have := DerivedGeometry.quasicategory_of_leftFibrations (leftFibrations_diagonalObj hR)
    exact (hasAffineDiagonal_iff hR).2 (isAffineMorphism_of_iso (asIso (pullback.diagonal _)))

end SatakeTheory

end
