import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValuesOfColours
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Values of sheaves on local systems

In the spectral family the modules without labels are the quasi-coherent sheaves on local systems.
Sheaves on local systems on the formal neighbourhoods of tuples of points, as colours, act on them
by the tensor product of the restrictions to local systems with a tuple of points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.actsWithValues_sheaves`: the values of colours.
* `SatakeTheory.CoarseFunctor.actsWithValues_tupleSheaves`: crystals on tuples of points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (heckeObject heckeMap moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {s m : ℕ} {l : Fin s → Fin (m + 1)}
  {j : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
    fibre (plainProj (spectralFamily.proj X W)) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X W ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W) (nerveMap colours))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
  {M : (QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (plainProj (spectralFamily.proj X W)) (nerveMap relabel))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
    fromTupleSheaves X W (m + 1) ≫ (fibre _ _).ι)
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {T} (hT : (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} m))).IsTensorProduct T)
  {K : SSet.{u + 1}} {N : K ⟶ (QCoh (localSystems X W) : SSet.{u + 1})}
  {N' : K ⟶ (QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1})}

include hj hJ hM hT

/-- **Sheaves on local systems near tuples of points act on sheaves on local systems** by the tensor
product of the restrictions to local systems with a tuple of points. -/
theorem actsWithValues_sheaves
    {V : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    (hN' : N' = lift (V ≫ underlyingPullback (restrictToTuple X W (Labels m)))
      (N ≫ underlyingPullback (forgetTuple X W (Labels m))) ≫ T) :
    ActsWithValues (plainProj (spectralFamily.proj X W)) (representationFamily.proj X W)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W) (V ≫ J ≫ (fibre _ _).ι)
      (N ≫ j ≫ (fibre _ _).ι) (N' ≫ M ≫ (fibre _ _).ι) := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have hQ' : IsCoCartesianFibration (plainProj (spectralFamily.proj X W)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hQ
  have hcol := plainPart_colours (spectralFamily.keepColours_proj X W)
  obtain ⟨z, hz⟩ := exists_actsWithValues hQ' hR hcol (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_spectralFamily_keepColours X W))
    (fun P => exists_value_spectralFamily X W (PlainOperator.forgetColours.app P)
      (fun _ => rfl) Function.bijective_id hcol)
    (V ≫ J ≫ (fibre _ _).ι) (N ≫ j)
  refine (congrArg (ActsWithValues _ _ _ _ · _) (Category.assoc _ _ _)).mp
    (hz.of_equivalent hQ' ?_)
  have hv : (V ≫ J ≫ (fibre _ _).ι) ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm
      (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1})) :=
    congrArg (fun f => V ≫ J ≫ f) (fibre_ι_comp _ _)
  -- the values as objects over the module with labels
  obtain ⟨z, rfl⟩ : ∃ z' : K ⟶ (fibre (pullback.snd (plainProj (spectralFamily.proj X W))
      (nerveMap relabel)) (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) : SSet.{u + 1}),
      z' ≫ (fibre _ _).ι = z :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ (hz.comp_eq.trans hv)), Subcomplex.lift_ι _ _⟩
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1}))
    (v := nerveEquiv.symm (moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have := (hQ'.of_isPullback (IsPullback.of_hasPullback _ (nerveMap relabel.{u + 1}))).1
  rw [← Category.assoc]
  refine (areNaturallyEquivalent_of_comp_isIso e.isIso_hom ?_).comp_fibre_ι
  -- pairs of sheaves and modules
  have hid := identifiesFibre_spectralFamily X W
    (ModuleFibre.forgetColours (heckeObject m).points 0) rfl (fun _ => rfl) Function.bijective_id
  obtain ⟨x, hx⟩ := exists_isPair (spectralFamily.keepColours_proj X W) hQ hR.1 hid
    (V ≫ fromSpreadSheaves X W m) (N ≫ spectralFamily.fromSheaves X W)
  have h := ActsWithValues.carries_heckeMap (hc := spectralFamily.keepColours_proj X W) hz
    (y₀ := N ≫ spectralFamily.fromSheaves X W) (congrArg (N ≫ ·) hj.symm) hQ hR.1 hv hid
    (c := V ≫ fromSpreadSheaves X W m) (congrArg (V ≫ ·) hJ) hx (a := z ≫ e.hom)
    (congrArg (z ≫ ·) he)
  have h₄ : M ≫ e.hom = fromTupleSheaves X W (m + 1) :=
    (cancel_mono (fibre _ _).ι).1 ((congrArg (M ≫ ·) he).trans hM)
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT
    ((congrArg (AreNaturallyEquivalent · N') hN').mp (areNaturallyEquivalent_refl N'))
  have e₁ : underlyingPullback (restrictToTuple X W (Labels.{u} m)) =
      underlyingPullback (restrictToPoints X W (id : Fin (m + 1) → Fin (m + 1))) :=
    congrArg underlyingPullback ((Category.id_comp _).symm.trans
      (congrArg (· ≫ restrictToTuple X W (Labels.{u} m)) (tupleChange_id X W).symm))
  have e₂ : N ≫ underlyingPullback (forgetTuple X W (Labels.{u} m)) =
      (N ≫ underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))) ≫
        underlyingPullback (tupleChange X W (moduleLabelMap (heckeMap.{u + 1} m))) :=
    (congrArg (fun f => N ≫ underlyingPullback f) (tupleChange_forgetTuple X W _).symm).trans
      ((congrArg (N ≫ ·) (underlyingPullback_comp _ _)).trans (Category.assoc _ _ _).symm)
  rw [e₁, e₂] at ht
  have hx' : IsPair (spectralFamily.keepColours_proj X W)
      (ModuleFibre.forgetColours (heckeObject m).points 0) (V ≫ fromSpreadSheaves X W m)
      ((N ≫ underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))) ≫ fromTupleSheaves X W 0)
      x := by
    rwa [fromSheaves_eq, ← Category.assoc] at hx
  exact (congrArg (AreNaturallyEquivalent _) (congrArg (N' ≫ ·) h₄.symm)).mp
    (h.unique hQ (carries_heckeAction (f := heckeMap m) (e := id) rfl hx' ht))

/-- **Crystals on tuples of points act on sheaves on local systems by exterior products.** -/
theorem actsWithValues_tupleSheaves
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})}
    (hN' : N' = lift (V ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X _)))
      (N ≫ underlyingPullback (forgetTuple X W (Labels m))) ≫ T) :
    ActsWithValues (plainProj (spectralFamily.proj X W)) (representationFamily.proj X W)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W)
      (V ≫ underlyingPullback (spreadProj X W (Labels m)) ≫ J ≫ (fibre _ _).ι)
      (N ≫ j ≫ (fibre _ _).ι) (N' ≫ M ≫ (fibre _ _).ι) := by
  refine (congrArg (ActsWithValues _ _ _ · _ _) (Category.assoc _ _ _)).mp
    (actsWithValues_sheaves hj hJ hM hT (hN'.trans (congrArg (fun f => lift f _ ≫ T) ?_)))
  exact (congrArg (fun f => V ≫ underlyingPullback f) (restrictToTuple_comp_spreadProj X W _)).symm
    |>.trans ((congrArg (V ≫ ·) (underlyingPullback_comp _ _)).trans (Category.assoc _ _ _).symm)

end SatakeTheory.CoarseFunctor

end
