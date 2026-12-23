import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpectralLabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RestrictValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.NewLabels
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.DiagonalEdges
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Modules that are sheaves on local systems with tuples

Let the modules of a family over the operators of Hecke actions be the sheaves on local systems with
tuples of points, compatibly with maps of labels.  Then its modules without labels are the sheaves
on local systems, and their pullback to new labels is the pullback of sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.Tori.carries_fromTupleSheaves`: the spectral family is such a family.
* `SatakeTheory.Tori.exists_moduleSheaves`: modules without labels.
* `SatakeTheory.Tori.exists_relabelled_moduleSheaves`: their pullback to new labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

variable (X W) in
/-- **Sheaves on local systems with tuples are pulled back along maps of labels** in the spectral
family. -/
theorem carries_fromTupleSheaves {m n : ℕ}
    (f : HeckeActionOperad.moduleObject.{u + 1} m ⟶ HeckeActionOperad.moduleObject n) :
    Carries (spectralFamily.proj X W) f (fromTupleSheaves X W m) (underlyingPullback
      (tupleChange X W fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫
        fromTupleSheaves X W n) := by
  have h := carries_labelPullback (X := X) (W := W) (f := f) (M := 𝟙 _)
    (areNaturallyEquivalent_refl _)
  rwa [Category.id_comp, Category.id_comp] at h

variable {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))} (hD : ∀ n, IsEquivalence (D n))

include hD

/-- **Modules without labels are the sheaves on local systems.** -/
theorem exists_moduleSheaves :
    ∃ i : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
        fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0)), IsEquivalence i ∧
      i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
        (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  have h₀ : IsEquivalence (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))) :=
    (isEquivalence_fromTupleSheaves X W 0).of_comp_right
      (fromSheaves_eq X W ▸ LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X W)
  have := (hD 0).2.1
  exact ⟨_, (h₀.comp (hD 0)).comp (isEquivalence_of_isIso e.inv), (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Iso.inv_comp_eq e).2 he.symm))⟩

/-- **The pullback of modules to new labels** is the pullback of sheaves to local systems with a
tuple of points. -/
theorem exists_relabelled_moduleSheaves (hQ : IsCoCartesianFibration Q)
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback (tupleChange X W fun i : ULift.{u} (Fin m) =>
        ULift.up (f.label i.down)) ≫ D n)) {R : SSet.{u + 1}}
    {r : R ⟶ nerve FactorisationOperad.{u + 1}} {col : plainPart Q ⟶ R}
    (Y : ColourEmbedding (plainProj Q) r col)
    {i : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
      fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι)
    (b : NewLabels.{u + 1} 0) :
    ∃ M : (QCoh (localSystemsWithTuples X W (Labels b.card)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, b.card, b.label⟩), IsEquivalence M ∧
      M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (b.card + 1) ≫ (fibre _ _).ι ∧
      AreNaturallyEquivalent (i ≫ SectionFamily.pairValue ((NewLabels.toFibre _).app _
          (nerveEquiv.symm b)) Y.restrict Y.restrict_comp)
        (underlyingPullback (forgetTuple X W (Labels b.card)) ≫ M) := by
  obtain ⟨M, hM, hMD⟩ := exists_relabelled ⟨PlainOperator.moduleObject 0, b.card, b.label⟩
    (hD (b.card + 1))
  refine ⟨M, hM, hMD, Y.areNaturallyEquivalent_pairValue
    (T := ⟨PlainOperator.moduleObject 0, b.card, b.label⟩) hQ rfl hi
    (b' := underlyingPullback (forgetTuple X W (Labels b.card)) ≫ D (b.card + 1)) ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMD).trans (Category.assoc _ _ _).symm)
  · have h := (hDc (PlainOperator.toHecke.map (LabelledOperator.toRelabel.app
      ⟨PlainOperator.moduleObject 0, b.card, b.label⟩))).precomp
        (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))))
    refine (congrArg (Carries Q _ _) ?_).mp h
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D (b.card + 1))
      ((Prestack.underlyingPullback_comp _ _).symm.trans
        (congrArg underlyingPullback (tupleChange_forgetTuple X W _))))

end SatakeTheory.Tori

end
