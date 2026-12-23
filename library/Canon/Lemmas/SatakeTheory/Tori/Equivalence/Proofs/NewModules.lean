import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.Detection
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves

/-!
# Sheaves on local systems with new labels

Let the modules of a family over the operators of Hecke actions be the sheaves on local systems with
tuples of points, compatibly with maps of labels.  The pullback of modules without labels to new
labels is the pullback of sheaves to local systems with a tuple of points.

## Main results

* `SatakeTheory.Tori.exists_newModuleSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}

/-- **The pullback of modules without labels to new labels** is the pullback of sheaves to local
systems with a tuple of points. -/
theorem exists_newModuleSheaves (hD : ∀ n, IsEquivalence (D n)) (hQ : IsCoCartesianFibration Q)
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback (tupleChange X W fun i : ULift.{u} (Fin m) =>
        ULift.up (f.label i.down)) ≫ D n)) {R : SSet.{u + 1}}
    {r : R ⟶ nerve FactorisationOperad.{u + 1}} {col : plainPart Q ⟶ R}
    (Y : ColourEmbedding (plainProj Q) r col)
    {i : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
      fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι) (m : ℕ) :
    ∃ M : (QCoh (localSystemsWithTuples X W (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
          ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels m)), IsEquivalence M ∧
      M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι ∧
      AreNaturallyEquivalent
        (i ≫ SectionFamily.pairValue (newLabels m) Y.restrict Y.restrict_comp)
        (underlyingPullback (forgetTuple X W (Labels m)) ≫ M) :=
  exists_relabelled_moduleSheaves hD hQ hDc Y hi ⟨m, Fin.elim0⟩

end SatakeTheory.Tori

end
