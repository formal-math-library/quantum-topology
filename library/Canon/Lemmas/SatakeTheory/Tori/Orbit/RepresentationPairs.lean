import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Exists
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Positions.ComplementaryPositions

/-!
# Representations over colours beside a further one

Representations over a tuple of colours with a further Hecke colour are pairs of one over the tuple
and one over the further colour, by transport along the operators that forget the other ones.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.exists_isEquivalence_lift_representations`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Representations over colours beside a further one are pairs.** -/
theorem exists_isEquivalence_lift_representations (Y : LabelledOperator.{u + 1}) :
    ∃ (T : (fibre (representationFamily.proj X W)
            (nerveEquiv.symm (LabelledOperator.colours.obj Y)) : SSet.{u + 1}) ⟶
          fibre (representationFamily.proj X W) (nerveEquiv.symm Y.operator.points))
      (T' : (fibre (representationFamily.proj X W)
            (nerveEquiv.symm (LabelledOperator.colours.obj Y)) : SSet.{u + 1}) ⟶
          fibre (representationFamily.proj X W)
            (nerveEquiv.symm (LabelledOperator.colours.obj Y.moduleAlone))),
      IsAssociatedFunctor (representationFamily.proj X W)
          (nerve.edgeMk (forgetFirst Y.operator.points Y.card)) T ∧
        IsAssociatedFunctor (representationFamily.proj X W)
          (nerve.edgeMk (LabelledOperator.colours.map Y.toModuleAlone)) T' ∧
            IsEquivalence (lift T T') := by
  have hq := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (nerve.edgeMk (forgetFirst Y.operator.points Y.card))
  obtain ⟨T', hT'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (nerve.edgeMk (LabelledOperator.colours.map Y.toModuleAlone))
  refine ⟨T, T', hT, hT', isEquivalence_lift_transport (π := FactorisationOperad.toFinPtd) ?_ ?_ ?_
    (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (liftsAlongParts_representationPoints X W _ ?_) (liftsAlongParts_representationPoints X W _ ?_)
    hm.1 (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm) hq hT hT'⟩
  · refine fun s => ⟨Fin.succ s, rfl, fun a => ?_⟩
    induction a using Fin.cases with
    | zero => exact fun h => nomatch h
    | succ a => exact fun h => congrArg Fin.succ (Option.some_injective _ h)
  · refine fun s => ⟨(0 : Fin (Y.operator.points.index.card + 1)),
      congrArg some (Subsingleton.elim (α := Fin 1) _ _), fun a => ?_⟩
    induction a using Fin.cases with
    | zero => exact fun _ => rfl
    | succ a => exact fun h => nomatch h
  · intro a
    induction a using Fin.cases with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ a => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · intro a b h
    induction a using Fin.cases with
    | zero => exact nomatch h
    | succ a =>
      obtain rfl : a = b := Option.some_injective _ h
      exact ⟨Function.bijective_id, fun _ _ h => h, fun h => h⟩
  · intro a b h
    induction a using Fin.cases with
    | zero =>
      obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨Function.bijective_id, fun _ _ h => h, fun h => h⟩
    | succ a => exact nomatch h

end SatakeTheory
