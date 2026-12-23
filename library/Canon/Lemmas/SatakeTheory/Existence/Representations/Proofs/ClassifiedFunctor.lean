import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FunctorScalars
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.PowerSheaf
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration

/-!
# Representations as sheaves over one label, for a classifying stack

On a classifying stack of `G` representations of `G` have sheaves, so there is a commutative
monoidal functor from them to the sheaves over one label on the spaces of tuples with a point of
the stack for each class of labels, whose values are given by the representations.  It is linear.

## Main results

* `SatakeTheory.exists_spectralFunctor`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial InfinityCat DerivedGeometry
  LanglandsStatement SSet

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- **Representations of a group as sheaves over one label**, monoidally, commutatively and
linearly. -/
theorem exists_spectralFunctor (hη : IsClassifyingStack k H η) :
    ∃ F : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor
        (sheafFamily.proj (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG))),
      F.IsExchanged ∧ Limits.PreservesFiniteCoproducts F.toFiber ∧
        (∀ V (c : k), F.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c) ∧ ∀ V, ∃ O,
          F.toFunctor.obj V = Truncated.HomotopyCategory.mk O ∧
            IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have : Quasicategory
      (sheafFamily (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG)) :=
    quasicategory_of_innerFibration (sheafFamily.proj _ _)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := LanglandsSpectral.hasPartitionExtensions_moduleFamilyProj k
  have hq := (Prestack.isSymmetricMonoidal_qcoh BG).isCoCartesianFibration
  have hW := leftFibrations_spectralPoints X BG
  have hO := liftsAlongOutputs_spectralPoints X BG
  have ht := hasTuples_spectralSheaves X BG
  obtain ⟨-, -, G, hG, hg, hGe, -, hs, h⟩ := exists_representationSections hη
  exact ⟨spectralFunctor X hp hpart hq hg hW hO ht,
    isExchanged_spectralFunctor X hp hpart hq hg hW hO ht,
    preservesFiniteCoproducts_valueFunctor (oneClassValue_proj X BG) hp hpart hq
      (fun h => mem_chainsInto_of_oneLabel h) hG.1 hGe hg hW hO ht,
    valueFunctor_map_smul (oneClassValue_proj X BG) hp hpart hq
      (fun h => mem_chainsInto_of_oneLabel h) hs hg hW hO ht,
    fun V => exists_isGivenAtLabels X hp hpart hq hW hO ht hg V (h V)⟩

end SatakeTheory
