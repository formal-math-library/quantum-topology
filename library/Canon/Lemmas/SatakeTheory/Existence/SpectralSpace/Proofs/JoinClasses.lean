import Canon.Lemmas.SatakeTheory.Existence.JoinOperations
import Canon.Lemmas.SatakeTheory.Existence.Joins.Words
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.KeptPoints
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.WholeClasses
import Canon.Lemmas.SatakeTheory.Existence.StepMaps

/-!
# Joins of sheaves given at the labels

Sheaves on `W` give objects over tuples of single steps, by their classes at the labels.  The join
of such a tuple is the object over one colour whose class is the product of these classes.

## Main results

* `SatakeTheory.exists_isStronglyCocartesian_joinSteps`: the join of sheaves given at the labels.
* `SatakeTheory.exists_isStronglyCocartesian_singleStep`: its members.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.Sections (positionOperation)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {W : Prestack k}
  (hV : leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))
  {Y Z : FactorisationOperad.{u + 1}}

omit [CharZero k] in
/-- The points over an operator at an output are those at the output. -/
theorem exists_equivalence_toOutput (f : Y ⟶ Z) (c : Fin Z.index.card) :
    ∃ M : OutputMaps (π := FactorisationOperad.toFinPtd) hV f c,
      IsPointwiseEquivalence M.toOutput := by
  have hf : KeepsLabelsAt (toOutputPosition (π := FactorisationOperad.toFinPtd) f c).post
      (toOutputPosition (π := FactorisationOperad.toFinPtd) f c).map_root := keepsLabelsAt_id Z _
  obtain ⟨h, hh, he⟩ := exists_spectralTransport hf W hV
  obtain ⟨M, rfl⟩ := exists_outputMaps hV (f := f) hh
  exact ⟨M, he⟩

/-- The class of a sheaf on `W` at a step with one label. -/
@[reducible] def stepClass {p : ℕ} (i : Fin p) (u : SheafClasses W) :
    SheafClasses (colourPrestack hV (steps p) i) :=
  classAtLabel hV (ρ := positionOperation (ComposableArrows.mk₀ (steps p)) i) rfl (0 : Fin 1) u

/-- Classes at steps, over an operator at an output. -/
theorem pullbackClass_toInput_stepClass {p : ℕ} {f : steps p ⟶ Z} {c : Fin Z.index.card}
    (M : OutputMaps (π := FactorisationOperad.toFinPtd) hV f c)
    (hc : (Z.colour c).isHecke = true) (i : Fin M.card) (u : SheafClasses W) :
    pullbackClass (M.toInput i) (stepClass hV (M.input i) u) =
      classAtLabel hV (ρ := operationAtOutput (π := FactorisationOperad.toFinPtd) f c) hc
        (f.label (M.input i) c ((M.mem_range _).2 ⟨i, rfl⟩) (0 : Fin 1)) u :=
  pullbackClass_classAtLabel hV (M.isOperationMap_toInput i) rfl (0 : Fin 1) u

/-- Classes at the labels of an output, over an operator at the output. -/
theorem pullbackClass_toOutput_classAtLabel {f : Y ⟶ Z} {c : Fin Z.index.card}
    (M : OutputMaps (π := FactorisationOperad.toFinPtd) hV f c)
    (hc : (Z.colour c).isHecke = true) (j : (Z.colour c).Label) (u : SheafClasses W) :
    pullbackClass M.toOutput (classAtLabel hV (ρ := positionOperation (ComposableArrows.mk₀ Z) c)
      hc j u) =
      classAtLabel hV (ρ := operationAtOutput (π := FactorisationOperad.toFinPtd) f c) hc j u :=
  pullbackClass_classAtLabel hV M.isOperationMap_toOutput hc j u

variable
  [InnerFibration (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))]
  (hq : IsCoCartesianFibration
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))

include hq

/-- **Joins of steps** whose sheaves are given at the labels. -/
theorem exists_isStronglyCocartesian_joinSteps {n : ℕ} (o : Equiv.Perm (Fin (n + 1)))
    {u : Fin (n + 1) → SheafClasses W}
    {x : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (steps (n + 1))) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ i, colourClass hV x i = stepClass hV i (u i))
    {y : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (FactorisationOperad.single (FactorisationColour.whole n true))) :
        SSet.{u + 1}) _⦋0⦌}
    (hy : colourClass hV y (0 : Fin 1) =
      ∏ j : Fin (n + 1), classAtLabel hV (ρ := wholePosition n) rfl j (u j)) :
    ∃ φ : hoObj x.1 ⟶ hoObj y.1,
      (indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian (joinSteps n o) φ := by
  choose M hM using exists_equivalence_toOutput (X := X) hV (joinSteps.{u + 1} n o)
  refine exists_isStronglyCocartesian_of_colourClass (Y := steps (n + 1))
    (Z := FactorisationOperad.single (FactorisationColour.whole n true)) (f := joinSteps n o) hV M
      hq hM fun c => ?_
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (congrArg _ hy).trans ((map_prod _ _ _).trans ?_)
  refine (Finset.prod_congr rfl fun j _ =>
    pullbackClass_toOutput_classAtLabel hV (M (0 : Fin 1)) rfl j (u j)).trans (Eq.symm ?_)
  refine Fintype.prod_bijective (M (0 : Fin 1)).input ⟨(M (0 : Fin 1)).strictMono.injective,
    fun i => ((M (0 : Fin 1)).mem_range i).1 rfl⟩ _ _ fun i => ?_
  exact (congrArg _ (hx _)).trans (pullbackClass_toInput_stepClass hV (M (0 : Fin 1)) rfl i _)

/-- **Members of tuples of steps** whose sheaves are given at the labels. -/
theorem exists_isStronglyCocartesian_singleStep {p : ℕ} {u : Fin p → SheafClasses W}
    {x : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (steps p)) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ i, colourClass hV x i = stepClass hV i (u i)) (i : Fin p)
    {y : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (steps 1)) : SSet.{u + 1}) _⦋0⦌}
    (hy : colourClass hV y (0 : Fin 1) = stepClass hV (0 : Fin 1) (u i)) :
    ∃ φ : hoObj x.1 ⟶ hoObj y.1,
      (indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian (singleStep i) φ := by
  choose M hM using exists_equivalence_toOutput (X := X) hV (singleStep.{u + 1} i)
  refine exists_isStronglyCocartesian_of_colourClass (Y := steps p) (Z := steps 1)
    (f := singleStep i) hV M hq hM fun c => ?_
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hi : ∀ j : Fin p, (singleStep.{u + 1} i).index j = some (0 : Fin 1) ↔ j = i := fun j =>
    ⟨fun h => (eq_of_selectSteps_index h).symm, fun h => h ▸ selectSteps_index _ (0 : Fin 1)⟩
  obtain ⟨b, hb⟩ := ((M (0 : Fin 1)).mem_range i).1 ((hi i).2 rfl)
  refine (congrArg _ hy).trans ((pullbackClass_toOutput_classAtLabel hV (M (0 : Fin 1)) rfl
    (0 : Fin 1) (u i)).trans (Eq.symm ?_))
  refine (Fintype.prod_eq_single b fun a ha => absurd ?_ ha).trans ?_
  · exact (M (0 : Fin 1)).strictMono.injective
      (((hi _).1 (((M (0 : Fin 1)).mem_range _).2 ⟨a, rfl⟩)).trans hb.symm)
  · refine (congrArg _ (hx _)).trans
      ((pullbackClass_toInput_stepClass hV (M (0 : Fin 1)) rfl b _).trans ?_)
    exact congrArg (classAtLabel hV (ρ := operationAtOutput (π := FactorisationOperad.toFinPtd)
      (Z := steps 1) (singleStep i) (0 : Fin 1)) rfl (0 : Fin 1)) (congrArg u hb)

end SatakeTheory
