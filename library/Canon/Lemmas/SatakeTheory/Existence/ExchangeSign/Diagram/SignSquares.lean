import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.DiscUnits
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignOrder

/-!
# Squares of the chains of the exchange of two steps

The maps between two steps, their joins, their convolution and the joins with labels apart commute
as those of their operations do, since only the steps of the joins with labels apart are not exact.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.SpacedSteps.Hom.chain_comm`: squares of maps of chains.
* `SatakeTheory.SpacedSteps.convolvedToJoinAt_comp_stepSwapAt`: the convolution of the exchanged
  steps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- Parts that are the whole operation are exact. -/
theorem isExact_id_right {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') : IsExact f (𝟙 ρ') :=
  isExact_of_subset f fun a ha => ⟨ha.1, a, trivial, rfl, ha.2⟩

/-- The output of a join is exact. -/
theorem isExact_joinToTwo {ρ : FactorisationOperation.{w}} (i : Fin 2)
    (f : ρ ⟶ partAt (join i) (0 : Fin 1)) : IsExact f (joinToTwo i) :=
  isExact_of_subset f fun a _ => ⟨rfl, (0 : Fin 1), trivial, index_join i a, rfl⟩

/-- The exchange of steps is exact. -/
theorem isExact_stepSwap {ρ : FactorisationOperation.{w}} (a : Fin 2)
    (f : ρ ⟶ partAt (𝟙 (steps 2)) a) : IsExact f (stepSwap a) :=
  isExact_of_subset f fun b hb => ⟨rfl, Equiv.swap (0 : Fin 2) 1 b, trivial, rfl,
    congrArg (fun b => some (Equiv.swap (0 : Fin 2) 1 b)) (Option.some_injective _ hb.2)⟩

namespace SpacedSteps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K R R' : CommAlgCat.{u} k}
  (p : ChartedPoint K X) [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- **Squares of maps to parts are squares of maps of chains.** -/
theorem Hom.chain_comm {A B B' C : SpacedSteps.{u, w} p.value} (f : A.Hom B) (g : B.Hom C)
    (f' : A.Hom B') (g' : B'.Hom C) (h : IsExact f.operation g.operation)
    (h' : IsExact f'.operation g'.operation)
    (ho : f.operation ≫ g.operation = f'.operation ≫ g'.operation)
    (hm : f.map ≫ g.map = f'.map ≫ g'.map) :
    ChainPoint.Hom.comp (f.chain p T l) (g.chain p T l) =
      ChainPoint.Hom.comp (f'.chain p T l) (g'.chain p T l) :=
  (Hom.comp_chain p T l f g h).trans ((congrArg (Hom.chain p T l) (Hom.ext ho hm)).trans
    (Hom.comp_chain p T l f' g' h').symm)

section Move

variable (φ : R ⟶ R') {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ) {τ' : Fin 2 → (K ⟶ R')}
  (hτ' : IsPair p.value τ') (h : ∀ j, τ j ≫ φ = τ' j)

theorem joinToStepAt_comp_stepMap (i a : Fin 2) :
    ChainPoint.Hom.comp ((joinToStepAt.{u, w} hτ i a).chain p T l)
        ((stepMap φ a (h a)).chain p T l) =
      ChainPoint.Hom.comp ((joinMap φ hτ hτ' h i).chain p T l)
        ((joinToStepAt hτ' i a).chain p T l) :=
  Hom.chain_comm p T l _ _ _ _ (isExact_id_right _) (isExact_id_left _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem joinToTwoAt_comp_twoMap (i : Fin 2) :
    ChainPoint.Hom.comp ((joinToTwoAt.{u, w} hτ i).chain p T l)
        ((twoMap φ hτ hτ' h).chain p T l) =
      ChainPoint.Hom.comp ((joinMap φ hτ hτ' h i).chain p T l)
        ((joinToTwoAt hτ' i).chain p T l) :=
  Hom.chain_comm p T l _ _ _ _ (isExact_id_right _) (isExact_id_left _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- A step that moves away and back. -/
theorem stepMap_comp_stepMap (ψ : R' ⟶ R) (a : Fin 2) {σ : K ⟶ R} {σ' : K ⟶ R'} (h : σ ≫ φ = σ')
    (h' : σ' ≫ ψ = σ) (e : φ ≫ ψ = 𝟙 R) :
    ChainPoint.Hom.comp ((stepMap.{u, w} φ a h).chain p T l) ((stepMap ψ a h').chain p T l) =
      ChainPoint.Hom.id ((stepAt a σ).chain p T l) :=
  (Hom.comp_chain p T l _ _ (isExact_id_right _)).trans
    ((congrArg (Hom.chain p T l) (Hom.ext (Category.comp_id _) e)).trans (Hom.id_chain p T l _))

end Move

section Convolved

variable (φ : K ⟶ R)

theorem convolvedToJoinAt_comp_joinToTwoAt (i : Fin 2) :
    ChainPoint.Hom.comp ((convolvedToJoinAt.{u, w} φ i).chain p T l)
        ((joinToTwoAt (isPair_const p.value φ) i).chain p T l) =
      ChainPoint.Hom.comp ((convolvedToMergedAt φ i).chain p T l)
        ((mergedToTwoAt φ).chain p T l) :=
  Hom.chain_comm p T l _ _ _ _ (isExact_joinToTwo i _)
    (isExact_of_subset _ fun a _ => ⟨rfl, a, trivial, rfl, congrArg some
      (Subsingleton.elim (α := Fin 1) _ _)⟩)
    (InfinityCat.Operation.Hom.ext (Category.comp_id _).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm)) rfl

theorem convolvedToMergedAt_comp_mergedToOneAt :
    ChainPoint.Hom.comp ((convolvedToMergedAt.{u, w} φ 1).chain p T l)
        ((mergedToOneAt φ).chain p T l) =
      ChainPoint.Hom.comp ((convolvedToMergedAt φ 0).chain p T l)
        ((mergedToOneAt φ).chain p T l) := by
  have h (i : Fin 2) : IsExact.{w} (convolveToMerge i) mergeToOne := isExact_of_subset _ fun a _ =>
    ⟨rfl, a, trivial, rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine Hom.chain_comm p T l _ _ _ _ (h 1) (h 0) (InfinityCat.Operation.Hom.ext ?_ rfl) rfl
  refine (Category.assoc _ _ _).trans ((reorder_join_mergeLabels 1).trans ?_)
  exact ((Category.assoc _ _ _).trans (reorder_join_mergeLabels 0)).symm

theorem convolveToJoin_comp (a : Fin 2) :
    (convolveToJoin.{w} 1 ≫ joinToStep 1 a) ≫ stepSwap a =
      convolveToJoin 0 ≫ joinToStep 0 (Equiv.swap (0 : Fin 2) 1 a) := by
  refine InfinityCat.Operation.Hom.ext ?_ ?_
  · exact (congrArg (· ≫ swapSteps) (Category.comp_id _)).trans
      (swapSteps_swapSteps.trans (Category.comp_id _).symm)
  · exact (reorder_join_mergeLabels 1).trans
      ((reorder_join_mergeLabels 0).symm.trans (Category.id_comp _))

/-- **The convolution of the exchanged steps.** -/
theorem convolvedToJoinAt_comp_stepSwapAt (a : Fin 2) :
    ChainPoint.Hom.comp ((convolvedToJoinAt.{u, w} φ 1).chain p T l)
        (ChainPoint.Hom.comp ((joinToStepAt (isPair_const p.value φ) 1 a).chain p T l)
          ((stepSwapAt a φ).chain p T l)) =
      ChainPoint.Hom.comp ((convolvedToJoinAt φ 0).chain p T l)
        ((joinToStepAt (isPair_const p.value φ) 0 (Equiv.swap 0 1 a)).chain p T l) := by
  rw [← ChainPoint.Hom.assoc, Hom.comp_chain p T l _ _ (isExact_convolveToJoin 1 a)]
  refine (Hom.comp_chain p T l _ _ (isExact_stepSwap a _)).trans (Eq.trans ?_
    (Hom.comp_chain p T l _ _ (isExact_convolveToJoin 0 (Equiv.swap 0 1 a))).symm)
  exact congrArg (Hom.chain p T l) (Hom.ext (convolveToJoin_comp a) rfl)

end Convolved

section Apart

variable {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ)
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom p.value - (τ j).hom p.value))

theorem apartToJoinAt_comp_joinToTwoAt (i : Fin 2) :
    ChainPoint.Hom.comp ((apartToJoinAt.{u, w} hτ hu i).chain p T l)
        ((joinToTwoAt hτ i).chain p T l) =
      ChainPoint.Hom.comp ((apartToSeparatedAt hτ hu i).chain p T l)
        ((separatedToTwoAt hτ hu).chain p T l) :=
  Hom.chain_comm p T l _ _ _ _ (isExact_joinToTwo i _)
    (isExact_of_subset _ fun a _ => ⟨rfl, a, trivial, rfl, congrArg some
      (Subsingleton.elim (α := Fin 1) _ _)⟩)
    (InfinityCat.Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)) rfl

theorem apartToSeparatedAt_comp_separatedToOutputAt :
    ChainPoint.Hom.comp ((apartToSeparatedAt.{u, w} hτ hu 1).chain p T l)
        ((separatedToOutputAt hτ hu).chain p T l) =
      ChainPoint.Hom.comp ((apartToSeparatedAt hτ hu 0).chain p T l)
        ((separatedToOutputAt hτ hu).chain p T l) := by
  have h (i : Fin 2) : IsExact.{w} (apartToSeparate i) separateToApart :=
    isExact_of_subset _ fun a _ =>
      ⟨rfl, a, trivial, rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  exact Hom.chain_comm p T l _ _ _ _ (h 1) (h 0) (InfinityCat.Operation.Hom.ext
    ((join_separateLabels 1).trans (join_separateLabels 0).symm) rfl) rfl

end Apart

end SpacedSteps

end SatakeTheory
