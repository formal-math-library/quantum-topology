import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinedGenerators

/-!
# Generators of relative determinants for the convolution of two steps

Generators for a step give ones for the exchanged step.  With them both orders of the joins of two
steps at one place keep the generators for their convolution and its output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.SpacedSteps.exists_isKept_stepSwapAt`: generators for exchanged steps.
* `SatakeTheory.SpacedSteps.exists_isKept_convolvedAt`: generators for the convolution.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open LanglandsTheory (inputRun)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.RunGenerators

namespace SatakeTheory

/-- The exchange of two steps reaches their runs. -/
theorem surjective_comap_stepSwap (a : Fin 2) :
    Function.Surjective (RootSet.comap (stepSwap.{w} a)) := fun D =>
  ⟨stepRun _, (eq_stepRun _).trans (eq_stepRun D).symm⟩

/-- The output of a convolution has one run. -/
theorem surjective_comap_mergeToOne : Function.Surjective (RootSet.comap mergeToOne.{w}) := fun _ =>
  have : Subsingleton (RootSet (partAt (mergeLabels.{w} 1) (0 : Fin 1))) := subsingleton_rootSet rfl
  ⟨inputRun (x := (0 : Fin 1)) ⟨rfl, rfl⟩, Subsingleton.elim _ _⟩

/-- Steps exchanged twice. -/
theorem stepSwap_comp_stepSwap :
    stepSwap.{w} 0 ≫ stepSwap 1 = 𝟙 (partAt (𝟙 (steps 2)) (0 : Fin 2)) :=
  InfinityCat.Operation.Hom.ext swapSteps_swapSteps swapSteps_swapSteps

namespace SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K R : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Generators for a step give ones for both steps that their exchange keeps. -/
theorem exists_isKept_stepSwapAt (φ : K ⟶ R)
    (g : RunGenerators ((stepAt.{u, w} 0 φ).chain p T l)) :
    ∃ gs : ∀ a, RunGenerators ((stepAt.{u, w} a φ).chain p T l),
      ∀ a, IsKept (gs a) (gs (Equiv.swap 0 1 a)) ((stepSwapAt a φ).chain p T l) := by
  let f : (stepAt.{u, w} (c := p.value) 0 φ).Hom (stepAt 1 φ) := stepSwapAt 0 φ
  let f' : (stepAt.{u, w} (c := p.value) 1 φ).Hom (stepAt 0 φ) := stepSwapAt 1 φ
  have e : ChainPoint.Hom.comp (f.chain p T l) (f'.chain p T l) = ChainPoint.Hom.id _ :=
    (Hom.comp_chain p T l f f' (isExact_stepSwap 1 _)).trans
      ((congrArg (Hom.chain p T l) (Hom.ext stepSwap_comp_stepSwap (Category.comp_id _))).trans
        (Hom.id_chain p T l (stepAt 0 φ)))
  obtain ⟨g', hg'⟩ := exists_isKept hH g (f.chain p T l)
  refine ⟨fun a => match a with
    | 0 => g
    | 1 => g', fun a => ?_⟩
  match a with
  | 0 => exact hg'
  | 1 => exact (hg'.comp_iff hH).1 (e ▸ isKept_id hH g)

variable {φ : K ⟶ R} {G : JoinedGenerators.{u, w} p T l (isPair_const p.value φ)}
  (hG : ∀ a, IsKept (G.step a) (G.step (Equiv.swap 0 1 a)) ((stepSwapAt a φ).chain p T l))

include hH hG in
/-- **Generators for the convolution of two steps** that the joins in both orders keep. -/
theorem exists_isKept_convolvedAt : ∃ (g : RunGenerators ((convolvedAt φ).chain p T l))
    (g' : RunGenerators ((mergedAt φ).chain p T l)) (g'' : RunGenerators ((oneAt φ).chain p T l)),
      (∀ i, IsKept g (G.join i) ((convolvedToJoinAt φ i).chain p T l)) ∧
        (∀ i, IsKept g g' ((convolvedToMergedAt φ i).chain p T l)) ∧
          IsKept g' G.two ((mergedToTwoAt φ).chain p T l) ∧
            IsKept g' g'' ((mergedToOneAt φ).chain p T l) := by
  obtain ⟨g, hg⟩ := exists_isKept_of_equiv hH (G.join 0) ((convolvedToJoinAt φ 0).chain p T l)
    (inferInstanceAs (IsIso (𝟙 R))) (orderOf 0) fun U b => mem_inputsOver_convolveToJoin_iff 0
  obtain ⟨g', hg'⟩ := exists_isKept hH g ((convolvedToMergedAt φ 0).chain p T l)
  obtain ⟨g'', hg''⟩ := exists_isKept hH g' ((mergedToOneAt φ).chain p T l)
  refine ⟨g, g', g'', Fin.forall_fin_two.2 ⟨hg, ?_⟩, Fin.forall_fin_two.2 ⟨hg', ?_⟩,
    (hg'.comp_iff hH).1 ?_, hg''⟩
  · refine isKept_of_joinToStepAt p T l hH (G.isKept_toStep 1) _ fun a => ?_
    refine (hG a).of_comp hH Function.injective_id (surjective_comap_stepSwap a) ?_
    rw [ChainPoint.Hom.assoc, convolvedToJoinAt_comp_stepSwapAt]
    exact (hg.comp_iff hH).2 (G.isKept_toStep 0 _)
  · refine hg''.of_comp hH Function.injective_id surjective_comap_mergeToOne ?_
    rw [convolvedToMergedAt_comp_mergedToOneAt]
    exact (hg'.comp_iff hH).2 hg''
  · rw [← convolvedToJoinAt_comp_joinToTwoAt]
    exact (hg.comp_iff hH).2 (G.isKept_toTwo 0)

end SpacedSteps

end SatakeTheory
