import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.KeptGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.PlacedChains
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignRuns

/-!
# Generators of relative determinants for joins of two steps

Generators of the relative determinants of two steps give generators for their joins, and a map to a
join keeps them when its composites with the maps to the steps do.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.SpacedSteps.exists_isKept_joinToStepAt`: generators of joins.
* `SatakeTheory.SpacedSteps.isKept_of_joinToStepAt`: maps to joins.
* `SatakeTheory.RunGenerators.exists_isKept_of_equiv`: generators along maps with the same inputs.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open LanglandsTheory (inputRun)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.RunGenerators

namespace SatakeTheory.RunGenerators

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C C' : ChainPoint.{u, w} X (hopfGroup k H)}

/-- **Generators are pulled along a map** over an isomorphism of algebras with the same inputs. -/
theorem exists_isKept_of_equiv (hH : HopfAlgebra.IsReductive k H) (g' : RunGenerators C')
    (f : ChainPoint.Hom C C') (hf : IsIso f.map)
    (σ : Fin C.operation.src.index.card ≃ Fin C'.operation.src.index.card)
    (hσ : ∀ U b, b ∈ inputsOver f.operation U ↔ σ b ∈ U) :
    ∃ g : RunGenerators C, IsKept g g' f := by
  have key : ∀ {D D'}, RootSet.IsComap f.operation D D' → ∀ b, b ∈ D.carrier ↔ σ b ∈ D'.carrier :=
    fun {D D'} h b => (Set.ext_iff.1 h b).trans (hσ _ b)
  have he : ∀ D : RootSet C.operation, D.carrier.Subsingleton →
      ∃ (_ : PUnit.{1}) (D' : RootSet C'.operation), RootSet.IsComap f.operation D D' := by
    intro D hD
    obtain ⟨b, hb, rfl⟩ := exists_eq_inputRun hD
    obtain ⟨-, a', rfl, ha, ha'⟩ := (hσ {σ b} b).2 rfl
    exact ⟨⟨⟩, inputRun (mem_heckeInputs_pre hb.1 ha ha'), Set.ext fun c =>
      σ.injective.eq_iff.symm.trans (hσ {σ b} c).symm⟩
  obtain ⟨g, hg⟩ := exists_isKept_family hH (fun _ : PUnit.{1} => g') (fun _ => f) (fun _ => hf) he
    (fun {D a b D' E'} h h' => congrArg (Sigma.mk _) (RootSet.ext (Set.ext fun a => by
      rw [← σ.apply_symm_apply a, ← key h, key h'])))
    fun {D a D'} h hD b hb c hc => σ.injective (hD ((key h b).1 hb) ((key h c).1 hc))
  exact ⟨g, hg ⟨⟩⟩

end SatakeTheory.RunGenerators

namespace SatakeTheory.SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K R : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Generators of two steps extend to their joins. -/
theorem exists_isKept_joinToStepAt {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ)
    (gs : ∀ a, RunGenerators ((stepAt.{u, w} a (τ a)).chain p T l)) (i : Fin 2) :
    ∃ g : RunGenerators ((joinAt hτ i).chain p T l),
      ∀ a, IsKept g (gs a) ((joinToStepAt hτ i a).chain p T l) := by
  refine exists_isKept_family hH gs (fun a => (joinToStepAt hτ i a).chain p T l)
    (fun a => inferInstanceAs (IsIso (𝟙 R))) (fun D hD => ?_) ?_ ?_
  · obtain ⟨a, ha⟩ := exists_eq_comap_stepRun hD
    exact ⟨a, stepRun a, congrArg RootSet.carrier ha⟩
  · intro D a b D' E' h h'
    have key : ∀ {a} {D' : RootSet (partAt (𝟙 (steps.{w} 2)) a)},
        RootSet.IsComap (joinToStep i a) D D' → a ∈ D.carrier := fun {a D'} h => by
      rw [h]
      exact (mem_inputsOver_joinToStep_iff i a).2 ⟨rfl, (eq_stepRun D').symm ▸ rfl⟩
    have hab : b = a := ((mem_inputsOver_joinToStep_iff i a).1 (h.le (key h'))).1
    subst hab
    exact congrArg (Sigma.mk _) ((eq_stepRun D').trans (eq_stepRun E').symm)
  · intro D a D' h _ b hb c hc
    exact ((mem_inputsOver_joinToStep_iff i a).1 (h.le hb)).1.trans
      ((mem_inputsOver_joinToStep_iff i a).1 (h.le hc)).1.symm

section Maps

variable {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ} {i : Fin 2}
  {gs : ∀ a, RunGenerators ((stepAt.{u, w} a (τ a)).chain p T l)}
  {gj : RunGenerators ((joinAt hτ i).chain p T l)}
  (hj : ∀ a, IsKept gj (gs a) ((joinToStepAt hτ i a).chain p T l))
  {C : ChainPoint.{u, w} X (hopfGroup k H)} {g : RunGenerators C}
  (f : ChainPoint.Hom C ((joinAt hτ i).chain p T l))

include hH hj in
/-- The factors at the steps of a join. -/
theorem isScaledAt_comap_stepRun {a : Fin 2} {c : R}
    (h : IsScaledAt g (gs a) (ChainPoint.Hom.comp f ((joinToStepAt hτ i a).chain p T l))
      (stepRun a) c) : IsScaledAt g gj f (RootSet.comap (joinToStep i a) (stepRun a)) c :=
  isScaledAt_of_comp hH (hj a _) Function.injective_id h

include hH hj in
/-- A map to a join keeps generators when its steps do. -/
theorem isKept_of_joinToStepAt
    (h : ∀ a, IsKept g (gs a) (ChainPoint.Hom.comp f ((joinToStepAt hτ i a).chain p T l))) :
    IsKept g gj f :=
  isKept_of_subsingleton hH fun D' hD' => by
    obtain ⟨a, rfl⟩ := exists_eq_comap_stepRun hD'
    exact isScaledAt_comap_stepRun p T l hH hj f (h a _)

end Maps

end SatakeTheory.SpacedSteps
