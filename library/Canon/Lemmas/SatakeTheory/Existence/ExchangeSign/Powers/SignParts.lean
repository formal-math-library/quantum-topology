import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PartChains

/-!
# The sign diagram and the chains of parts

The chains at which the sign of an exchange is seen begin at two steps and their convolution at one
place.  These are chains over parts of operators between steps, and so generators for all such parts
extend those of the diagram.

## Main results

* `SatakeTheory.StepsPart.exists_signParts`: generators for all parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.RunGenerators SatakeTheory.SpacedSteps

namespace SatakeTheory.StepsPart

/-- The convolution of two steps. -/
@[reducible] def pair : StepsPart.{u} := ⟨2, 1, convolveSteps 1, 0⟩

section

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} (c : K)

/-- A step as a step of the sign diagram. -/
def placedStep (b : Fin 2) :
    ((step b).placed c fun _ => 1).Hom (stepAt.{u, u + 1} b (𝟙 K)) :=
  have : Subsingleton (Label (stepAt.{u, u + 1} (c := c) b (𝟙 K)).operation) :=
    inferInstanceAs (Subsingleton (Fin 1))
  placedTo c (A := stepAt b (𝟙 K)) (𝟙 _) (𝟙 K) (fun _ => rfl) fun (a : Fin 2) ha => by
    obtain rfl : a = b := Option.some_injective _ ha.2
    refine Eq.trans (finsum_mem_congr (t := {a}) (Set.ext fun a' => ?_) fun _ _ => rfl)
      (finsum_mem_singleton.trans (if_pos rfl).symm)
    exact Option.some_inj

/-- The convolution of two steps as that of the sign diagram. -/
def placedPair : (pair.placed c fun _ => 1).Hom (convolvedAt.{u, u + 1} (𝟙 K)) :=
  have : Subsingleton (Label (convolvedAt.{u, u + 1} (c := c) (𝟙 K)).operation) :=
    inferInstanceAs (Subsingleton (Fin 1))
  placedTo c (A := convolvedAt (𝟙 K)) (𝟙 _) (𝟙 K) (fun _ => rfl) fun (a : Fin 2) _ => by
    refine Eq.trans (finsum_mem_congr (t := {a}) (Set.ext fun a' => ?_) fun _ _ => rfl)
      finsum_mem_singleton
    exact Option.some_inj

end

/-- The exchange of two steps. -/
def swap (b : Fin 2) : step.{u} b ⟶ step (Equiv.swap (0 : Fin 2) 1 b) where
  operation := stepSwap b
  existsUnique_index {a} _ :=
    ⟨Equiv.swap (0 : Fin 2) 1 a, congrArg some (Equiv.swap_apply_self _ _ a), fun a' h => by
      rw [← Option.some_injective _ h]
      exact (Equiv.swap_apply_self _ _ a').symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

theorem placedStep_swap (b : Fin 2) :
    ChainPoint.Hom.comp ((placedStep p.value b).chain p T l) ((stepSwapAt b (𝟙 K)).chain p T l) =
      ChainPoint.Hom.comp (chainMap p T l (swap b))
        ((placedStep p.value (Equiv.swap 0 1 b)).chain p T l) :=
  Hom.chain_comm p T l _ _ _ _ (isExact_of_subsingleton (ρ := (step b).operation) _ _)
    (isExact_of_subsingleton (ρ := (step b).operation) _ _)
    ((Category.id_comp _).trans (Category.comp_id _).symm) rfl

theorem placedPair_toStep (b : Fin 2) :
    ChainPoint.Hom.comp ((placedPair p.value).chain p T l)
      (ChainPoint.Hom.comp ((convolvedToJoinAt (𝟙 K) 0).chain p T l)
        ((joinToStepAt (isPair_const p.value (𝟙 K)) 0 b).chain p T l)) =
      ChainPoint.Hom.comp (chainMap p T l (toStep pair (a := b) rfl))
        ((placedStep p.value b).chain p T l) := by
  rw [Hom.comp_chain p T l _ _ (isExact_convolveToJoin 0 b)]
  exact Hom.chain_comm p T l _ _ _ _ (isExact_of_subsingleton (ρ := pair.operation) _ _)
    (isExact_of_subsingleton (ρ := pair.operation) _ _) (Operation.Hom.ext
      (congrArg (𝟙 (steps 2) ≫ ·) (Category.id_comp _))
      ((Category.comp_id _).trans (joinSteps_mergeLabels.trans (Category.id_comp _).symm)))
    (congrArg (𝟙 K ≫ ·) (Category.id_comp _))

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {p T l} {R R' : CommAlgCat.{u} k} {τ : Fin 2 → (K ⟶ R)}
  {hτ : IsPair p.value τ} {ev : R ⟶ K} {hev : ∀ a, τ a ≫ ev = 𝟙 K} {φ : R ⟶ R'}
  {hu : ∀ i j, i ≠ j → IsUnit ((τ i ≫ φ).hom p.value - (τ j ≫ φ).hom p.value)} {m : ℤ}
  (G : SignGenerators p T l hτ hev φ hu m)

include hH in
/-- **Generators for all parts** that extend those of the sign diagram. -/
theorem exists_signParts :
    ∃ g : ∀ x : StepsPart.{u + 1}, RunGenerators (chain p T l x),
      (∀ {x y} (e : x ⟶ y), IsKept (g x) (g y) (chainMap p T l e)) ∧
      (∀ b, IsKept (g (step b)) (G.atPoint.step b) ((placedStep p.value b).chain p T l)) ∧
        IsKept (g pair) G.convolved ((placedPair p.value).chain p T l) := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : RunGenerators (chain p T l (step (0 : Fin 2))),
      IsKept g₀ (G.atPoint.step 0) ((placedStep p.value 0).chain p T l) := by
    have hc (D D' : RootSet (partAt (𝟙 (steps.{u + 1} 2)) (0 : Fin 2))) :
        RootSet.IsComap (𝟙 (partAt (𝟙 (steps.{u + 1} 2)) (0 : Fin 2))) D D' :=
      RootSet.isComap_id_iff.2 ((eq_stepRun D).trans (eq_stepRun D').symm)
    have key := exists_isKept_family (C := chain p T l (step (0 : Fin 2))) hH
      (fun _ : PUnit.{1} => G.atPoint.step 0)
      (fun _ => (placedStep p.value 0).chain p T l) (fun _ => inferInstanceAs (IsIso (𝟙 K)))
      (fun D _ => ⟨⟨⟩, stepRun 0, hc D _⟩)
      (fun {D a b D' E'} _ _ => congrArg (Sigma.mk _) ((eq_stepRun D').trans (eq_stepRun E').symm))
      fun {D a D'} _ _ => by
        rw [eq_stepRun D]
        exact Set.subsingleton_singleton
    exact key.imp fun _ h => h ⟨⟩
  obtain ⟨g, hg, hg'⟩ := exists_generators_of_unique hH (x := step (0 : Fin 2)) (a := (0 : Fin 2))
    (fun _ => Option.some_inj) g₀
  have k₀ : IsKept (g (step 0)) (G.atPoint.step 0) ((placedStep p.value 0).chain p T l) := by
    have key := (hg.comp_iff hH).2 hg₀
    rwa [chainMap_id, ChainPoint.Hom.id_comp] at key
  have k₁ : IsKept (g (step 1)) (G.atPoint.step 1) ((placedStep p.value 1).chain p T l) := by
    refine ((hg' (swap 0)).comp_iff hH).1 ?_
    have key := placedStep_swap p T l 0
    exact (congrArg (IsKept (g (step 0)) (G.atPoint.step 1)) key).mp
      ((k₀.comp_iff hH).2 (G.isKept_swap 0))
  have hk (b : Fin 2) :
      IsKept (g (step b)) (G.atPoint.step b) ((placedStep p.value b).chain p T l) :=
    match b with
    | 0 => k₀
    | 1 => k₁
  refine ⟨g, hg', hk, isKept_of_subsingleton hH fun D hD => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, D = RootSet.comap (convolveToJoin 0)
      (RootSet.comap (joinToStep 0 b) (stepRun b)) := by
    obtain ⟨b, hb, rfl⟩ := exists_eq_inputRun hD
    refine ⟨b, RootSet.ext (Set.ext fun a => ((mem_inputsOver_convolveToJoin_iff 0).trans ?_).symm)⟩
    exact Set.ext_iff.1 (carrier_comap_joinToStep 0 b (stepRun b)) a
  refine isScaledAt_of_comp hH (G.isKept_convolvedToJoin 0 _) Function.injective_id ?_
  refine isScaledAt_comap_stepRun p T l hH (G.atPoint.isKept_toStep 0) _ ?_
  rw [ChainPoint.Hom.assoc, placedPair_toStep, map_one]
  exact ((hg' (toStep pair (a := b) rfl)).comp_iff hH).2 (hk b) _

end SatakeTheory.StepsPart
