/-
Readings of less than half the orders from one form of sharp orders.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpAssembly

/-!
# A reading from a form of sharp orders

A form near a point which is the pull-back of a form of sharp orders below one half by coordinates
and heights is read with its differential: off the strata this follows from the pull-back, on them
it is the differential formed on each stratum.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.isHalfReading`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {Y : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {p m : ℕ}
  {foot : N → Y} {R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ}
  {R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {x₀ : N} {h : ι → N → ℝ}
  {φ : N → EuclideanSpace ℝ (Fin m)} {Ω : Set N} {U : Set (EuclideanSpace ℝ (Fin m))} {δ δ' : ℝ}
  {F : EuclideanSpace ℝ (Fin m) × (ι → ℝ) →
    (EuclideanSpace ℝ (Fin m) × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

/-- **A reading from a form of sharp orders.** -/
theorem IsSharp.isHalfReading (hF : IsSharp (finBasis ℝ (EuclideanSpace ℝ (Fin m))) U δ' F)
    (hδ' : δ' < 1 / 2) (hΩ : IsOpen Ω) (hx : x₀ ∈ Ω) (hδ : 0 < δ)
    (hsmall : ∀ y ∈ Ω, ∀ i, |h i y| < δ) (hh : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (h i) Ω)
    (hφ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ φ Ω) (hmap : MapsTo φ Ω U)
    (hfoot : ∀ y ∈ Ω, ∀ y' ∈ Ω, foot y = foot y' → φ y = φ y')
    (hread : ∀ y ∈ Ω, R y = Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
      (fun y => (φ y, fun i => h i y)) F y)
    (hoff : ∀ y ∈ Ω, (∀ i, h i y ≠ 0) → Manifold.extDeriv I R y = R' y)
    (hstrata : ∀ y ∈ Ω, (∃ i, h i y = 0) → R' y =
      Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
        (fun y => (φ y, fun i => h i y)) (SeamRegularisation.strataDeriv F) y) :
    IsHalfReading I foot R R' x₀ h := by
  have hsm : ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ}) :=
    hF.contDiffOn_offStrata.mono fun z hz => ⟨hz.1, fun i hi => (hz.2 i hi).1⟩
  have hd : ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ},
      extDeriv F z = SeamRegularisation.strataDeriv F z := fun z hz =>
    hF.extDeriv_eq_strataDeriv hz.1 fun i => (hz.2 i (mem_univ _)).1
  refine ⟨m, φ, Ω, U, δ, δ', F, SeamRegularisation.strataDeriv F, ⟨hΩ, hx, hδ, hsmall⟩,
    ⟨hφ, hmap, hfoot⟩, ⟨hδ', hF, hF.strataDeriv⟩, ⟨hsm, hd⟩, hread, fun y hy => ?_⟩
  by_cases hs : ∃ i, h i y = 0
  · exact hstrata y hy hs
  push Not at hs
  rw [← hoff y hy hs]
  set Θ := fun y => (φ y, fun i => h i y)
  have hΘ : ∀ z ∈ Ω, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ)) ∞ Θ z := fun z hz =>
    (hφ.contMDiffAt (hΩ.mem_nhds hz)).prodMk_space
      (contMDiffAt_pi_space.2 fun i => (hh i).contMDiffAt (hΩ.mem_nhds hz))
  have hΘy : Θ y ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0} :=
    ⟨hmap hy, fun i _ => hs i⟩
  have hopen : IsOpen (U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0}) :=
    hF.isOpen.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_ne)
  refine (Manifold.extDeriv_congr_of_eventuallyEq
    (eventually_of_mem (hΩ.mem_nhds hy) hread)).trans
      ((Manifold.extDeriv_pullback_apply (eventually_of_mem (hΩ.mem_nhds hy) hΘ) ?_).trans ?_)
  · have h := (hF.contDiffOn_offStrata.contDiffAt (hopen.mem_nhds hΘy)).differentiableAt (by simp)
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ, extChartAt_self_apply]
    rw [show Manifold.formInChartB 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ)) (Θ y) F = F from
      funext fun z => ContinuousAlternatingMap.ext fun v => by
        simp [Manifold.formInChartB]
        rfl]
    exact h
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (Manifold.pullback_apply _ _ _ _).trans
      (Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm)
    rw [Manifold.extDeriv_self, hd _ ⟨hmap hy, fun i _ => ⟨hs i, hsmall y hy i⟩⟩]

end QuantisationTheory.BVBFV.SeamRegularisation

end
