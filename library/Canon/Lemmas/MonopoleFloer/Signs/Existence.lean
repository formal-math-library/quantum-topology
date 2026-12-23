/-
Trajectories have signs.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectorySigns

/-!
# Trajectories have signs

Borders of the linearised equation along a trajectory and of the operators of its ends have signs
after a small exponential weight.  The sign of the trajectory is their product.

## Main results

* `MonopoleFloer.exists_areSwitchedTerms_gap`: the operators along a trajectory.
* `MonopoleFloer.exists_isGluingSign`: **trajectories have signs.**
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.MonopoleKnot
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open FurtherProofs.InstantonKnot (IsWeakEigenvector switchTime)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- **A path of points has a sign** for borders of its operator and of those of its ends. -/
theorem exists_isGluingSign (h : AreSwitchedTerms hT q γ K N k' B)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    {b f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∃ s, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b f g s := by
  have h0 := eventually_isGluingSign_iff.{0} h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply hgap hb hf hg
  have h1 := eventually_exists_areSigns h.isSquareTerm h.adjoint_apply (𝓛 := Bool × Bool)
    fun z => (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)
  have h2 {a c : EReal} {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
      (hf : f.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ a c) (slowPaths D.Slice 0)
        (slowPaths D.Slice 0) (evalForms D.Slice)) :=
    eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
      h.adjoint_apply a c hf
  rw [← switchedOperator_top_zero] at hb
  rw [← switchedOperator_zero_bot] at hf
  rw [← switchedOperator_zero_top] at hg
  obtain ⟨δ, ⟨⟨h0, σ, hσ⟩, h3, h4, h5⟩, hδ⟩ :=
    (((h0.and h1).and ((h2 hb).and ((h2 hf).and (h2 hg)))).and self_mem_nhdsWithin).exists
  obtain ⟨e, h6⟩ := hσ.exists_isMultiple (s := (false, true)) (t := (false, false))
    (isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ ⊤)
    (isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ ⊥)
  obtain ⟨sb, hsb⟩ := h3 hδ (σ (true, true) (true, false))
  obtain ⟨sf, hsf⟩ := h4 hδ (σ (true, false) (false, false))
  obtain ⟨sg, hsg⟩ := h5 hδ (σ (true, true) (false, true))
  exact ⟨_, (h0 hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true))
    (y' := (false, true)) rfl rfl rfl rfl h6 hsb hsf hsg _).2 rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **The operators along a trajectory** have terms of order zero which depend continuously on two
times, and the late limit has a gap. -/
theorem exists_areSwitchedTerms_gap :
    ∃ (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
      (hT : SolvableOperator (freeOperator hn)), ∃ K N k' B,
      AreSwitchedTerms hT q (fun a => EReal.rec c γ c' a) K N k' B ∧
        ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0 := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hT : SolvableOperator (freeOperator (he := he) hn) := by
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    exact solvableOperator_freeOperator hu hu0 hn
  obtain ⟨K, N, k', B, hB⟩ :=
    exists_areSwitchedTerms_of_isTrajectory hu hu0 hq hT hγ hc.1 hc'.1 h₀ h₁
  refine ⟨hn, hT, K, N, k', B, hB, fun τ x y => eq_zero_of_isWeakEigenvector hu
    hu0 hq hc' (hB.haveOperators_zero ⊤) fun v w => ?_⟩
  have h1 : B (⊤, ⊤) v = K ⊤ v := (hB.isSquareTerm.apply_coe ⊤ ⊤ v).trans (by
    rw [show switchTime ⊤ = 0 from rfl, zero_smul, add_zero])
  rw [← Completion.inner_coe, ← h1, ← ContinuousLinearMap.adjoint_inner_right, hB.adjoint_apply,
    Completion.inner_coe]

/-- **Trajectories have signs**: for borders of the linearised equation along a trajectory and of
the operators of its ends there is a sign. -/
theorem exists_isGluingSign {β f g : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hβ : β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y))
    (hf : f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    (hg : g.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y)) :
    ∃ σ, IsGluingSign he u q γ β f g σ := by
  obtain ⟨_, _, _, _, _, _, hB, hgap⟩ :=
    exists_areSwitchedTerms_gap hu hu0 hq hγ hc hc' h₀ h₁
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact SliceDatum.exists_isGluingSign
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hB hgap hβ hf hg

end MonopoleFloer
