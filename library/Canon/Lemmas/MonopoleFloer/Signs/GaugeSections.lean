/-
Sections of paths of functions and pairs along a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeVariation
import Canon.Lemmas.MonopoleFloer.Signs.PathBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowEquation

/-!
# Sections along a trajectory

The operator that orients a trajectory is an evolution equation for sections.  Smooth paths of
sections are continuous in square mean, and weak solutions with a smooth right hand side are smooth.

## Main results

* `MonopoleFloer.exists_solvesPath_pathOperator`: the operator.
* `MonopoleFloer.exists_gaugeSections`: the sections of test functions.
* `MonopoleFloer.exists_isSmoothFamily_of_isWeak`: the regularity.
-/

open scoped BoundedContinuousFunction Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice
  hasDerivAt_timePartial)
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (HasSmoothCore IsOrderZero SolvesPath)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Smooth paths which depend linearly on a test function, as sections. -/
private def pathSections {D : Type*} [AddCommGroup D] [Module ℝ D] {T : D → ExtendedPath Y}
    (hs : ∀ F, FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (T F t))
    (h : ∀ F G (c : ℝ), T (F + c • G) = T F + c • T G) : D →ₗ[ℝ] ℝ → FrameFields he SpinorPair :=
  have h1 (F G : D) (c : ℝ) (t : ℝ) : extendedSection (T (F + c • G) t) =
      extendedSection (T F t) + c • extendedSection (T G t) := by
    rw [h, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  have h0 (t : ℝ) : extendedSection (T 0 t) = 0 := by simpa using h1 0 0 1 t
  { toFun := fun F t => .mk he _ (contMDiff_slice (hs F) t)
    map_add' := fun F G => funext fun t => FrameFields.ext' (by
      have h2 := h1 F G 1 t
      rw [one_smul, one_smul] at h2
      exact h2)
    map_smul' := fun c G => funext fun t => FrameFields.ext' (by
      have h2 := h1 0 G c t
      rw [zero_add, h0, zero_add] at h2
      exact h2) }

variable {γ : ℝ → BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- **The paths of sections** of test functions. -/
theorem exists_gaugeSections (hγ : IsSmoothTangentPath (coordinates γ)) :
    ∃ X Z : testFunctions Y →ₗ[ℝ] ℝ → FrameFields he SpinorPair, ∀ F,
    (FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(X F t)) ∧ ∀ t,
      ⇑(X F t) = extendedSection (gaugeVariation he u γ (fun t y => F.1 (t, y)) t)) ∧
    FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(Z F t)) ∧ ∀ t,
      ⇑(Z F t) = extendedSection ((fun y => F.1 (t, y)), 0) := by
  have h1 (F : testFunctions Y) := isSmoothFamily_extendedSection_iff.2
    (isSmoothFamily_gaugeVariation (he := he) (F := fun t y => F.1 (t, y)) hu hu0 hγ F.2.1)
  have h2 (F : testFunctions Y) := isSmoothFamily_extendedSection_iff (w := fun t =>
    (fun y => F.1 (t, y), 0)) |>.2 ⟨F.2.1, contMDiff_const, contMDiff_const⟩
  exact ⟨pathSections h1 fun F G => gaugeVariation_add_smul (F := fun t y => F.1 (t, y))
    (G := fun t y => G.1 (t, y)) F.2.1 G.2.1, pathSections h2 fun F G c => funext fun t =>
      Prod.ext rfl (by simp), fun F => ⟨⟨h1 F, fun _ => rfl⟩, h2 F, fun _ => rfl⟩⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

include hu hu0 in
/-- **The operator along a path** as an equation for sections. -/
theorem exists_solvesPath_pathOperator {q : Field Y → Field Y} {s : ℝ → ℝ}
    {K : ℝ → End ℝ (FrameFields he SpinorPair)}
    (hK : ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q (s t) (γ t)
      (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v))
    {w : ExtendedPath Y} {p : ℝ → FrameFields he SpinorPair}
    (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t))
    (hpw : ∀ t, ⇑(p t) = extendedSection (w t)) : ∃ f, SolvesPath (freeOperator hn) K f p ∧
      ∀ t, ⇑(f t) = extendedSection (pathOperator he u q γ s w t) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  let g (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv hp) t)
  refine ⟨fun t => g t + (K t (p t) - freeOperator hn (p t)), fun t => ?_, fun t => ?_⟩
  · have h := (isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed hp (v := g t)
      (hasDerivAt_timePartial hp t) 0
    simp only [hT.embed_zero] at h
    have h1 (a b c : FrameFields e.isFrame SpinorPair) : a = a + (b - c) + c - b := by abel
    exact h.congr_deriv (congrArg _ (h1 _ _ _))
  · have h : extendedSection (extendedTimeDeriv w t) = ⇑(g t) := funext fun y =>
      extendedSection_extendedTimeDeriv ((hasDerivAt_timePartial hp t y).congr_of_eventuallyEq
        (.of_forall fun s => (congrFun (hpw s) y).symm))
    rw [pathOperator, map_add, FrameFields.coe_add, ← hK, hpw, extendedSection.symm_apply_apply, h]

include hu hu0 in
/-- Smooth families of sections are continuous in square mean. -/
theorem continuous_coe_of_isSmoothFamily {p : ℝ → FrameFields he SpinorPair}
    (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t)) :
    Continuous fun t => (p t : Completion (FrameFields he SpinorPair)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  simpa only [hT.embed_zero] using (isJetScale_freeOperator hu hu0 hn hT).continuous_embed hp 0

/-- This instance makes the search short. -/
private local instance normedSections : NormedAddCommGroup (FrameFields he SpinorPair) :=
  inferInstance

/-- This instance makes the search short. -/
private local instance innerSections : InnerProductSpace ℝ (FrameFields he SpinorPair) :=
  inferInstance

variable [ConnectedSpace Y] {K : ℝ → End ℝ (FrameFields he SpinorPair)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}
  {B : ℝ →ᵇ (Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))}
  (hB : IsOrderZero hT K B) {f : ℝ → FrameFields he SpinorPair}

include hu hu0 hB

/-- The right hand sides of smooth solutions are continuous in square mean. -/
theorem continuous_coe_of_isSmoothFamily_of_solvesPath {p : ℝ → FrameFields he SpinorPair}
    (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t))
    (h : SolvesPath (freeOperator (he := he) hn) K f p) :
    Continuous fun t => (f t : Completion (FrameFields he SpinorPair)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  exact continuous_coe_of_solvesPath hB (((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff
    (hasSmoothCore_freeOperator hu hu0 hn hT)).1 hp) h

/-- Weak solutions with a smooth right hand side are smooth. -/
theorem exists_isSmoothFamily_of_isWeak
    (hf : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(f t))
    {x : ℝ → Completion (FrameFields he SpinorPair)} (hx : Continuous x)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ freeOperator (he := he) hn)) B
      (fun t => (f t : Completion (FrameFields he SpinorPair))) x) :
    ∃ p : ℝ → FrameFields he SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(p t)) ∧
        SolvesPath (freeOperator (he := he) hn) K f p ∧
          ∀ t, (p t : Completion (FrameFields he SpinorPair)) = x t := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨p, hp, h1, h2⟩ := hB.exists_contDiff hcore ((hJ.isSmoothFamily_iff hcore).1 hf) hx hw
  exact ⟨p, (hJ.isSmoothFamily_iff hcore).2 hp, h1, h2⟩

end MonopoleFloer
