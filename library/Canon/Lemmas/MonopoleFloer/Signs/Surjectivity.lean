/-
Equations along trajectories with right hand sides that do not vanish far out.
-/
import Canon.Lemmas.MonopoleFloer.Signs.Existence
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis

/-!
# Right hand sides which decay

Every right hand side of the linearised equation along a trajectory which decays vanishes far out,
up to one with a solution.  So the equation with finitely many further unknowns has a solution for
every right hand side which decays, if it has one for those which vanish far out.

## Main results

* `MonopoleFloer.exists_pathOperator_add_eq`: right hand sides up to values of the operator.
* `MonopoleFloer.exists_pathOperator_add_sum_eq`: further unknowns.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.MonopoleKnot
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- An operator and a dense part of the good sections reach all good sections. -/
private theorem exists_add_eq_of_denseRange {X E F : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U U₁ : Submodule ℝ X} {P : X → X} {W : WeakSpaces U E F} {L : E →L[ℝ] F} (h : W.Realises P L)
    (hL : L.IsFredholm) (hU : U₁ ≤ U)
    (hd : DenseRange fun u : U₁ => W.value (Submodule.inclusion hU u)) {f : X} (hf : f ∈ U) :
    ∃ u ∈ U, ∃ g ∈ U₁, P u + g = f := by
  have := hL.finite_coker
  have h0 : IsClosed ((L.range ⊔ LinearMap.range (W.value ∘ₗ Submodule.inclusion hU) :
      Submodule ℝ F) : Set F) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hL.isClosed_range le_sup_left
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨g, rfl⟩, hxg⟩ := Submodule.mem_sup.1 (h0.closure_subset_iff.2
    (range_subset_iff.2 fun g => Submodule.mem_sup_right (LinearMap.mem_range_self _ g))
      (hd (W.value ⟨f, hf⟩)))
  obtain ⟨u, -, hu⟩ := h.exists_good x (⟨f, hf⟩ - Submodule.inclusion hU g) (by
    rw [map_sub]
    exact eq_sub_of_add_eq hxg)
  exact ⟨u, u.2, g, g.2, by rw [hu]; exact sub_add_cancel f g.1⟩

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The slow paths which vanish far out. -/
private def localPaths (δ : ℝ) : Submodule ℝ (ExtendedPath Y) where
  carrier := {v | v ∈ slowPaths Y δ ∧ ∃ R : ℝ, ∀ t, R ≤ |t| → v t = 0}
  zero_mem' := ⟨zero_mem _, 0, fun _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨hv, R, hR⟩ ⟨hw, R', hR'⟩
    exact ⟨add_mem hv hw, max R R', fun t ht => by
      rw [Pi.add_apply, hR t ((le_max_left _ _).trans ht), hR' t ((le_max_right _ _).trans ht),
        add_zero]⟩
  smul_mem' := by
    rintro c v ⟨hv, R, hR⟩
    exact ⟨Submodule.smul_mem _ c hv, R, fun t ht => by rw [Pi.smul_apply, hR t ht, smul_zero]⟩

private theorem localPaths_le (δ : ℝ) : localPaths Y δ ≤ slowPaths Y δ := fun _ h => h.1

end Paths

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- **Paths which vanish far out are dense.** -/
private theorem denseRange_localPaths {δ : ℝ} (hδ : 0 < δ) :
    DenseRange fun u : localPaths D.Slice δ =>
      (D.slowSpaces hδ (hasRates_mul δ)).value (Submodule.inclusion (localPaths_le δ) u) := by
  have h0 := isSquareSpace_slowSections (D := D) hδ (hasRates_mul δ)
  have h1 : IsSquareSpace (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn δ) ∘ₗ
      Submodule.inclusion (localPaths_le δ)) fun t => δ * t :=
    { injective := h0.injective.comp (Submodule.inclusion_injective _)
      continuous := fun u => h0.continuous _
      memLp := fun u => h0.memLp _
      exists_eq_smul := fun {θ} hθ hc v => by
        obtain ⟨u, hu⟩ := h0.exists_eq_smul hθ hc v
        obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℝ)
        refine ⟨⟨u, u.2, R, fun t ht => ?_⟩, hu⟩
        have h2 : θ t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          have h3 := hR h
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h3
          exact h3.not_ge ht
        have h3 : D.sectionEquiv (slowSections D.isLocalFrameOn δ u t) = 0 :=
          (congrFun hu t).trans (by rw [h2, zero_smul])
        have h4 := congrArg DFunLike.coe (D.sectionEquiv.map_eq_zero_iff.1 h3)
        rw [coe_slowSections] at h4
        exact extendedSection.map_eq_zero_iff.1 h4 }
  exact (h1.weakSpaces (hasRates_mul δ).contDiff).denseRange_value

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- **Right hand sides which decay** vanish far out, up to values of the operator along a path of
points. -/
theorem exists_pathOperator_add_eq (h : AreSwitchedTerms hT q γ K N k' B)
    {f : ExtendedPath D.Slice} (hf : f ∈ slowPaths D.Slice 0) :
    ∃ w ∈ slowPaths D.Slice 0, ∃ g ∈ slowPaths D.Slice 0, (∃ R : ℝ, ∀ t, R ≤ |t| → g t = 0) ∧
      pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) (fun _ => 0) w + g = f := by
  rw [← switchedOperator_top_zero]
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((eventually_realises_cylinderOperator h.haveOperators_zero
    h.haveOperators_one h.isSquareTerm h.adjoint_apply).and
      (eventually_mem_slowPaths hf) |>.and self_mem_nhdsWithin).exists
  obtain ⟨h5, h6⟩ := h1 hδ ⊤ 0
  obtain ⟨w, hw, g, hg, hwg⟩ := exists_add_eq_of_denseRange h6 h5 (localPaths_le δ)
    (denseRange_localPaths hδ) h2
  have hle := slowPaths_le (Y := D.Slice) (le_of_lt hδ)
  exact ⟨w, hle hw, g, hle hg.1, hg.2, hwg⟩

end SliceDatum

end FurtherProofs.MonopoleKnot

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
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') {f : ExtendedPath Y}
  (hf : f ∈ weightedPaths Y)

include hu hu0 hq hγ hc hc' h₀ h₁ hf

/-- **Right hand sides which decay** vanish far out, up to values of the operator along a
trajectory. -/
theorem exists_pathOperator_add_eq : ∃ w ∈ weightedPaths Y, ∃ g ∈ weightedPaths Y,
    (∃ R : ℝ, ∀ t, R ≤ |t| → g t = 0) ∧ pathOperator he u q γ (fun _ => 0) w + g = f := by
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := exists_areSwitchedTerms_gap hu hu0 hq hγ hc hc' h₀ h₁
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact SliceDatum.exists_pathOperator_add_eq
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hB hf

/-- The linearised equation along a trajectory with finitely many further unknowns can be solved if
this is so for right hand sides which vanish far out. -/
theorem exists_pathOperator_add_sum_eq {m : ℕ} {ψ : Fin m → ExtendedPath Y}
    (h : ∀ f ∈ weightedPaths Y, (∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) →
      ∃ w ∈ weightedPaths Y, ∃ p : Fin m → ℝ,
        pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = f) :
    ∃ w ∈ weightedPaths Y, ∃ p : Fin m → ℝ,
      pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = f := by
  obtain ⟨w, hw, g, hg, hg0, rfl⟩ := exists_pathOperator_add_eq hu hu0 hq hγ hc hc' h₀ h₁ hf
  obtain ⟨v, hv, p, rfl⟩ := h g hg hg0
  have h1 := (isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁).map_add
    ⟨w, hw⟩ ⟨v, hv⟩
  exact ⟨w + v, (slowPaths Y 0).add_mem hw hv, p, by
    rw [← add_assoc]
    exact congrArg (· + _) h1⟩

end MonopoleFloer
