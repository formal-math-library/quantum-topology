/-
The curve in which the chain of a brane comes back to the Lagrangian.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# The curve `γ`

The curve `γ`, in which the chain of a brane comes back to `L`, is closed up to zeros of the vector
field.

## Main result

* `SkeinsOnBranes.BraneFamily.isOpen_off_crossing`: the points off `γ` where `ξ` is not zero.
* `SkeinsOnBranes.BraneFamily.isTransverse_iff_nodalMap`: transversality with `γ` and without it.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily σ IM M) {s : P}

/-- At the points of `γ` the chain is at the Lagrangian. -/
theorem chainMap_eq_of_mem_crossing {q : B.Chain × M} (h : q ∈ B.crossing s) :
    B.chainMap s q.1 = B.map s q.2 := by
  have hC : Continuous (B.chainMap s) :=
    B.contMDiff_chainMap.continuous.comp (continuous_const.prodMk continuous_id)
  exact closure_minimal (fun _ hp => hp.2.1) (isClosed_eq (hC.comp continuous_fst)
    ((B.isLagrangian s).1.contMDiff.continuous.comp continuous_snd)) h.2

/-- **The two conditions of transversality agree**: the boundary of a curve that is nowhere tangent
to the vector field misses `γ` exactly if the chain does not come back to its points. -/
theorem isTransverse_iff_nodalMap (u : NodalMap E X) :
    B.IsTransverse s u ↔ u.IsTransverse B s := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun p hp => ⟨⟨(h2 p hp.1).1, h1 hp.1, fun w hw => ?_⟩,
      fun m hm => ((h2 p hp.1).2 m hm).1⟩, fun p hp => h3 p hp.1⟩
    by_contra hw'
    obtain ⟨m, hm⟩ := h1 hp.1
    obtain ⟨h4, h5⟩ := (h2 p hp.1).2 m hm
    exact h5 w ⟨hw', subset_closure ⟨hw', hw.trans hm.symm, fun h0 => h4.ne_zero 1
      ((congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _))⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun p hp => ?_, fun p hp => h3 p ⟨hp, notMem_empty p⟩⟩
    obtain ⟨⟨h4, -, h5⟩, h6⟩ := h2 p ⟨hp, notMem_empty p⟩
    exact ⟨h4, fun m hm => ⟨h6 m hm, fun w hw =>
      hw.1 (h5 w ((B.chainMap_eq_of_mem_crossing hw).trans hm))⟩⟩

/-- The points off `γ` where the vector field is not zero form an open set. -/
theorem isOpen_off_crossing (s : P) :
    IsOpen {m | B.vectorField s m ≠ 0 ∧ ∀ w, (w, m) ∉ B.crossing s} := by
  have h0 : IsOpen {m | B.vectorField s m ≠ 0} := Manifold.isOpen_setOf_tangent_ne_zero
    (B.contMDiff_vectorField.continuous.comp (continuous_const.prodMk continuous_id))
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  have hR : ∀ w, B.chainMap s w = B.map s m → w ∈ range B.boundaryParam := fun w hw =>
    by_contra fun h => hm.2 w ⟨h, subset_closure ⟨h, hw, hm.1⟩⟩
  have h1 := (isProperMap_slice B.isProperMap_chainMap s).isClosedMap.eventually_nhds_fiber
    (p := fun w => w ∉ range B.boundaryParam → ∀ m, B.chainMap s w = B.map s m →
      B.vectorField s m = 0) (B.map s m) fun w hw => by
    obtain ⟨b, rfl⟩ := hR w hw
    exact B.eventually_vectorField_eq_zero s b
  filter_upwards [h0.mem_nhds hm.1, (B.isLagrangian s).1.contMDiff.continuous.continuousAt h1]
    with m' h2 h3
  refine ⟨h2, fun w hw => ?_⟩
  have h := B.chainMap_eq_of_mem_crossing hw
  exact h2 (h3 w h hw.1 m' h)

end SkeinsOnBranes.BraneFamily
