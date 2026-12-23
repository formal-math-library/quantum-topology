/-
Products of paths which decay at both ends.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalPart
import Canon.Lemmas.MonopoleFloer.Signs.DecayingFramings
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# Products of paths

Paths which decay at both ends are square integrable sections over the cylinder.  Their products are
the integrals of the products at each time.  The velocities of trajectories are such paths.

## Main results

* `MonopoleFloer.velocity_mem_decayingPaths`: velocities decay at both ends.
* `MonopoleFloer.smul_mem_decayingPaths`: paths which are cut off in time.
* `FurtherProofs.MonopoleKnot.SliceDatum.inner_pathLp`: the products.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set UniformSpace
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

/-- **The velocity of a trajectory** decays at both ends. -/
theorem MonopoleFloer.velocity_mem_decayingPaths {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') :
    velocity γ ∈ decayingPaths Y := by
  refine gains_decayingPaths hu hu0 hq hγ hc hc' h₀ h₁ _
    (velocity_mem_weightedPaths hu hu0 hq hγ hc hc' h₀ h₁) ?_
  rw [pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1]
  exact zero_mem _

/-- **Smooth paths cut off in time** decay at both ends. -/
theorem MonopoleFloer.smul_mem_decayingPaths {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [CompactSpace Y] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {v : ExtendedPath Y}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (v p.1).1 p.2)
    (hv' : IsSmoothFamily fun t => (v t).2) : (fun t => χ t • v t) ∈ decayingPaths Y := by
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  have h0 (t : ℝ) (ht : R < |t|) : χ t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    simpa using ht.trans_le (mem_closedBall_zero_iff.1 (hR h))
  have h1 : Continuous fun p : ℝ × Y => |(χ p.1 • v p.1).1 p.2| + ‖(χ p.1 • v p.1).2.1 p.2‖ +
      ‖(χ p.1 • v p.1).2.2 p.2‖ := by
    have h2 := hχ.continuous.comp (continuous_fst (X := ℝ) (Y := Y))
    exact ((h2.mul hv.continuous).abs.add (h2.smul hv'.1.continuous).norm).add
      (h2.smul hv'.2.continuous).norm
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) R).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn h1.continuousOn
  have h2 (t : ℝ) (y : Y) :
      |(χ t • v t).1 y| + ‖(χ t • v t).2.1 y‖ + ‖(χ t • v t).2.2 y‖ ≤ |C| := by
    rcases lt_or_ge R |t| with ht | ht
    · simp [h0 t ht]
    · exact ((le_abs_self _).trans (hC (t, y) ⟨by simpa using ht, mem_univ y⟩)).trans
        (le_abs_self C)
  have h3 := hχ.contMDiff.comp (contMDiff_fst (M := ℝ) (N := Y) (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3))
  refine mem_decayingPaths_of_eq_zero (R := -R - 1) ⟨h3.smul hv, ⟨h3.smul hv'.1, h3.smul hv'.2⟩,
    ⟨1, one_pos, |C| * Real.exp R, fun t ht y => ?_⟩, fun r hr => ⟨|C|, fun t ht y => ?_⟩⟩
    fun t ht => ?_
  · rcases lt_or_ge R |t| with h | h
    · simpa [h0 t h] using by positivity
    · refine (h2 t y).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (abs_nonneg C) (Real.one_le_exp ?_)
      linarith [le_abs_self t]
  · exact (h2 t y).trans (le_mul_of_one_le_right (abs_nonneg C) (Real.one_le_exp (by nlinarith)))
  · rw [h0 t (by linarith [neg_le_abs t]), zero_smul]

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

private theorem pairLp_pathLp {v : ExtendedPath D.Slice} (hv : v ∈ decayingPaths D.Slice) :
    D.pairLp (D.pathLp v) = D.decayingSpaces.value ⟨v, hv⟩ := by
  rw [pathLp, dif_pos hv]
  exact D.pairLp.apply_symm_apply _

theorem pathLp_sub {v w : ExtendedPath D.Slice} (hv : v ∈ decayingPaths D.Slice)
    (hw : w ∈ decayingPaths D.Slice) : D.pathLp (v - w) = D.pathLp v - D.pathLp w := by
  refine D.pairLp.injective ?_
  rw [map_sub, pairLp_pathLp hv, pairLp_pathLp hw, pairLp_pathLp (sub_mem hv hw), ← map_sub]
  rfl

/-- **Products of paths** which decay at both ends. -/
theorem inner_pathLp {v w : ExtendedPath D.Slice} (hv : v ∈ decayingPaths D.Slice)
    (hw : w ∈ decayingPaths D.Slice) (h0 : ∀ t, (v t).1 = 0) :
    ⟪D.pathLp v, D.pathLp w⟫ = ∫ t, fieldInner D.frame (v t).2 (w t).2 := by
  rw [← inner_pairLp, pairLp_pathLp hv, pairLp_pathLp hw, ← D.pairs.sliceEquiv.inner_map_map,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const ⟨v, hv⟩,
    isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const ⟨w, hw⟩] with t h2 h3
  refine (congrArg₂ _ h2 h3).trans ?_
  simp only [Real.exp_zero, one_smul]
  refine (Completion.inner_coe _ _).trans ((D.sectionEquiv.inner_map_map _ _).trans ?_)
  rw [FrameFields.inner_def, fieldInner]
  refine integral_congr_ae (ae_of_all _ fun y => (inner_extendedSection (v t) (w t) y).trans ?_)
  simp [h0]

end FurtherProofs.MonopoleKnot.SliceDatum
