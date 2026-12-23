/-
A height that increases along a field does not fall along its trajectories.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Heights along trajectories

If a function `f` increases along the field `w` at every point of the slab `-δ < f < 0` where `w`
does not vanish, then a forward trajectory of `w` that starts at level zero never falls below it,
so it cannot tend to a point of negative height.

## Main results

* `IsMIntegralCurveOn.nonneg_comp_of_increases`: the height stays non-negative.
* `IsMIntegralCurveOn.nonneg_of_tendsto_of_increases`: the limit point has non-negative height.
-/

open scoped Manifold Topology
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {w : (x : M) → TangentSpace I x} {f : M → ℝ} {c : ℝ → M} {δ : ℝ}

/-- A forward trajectory starting at level zero keeps non-negative height, if the height increases
along the field in a slab below level zero. -/
theorem IsMIntegralCurveOn.nonneg_comp_of_increases (hc : IsMIntegralCurveOn c w (Ici 0))
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hδ : 0 < δ)
    (hinc : ∀ q, f q ∈ Ioo (-δ) 0 → w q ≠ 0 →
      0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f q (w q)))
    (h0 : 0 ≤ f (c 0)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f (c t) := by
  have hcont : ContinuousOn (f ∘ c) (Ici 0) :=
    hf.continuous.comp_continuousOn hc.continuousOn
  by_contra hneg
  rw [not_le] at hneg
  -- `t₀` is the last time before `t` at which the height is not negative.
  set Z : Set ℝ := Icc 0 t ∩ (f ∘ c) ⁻¹' Ici 0 with hZ
  have hZc : IsClosed Z :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZn : Z.Nonempty := ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hZb : BddAbove Z := ⟨t, fun s hs => hs.1.2⟩
  set t₀ := sSup Z
  obtain ⟨⟨ht₀, ht₀t⟩, hft₀⟩ : t₀ ∈ Z := hZc.csSup_mem hZn hZb
  have hft₀ : 0 ≤ f (c t₀) := hft₀
  have hlt : t₀ < t := lt_of_le_of_ne ht₀t fun h => not_lt.2 (h ▸ hft₀) hneg
  have hafter : ∀ s ∈ Ioc t₀ t, f (c s) < 0 := fun s hs => not_le.1 fun h =>
    not_le.2 hs.1 (le_csSup hZb ⟨⟨ht₀.trans hs.1.le, hs.2⟩, h⟩)
  -- Shortly after `t₀` the height is in the slab, so it does not fall.
  have hev : ∀ᶠ s in 𝓝[Ici 0] t₀, -δ < f (c s) :=
    (hcont t₀ ht₀).eventually (eventually_gt_nhds (show -δ < (f ∘ c) t₀ by
      show -δ < f (c t₀); linarith))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t₁ := min t (t₀ + ε / 2)
  have ht₁ : t₀ < t₁ := lt_min hlt (by linarith)
  have hmono : MonotoneOn (f ∘ c) (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hcont.mono fun s hs => ht₀.trans hs.1)
      (f' := fun s => (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f (c s) (w (c s)))) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I c s ((1 : ℝ →L[ℝ] ℝ).smulRight (w (c s))) :=
        (hc s (ht₀.trans hs.1.le)).hasMFDerivAt (Ici_mem_nhds (ht₀.trans_lt hs.1))
      have h2 := ((hf (c s)).hasMFDerivAt.comp s h1)
      rw [hasMFDerivAt_iff_hasFDerivAt] at h2
      set d : ℝ := (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f (c s) (w (c s))) with hd
      have h3 : HasFDerivAt (f ∘ c) ((1 : ℝ →L[ℝ] ℝ).smulRight d) s := by
        refine h2.congr_fderiv ?_
        refine ContinuousLinearMap.ext_ring ?_
        show mfderiv I 𝓘(ℝ, ℝ) f (c s) ((1 : ℝ) • w (c s)) = (1 : ℝ) • d
        rw [one_smul, one_smul]
      exact (hasDerivAt_iff_hasFDerivAt.2 h3).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      by_cases hw : w (c s) = 0
      · rw [hw, map_zero]; exact le_of_eq rfl
      · refine (hinc (c s) ⟨hsub ⟨?_, ht₀.trans hs.1.le⟩, ?_⟩ hw).le
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
          linarith [hs.2, min_le_right t (t₀ + ε / 2)]
        · exact hafter s ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩
  have hle : f (c t₀) ≤ f (c t₁) :=
    hmono (left_mem_Icc.2 ht₁.le) (right_mem_Icc.2 ht₁.le) ht₁.le
  linarith [hafter t₁ ⟨ht₁, min_le_left _ _⟩]

/-- The limit of a forward trajectory that starts at level zero has non-negative height, if the
height increases along the field in a slab below level zero. -/
theorem IsMIntegralCurveOn.nonneg_of_tendsto_of_increases (hc : IsMIntegralCurveOn c w (Ici 0))
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hδ : 0 < δ)
    (hinc : ∀ q, f q ∈ Ioo (-δ) 0 → w q ≠ 0 →
      0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f q (w q)))
    (h0 : 0 ≤ f (c 0)) {a : M} (ha : Tendsto c atTop (𝓝 a)) : 0 ≤ f a :=
  ge_of_tendsto ((hf.continuous.tendsto a).comp ha) <| (eventually_ge_atTop 0).mono fun _ ht =>
    hc.nonneg_comp_of_increases hf hδ hinc h0 ht
