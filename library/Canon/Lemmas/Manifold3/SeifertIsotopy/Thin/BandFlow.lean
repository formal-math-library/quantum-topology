/-
A regular value of a smooth height has a band with a unit-speed flow.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# The band of a regular value

On a closed manifold every regular value of a smooth function has a band on which a smooth global
flow raises the function at unit speed.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsBandFlow`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isBandFlow`
-/

open Set Function Topology
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A flow along which the height grows at unit speed in the band of width `δ` about `t`. -/
structure IsBandFlow {M : Type*} [TopologicalSpace M] (h : M → ℝ) (Θ : ℝ → M → M) (t δ : ℝ) :
    Prop where
  pos : 0 < δ
  continuous : Continuous fun p : ℝ × M => Θ p.1 p.2
  map_zero : ∀ x, Θ 0 x = x
  map_add : ∀ a b x, Θ (a + b) x = Θ a (Θ b x)
  height : ∀ s x, |h x - t| ≤ δ → |h x + s - t| ≤ δ → h (Θ s x) = h x + s

/-- A function with slope one near a point grows linearly near it. -/
theorem eventually_eq_add_sub {f : ℝ → ℝ} {q : ℝ} (h : ∀ᶠ r in 𝓝 q, HasDerivAt f 1 r) :
    ∀ᶠ r in 𝓝 q, f r = f q + (r - q) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine Metric.eventually_nhds_iff_ball.2 ⟨ρ, hρ, fun r hr => ?_⟩
  have hd : ∀ v ∈ Metric.ball q ρ, HasDerivAt (fun v => f v - v) 0 v := fun v hv =>
    ((hball v hv).fun_sub (hasDerivAt_id' v)).congr_deriv (sub_self _)
  have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball q ρ).isPreconnected
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) hr (Metric.mem_ball_self hρ)
  linarith

/-- A function with slope one inside an interval grows linearly there. -/
theorem eq_add_of_slope_one {f : ℝ → ℝ} (hf : Continuous f) {t δ s : ℝ}
    (hd : ∀ r, |f r - t| ≤ δ → HasDerivAt f 1 r) (h0 : |f 0 - t| < δ)
    (hs : |f 0 + s - t| < δ) : f s = f 0 + s := by
  have hint : ∀ r ∈ uIcc 0 s, |f 0 + r - t| < δ := fun r hr => by
    rw [abs_lt] at h0 hs ⊢
    rcases Set.mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hev : ∀ q, |f q - t| < δ → ∀ᶠ r in 𝓝 q, f r = f q + (r - q) := fun q hq =>
    eventually_eq_add_sub <|
      (((hf.sub (continuous_const (y := t))).abs).continuousAt.eventually (gt_mem_nhds hq)).mono
        fun r hr => hd r (le_of_lt hr)
  set Z : Set ℝ := {r | f r = f 0 + r}
  have hcl : IsClosed Z := isClosed_eq hf (continuous_const.add continuous_id)
  refine interior_subset (s := Z) (isPreconnected_uIcc.subset_left_of_subset_union isOpen_interior
    hcl.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun q hq => ?_)
    ⟨0, left_mem_uIcc, ?_⟩ (right_mem_uIcc (a := (0 : ℝ)) (b := s)))
  · by_cases h : q ∈ Z
    · refine Or.inl (mem_interior_iff_mem_nhds.2 ((hev q (h ▸ hint q hq)).mono fun r hr => ?_))
      show f r = f 0 + r
      rw [hr, h]
      ring
    · exact Or.inr h
  · refine mem_interior_iff_mem_nhds.2 ((hev 0 h0).mono fun r hr => ?_)
    show f r = f 0 + r
    rw [hr, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A regular value has a band with a smooth unit-speed flow.** -/
theorem exists_isBandFlow [T2Space M] [CompactSpace M] {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {t : ℝ} (ht : ∀ x, h x = t → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (Θ : ℝ → M → M) (δ : ℝ), IsBandFlow h Θ t δ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      ∀ x, |h x - t| ≤ δ → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0 := by
  obtain ⟨δ₁, hδ₁, -, hreg⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hh
    (δ₀ := 1) one_pos ((isClosed_Icc.preimage hh.continuous).isCompact) ht
  set K : Set M := {x | |h x - t| ≤ δ₁}
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one (K := K) hh
    (isClosed_le ((hh.continuous.sub continuous_const).abs) continuous_const) hreg
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow hY isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨Θ, δ₁ / 2, ⟨half_pos hδ₁, hΘ.continuous, h0, hadd, fun s x hx hs => ?_⟩, hΘ,
    fun x hx => hreg x (by linarith)⟩
  have hd : ∀ r, |h (Θ r x) - t| ≤ δ₁ → HasDerivAt (fun r => h (Θ r x)) 1 r := fun r hr => by
    have hc := ((hh.mdifferentiableAt (by simp)).hasMFDerivAt).comp r (hint x r)
    rw [hasMFDerivAt_iff_hasFDerivAt] at hc
    refine hasDerivAt_iff_hasFDerivAt.2 (hc.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
    show mfderiv I 𝓘(ℝ, ℝ) h (Θ r x) ((1 : ℝ) • Y (Θ r x)) = (1 : ℝ) • (1 : ℝ)
    rw [one_smul, one_smul]
    exact hY1 _ hr
  have hc : Continuous fun r => h (Θ r x) :=
    hh.continuous.comp (hΘ.continuous.comp (continuous_id.prodMk continuous_const))
  have := eq_add_of_slope_one hc hd (s := s) (by simp only [h0]; linarith)
    (by simp only [h0]; linarith)
  simpa [h0] using this

end Manifold3.SeifertIsotopy.Thin
