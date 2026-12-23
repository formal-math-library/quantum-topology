/-
Solutions for large perturbations are near the vacuum off the support of their limit currents.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentSupport
import Canon.Lemmas.SeibergWitten.MovingPath.LimitCurrentExists
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormExists
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# The vacuum at all times

Solutions for large moving fields have limit currents at bounded times, and also if we move them in
the time. If all these currents vanish off the zeros of a section, then off the zeros the solutions
are near the vacuum, at all times.

## Main result

* `SeibergWitten.MovingPath.eventually_isVacuumOff`: the vacuum at all times.
-/

open EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- Each sequence of times has a subsequence that stays bounded, or one that leaves all bounded
sets at one of the two ends. -/
private theorem exists_subseq_abs_sub_le (t : ℕ → ℝ) : ∃ (φ : ℕ → ℕ) (s : ℕ → ℝ) (R : ℝ),
    StrictMono φ ∧ (s = 0 ∨ Tendsto s atTop atBot ∨ Tendsto s atTop atTop) ∧
      ∀ᶠ n in atTop, |t (φ n) - s n| ≤ R := by
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq fun n => (t n : EReal)
  induction a with
  | bot => exact ⟨φ, t ∘ φ, 0, hφ, .inr (.inl (EReal.tendsto_coe_nhds_bot_iff.1 ha)), by simp⟩
  | coe a =>
    refine ⟨φ, 0, |a| + 1, hφ, .inl rfl, ?_⟩
    have h1 : Tendsto (fun n => |t (φ n)|) atTop (𝓝 |a|) := (EReal.tendsto_coe.1 ha).abs
    filter_upwards [h1.eventually_le_const (lt_add_one |a|)] with n hn
    simpa using hn
  | top => exact ⟨φ, t ∘ φ, 0, hφ, .inr (.inr (EReal.tendsto_coe_nhds_top_iff.1 ha)), by simp⟩

/-- The length of a vector, and its greatest entry. -/
private theorem sqrt_dotProduct_self_le (v : Fin 3 → ℝ) : √(v ⬝ᵥ v) ≤ 2 * ‖v‖ := by
  have h1 (i : Fin 3) : v i * v i ≤ ‖v‖ * ‖v‖ := (abs_mul_abs_self (v i)).ge.trans
    (mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm v i))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [dotProduct, Fin.sum_univ_three]
  linarith only [h1 0, h1 1, h1 2, mul_self_nonneg ‖v‖]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn in
/-- **The vacuum at all times**, from the limits of the solutions at bounded times and of those
which are moved in the time: off the zeros of `σ` the limit currents vanish. -/
theorem eventually_isVacuumOff {F : ℕ → ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {σ : ℝ → Y → ℍ[ℝ]}
    (h : ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      s = 0 ∨ Tendsto s atTop atBot ∨ Tendsto s atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        let F' n t := F (φ (ψ n)) (t + s (ψ n))
        let r' n := r (φ (ψ n))
        let z' n t := z (φ (ψ n)) (t + s (ψ n))
        ∃ (F₀ : ℝ → Y → Fin 3 → ℝ) (σ₀ : ℝ → Y → ℍ[ℝ]), IsLargeSequence he u F' F₀ r' z' ∧
          (Continuous fun p : ℝ × Y => σ₀ p.1 p.2) ∧ TendstoLocallyUniformly
            (fun n (p : ℝ × Y) => σ (p.1 + s (ψ n)) p.2) (fun p => σ₀ p.1 p.2) atTop ∧
          ∀ (U : Ultrafilter ℕ) (τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
            (T : PathForm Y →ₗ[ℝ] ℝ), (U : Filter ℕ) ≤ atTop →
            (∀ n, IsZeroForm he u (fun t => r' n • F' n t) (z' n) (τ n)) →
            TendsToCurrent e F₀ U τ T → IsPositiveCurrent e F₀ T →
              VanishesOn F₀ T {p | σ₀ p.1 p.2 ≠ 0}) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, IsVacuumOff (fun t => r n • F n t) σ (r n) δ fun t => (z n t).2 := by
  by_contra h1
  obtain ⟨φ₁, hφ₁, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
  simp only [IsVacuumOff, not_forall, not_le] at h2
  choose t y hσ hlt using h2
  obtain ⟨φ₂, s, R, hφ₂, hs, hR⟩ := exists_subseq_abs_sub_le t
  obtain ⟨ψ, hψ, F₀, σ₀, hF, hσ₀, hσσ, hT⟩ := h s (φ₁ ∘ φ₂) (hφ₁.comp hφ₂) hs
  set k : ℕ → ℕ := fun n => φ₂ (ψ n)
  -- the limit current
  let U : Ultrafilter ℕ := .of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  choose τ hτ using fun n => exists_isZeroForm hdir hn ((hF.smooth n).const_smul (r (φ₁ (k n))))
    (hF.isFlowOn n).1
  obtain ⟨T, hT1, hT2⟩ := hF.exists_isPositiveCurrent hdir hn hτ U hU
  have hT3 := hT U τ T hU hτ hT1 hT2
  -- the points where the spinor is short lie in a compact set off its support
  let A : Set (ℝ × Y) := Icc (-R) R ×ˢ univ ∩
    {p | δ / 2 ≤ ‖σ₀ p.1 p.2‖ ∧ δ / 4 ≤ ‖F₀ p.1 p.2‖}
  have hB : IsCompact (Icc (-R) R ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hA : IsCompact A := hB.inter_right ((isClosed_le continuous_const hσ₀.norm).inter
    (isClosed_le continuous_const hF.smooth_limit.continuous.norm))
  have h3 := hF.eventually_le_norm_sq hdir hn hτ U hU hT1 (O := {p | δ / 4 < ‖σ₀ p.1 p.2‖})
    (isOpen_lt continuous_const hσ₀.norm) (fun θ hθ hθ0 hθ1 => hT3 θ hθ (fun p hp => ?_) hθ1) hA
    (fun p hp => (by linarith only [hδ] : δ / 4 < δ / 2).trans_le hp.2.1)
    (fun p hp h4 => by
      have h5 := hp.2.2
      rw [h4, norm_zero] at h5
      linarith only [hδ, h5]) hδ
  · have h4 := (hψ.tendsto_atTop.eventually hR).and
      ((hF.tendsto_strength.eventually_gt_atTop 0).and
        ((hF.eventually_norm_sub_le hB (ε := δ / 4) (by positivity)).and
          (Metric.tendstoUniformlyOn_iff.1
            ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB).1
              hσσ.tendstoLocallyUniformlyOn) (δ / 2) (by positivity))))
    obtain ⟨n, h5, h6, h7, h8, h9⟩ := (h3.and (hU h4)).exists
    let p : ℝ × Y := (t (k n) - s (ψ n), y (k n))
    let v : Fin 3 → ℝ := F (φ₁ (k n)) (t (k n)) (y (k n))
    have hp : p ∈ Icc (-R) R ×ˢ (univ : Set Y) := ⟨abs_le.1 h6, trivial⟩
    have ht : p.1 + s (ψ n) = t (k n) := sub_add_cancel _ _
    have hr : 0 < r (φ₁ (k n)) := h7
    have h10 : ‖(z (φ₁ (k n)) (t (k n))).2 (y (k n))‖ ^ 2 + δ * r (φ₁ (k n)) <
        r (φ₁ (k n)) * √(v ⬝ᵥ v) := by
      refine (hlt (k n)).trans_eq ?_
      change √((r (φ₁ (k n)) • v) ⬝ᵥ (r (φ₁ (k n)) • v)) = _
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
    have h11 : ‖v - F₀ p.1 p.2‖ ≤ δ / 4 := by
      have h12 := h8 p hp
      rwa [ht] at h12
    have h12 : dist (σ₀ p.1 p.2) (σ (t (k n)) (y (k n))) < δ / 2 := by
      have h13 := h9 p hp
      rwa [ht] at h13
    have h13 := h5 p ⟨hp, ?_, ?_⟩
    · rw [ht] at h13
      exact h13.not_gt h10
    · rw [dist_eq_norm] at h12
      linarith only [hσ (k n), h12, norm_sub_norm_le (σ (t (k n)) (y (k n))) (σ₀ p.1 p.2),
        norm_sub_rev (σ (t (k n)) (y (k n))) (σ₀ p.1 p.2)]
    · have h14 : δ < √(v ⬝ᵥ v) := by
        refine lt_of_mul_lt_mul_left ?_ hr.le
        rw [mul_comm]
        exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt h10
      linarith only [h14, h11, sqrt_dotProduct_self_le v, norm_sub_norm_le v (F₀ p.1 p.2)]
  · have h4 : θ.closedSupport ⊆ {q | δ / 4 ≤ ‖σ₀ q.1 q.2‖} := by
      refine closure_minimal (fun q hq => ?_) (isClosed_le continuous_const hσ₀.norm)
      by_contra h5
      exact hq (Prod.mk_eq_zero.2 (hθ0 q fun h6 : δ / 4 < ‖σ₀ q.1 q.2‖ => h5 h6.le))
    exact norm_pos_iff.1 ((by positivity : 0 < δ / 4).trans_le (h4 hp))

end SeibergWitten.MovingPath
