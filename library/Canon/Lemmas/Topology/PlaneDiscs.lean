/-
The argument principle off finitely many discs.
-/
import Canon.Lemmas.Topology.PlanePunctures

/-!
# Turning along a chain round finitely many discs

A function without zeros off finitely many disjoint open discs is carried along the radii to one
off their centres, so along a chain of curves without boundary that avoids the discs its logarithm
changes by the turnings on the rims times the windings about the centres.

## Main definitions

* `Complex.pushOut`: the retraction out of the discs.

## Main results

* `Complex.sum_logChange_eq_sum_mul_of_discs`: the argument principle off discs.
-/

open Set Metric Filter Topology
open scoped Real unitInterval

noncomputable section

namespace Complex

variable {S : Finset ℂ} {δ : ℝ}

/-- The points of the discs of radius `δ` about `S` pushed out to their rims along the radii. -/
def pushOut (S : Finset ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  z + ∑ q ∈ S, max 0 (δ / ‖z - q‖ - 1) • (z - q)

/-- Off the discs nothing moves. -/
theorem pushOut_eq_self {z : ℂ} (hδ : 0 < δ) (h : ∀ q ∈ S, δ ≤ ‖z - q‖) : pushOut S δ z = z := by
  rw [pushOut, Finset.sum_eq_zero, add_zero]
  intro q hq
  rw [max_eq_left (sub_nonpos.2 ((div_le_one₀ (hδ.trans_le (h q hq))).2 (h q hq))), zero_smul]

/-- In a disc the point goes to the rim along the radius. -/
theorem pushOut_eq {z q : ℂ} (hδ : 0 < δ) (hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → 2 * δ < ‖p - p'‖)
    (hq : q ∈ S) (hz : ‖z - q‖ ≤ δ) (hne : z ≠ q) :
    pushOut S δ z = q + (δ / ‖z - q‖) • (z - q) := by
  have hn : 0 < ‖z - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [pushOut, Finset.sum_eq_single_of_mem q hq fun p hp hpq => ?_,
    max_eq_right (sub_nonneg.2 ((one_le_div hn).2 hz))]
  · module
  · have h1 := hdisj p hp q hq hpq
    have h2 : ‖p - q‖ ≤ ‖z - p‖ + ‖z - q‖ :=
      (norm_sub_le_norm_sub_add_norm_sub p z q).trans (by rw [norm_sub_rev p z])
    have h3 : δ ≤ ‖z - p‖ := by linarith
    rw [max_eq_left (sub_nonpos.2 ((div_le_one₀ (hδ.trans_le h3)).2 h3)), zero_smul]

/-- The retraction is continuous off the centres. -/
theorem continuousOn_pushOut (S : Finset ℂ) (δ : ℝ) :
    ContinuousOn (pushOut S δ) (S : Set ℂ)ᶜ := by
  refine ContinuousOn.add continuousOn_id (continuousOn_finsetSum _ fun q hq => ?_)
  refine ContinuousOn.smul (f := fun z => max 0 (δ / ‖z - q‖ - 1)) (g := fun z => z - q) ?_
    (continuous_id.sub continuous_const).continuousOn
  refine ContinuousOn.sup (f := fun _ : ℂ => (0 : ℝ)) continuousOn_const
    (ContinuousOn.sub (f := fun z => δ / ‖z - q‖) (g := fun _ : ℂ => (1 : ℝ)) ?_
      continuousOn_const)
  exact continuousOn_const.div ((continuous_id.sub continuous_const).norm.continuousOn)
    fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 fun (e : z = q) => hz (e ▸ hq))

/-- **The argument principle off discs.** -/
theorem sum_logChange_eq_sum_mul_of_discs {U : Set ℂ} {c : ℂ} (hstar : StarConvex ℝ c U)
    (hc : c ∈ U) (hδ : 0 < δ) (hU : ∀ q ∈ S, closedBall q δ ⊆ U)
    (hUn : ∀ q ∈ S, U ∈ 𝓝 q) (hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → 2 * δ < ‖p - p'‖)
    {F : ℂ → ℂ} (hF : ContinuousOn F (U \ ⋃ q ∈ S, ball q δ))
    (h0 : ∀ z ∈ U \ ⋃ q ∈ S, ball q δ, F z ≠ 0) (m : ℂ → ℤ)
    (hm : ∀ q ∈ S, logChange (fun t => F (smallCircle q δ t)) = m q * (2 * π * Complex.I))
    {ι : Type*} [Fintype ι] (γ : ι → I → ℂ) (hγ : ∀ i, Continuous (γ i))
    (hmem : ∀ i t, γ i t ∈ U \ ⋃ q ∈ S, ball q δ)
    (hbd : ∀ l : ℂ → ℂ, ∑ i, (l (γ i 1) - l (γ i 0)) = 0) :
    ∑ i, logChange (fun t => F (γ i t)) =
      ∑ q ∈ S, (m q : ℂ) * ∑ i, logChange (fun t => γ i t - q) := by
  have hout : ∀ {z}, z ∈ U \ (S : Set ℂ) → pushOut S δ z ∈ U \ ⋃ q ∈ S, ball q δ := by
    intro z hz
    by_cases h : ∀ q ∈ S, δ ≤ ‖z - q‖
    · rw [pushOut_eq_self hδ h]
      exact ⟨hz.1, by simpa [mem_ball, dist_eq_norm] using h⟩
    · push Not at h
      obtain ⟨q, hq, hzq⟩ := h
      have hne : z ≠ q := fun e => hz.2 (e ▸ hq)
      rw [pushOut_eq hδ hdisj hq hzq.le hne]
      set p := q + (δ / ‖z - q‖) • (z - q)
      have hp : ‖p - q‖ = δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))]
      refine ⟨hU q hq (mem_closedBall_iff_norm.2 hp.le), ?_⟩
      simp only [mem_iUnion, mem_ball_iff_norm, not_exists, not_lt]
      intro q' hq'
      rcases eq_or_ne q' q with rfl | hqq
      · exact hp.ge
      · have := hdisj q' hq' q hq hqq
        have h2 := norm_sub_le_norm_sub_add_norm_sub q' p q
        rw [hp, norm_sub_rev q' p] at h2
        linarith
  have heq : ∀ {z}, z ∈ U \ ⋃ q ∈ S, ball q δ → F (pushOut S δ z) = F z := fun {z} hz => by
    rw [pushOut_eq_self hδ fun q hq => ?_]
    rw [← dist_eq_norm]
    exact not_lt.1 fun h => hz.2 (mem_biUnion hq h)
  have hoff : ∀ {z}, z ∈ U \ ⋃ q ∈ S, ball q δ → z ∈ U \ (S : Set ℂ) := fun {z} hz =>
    ⟨hz.1, fun hS => hz.2 (mem_biUnion hS (mem_ball_self hδ))⟩
  have key := sum_logChange_eq_sum_mul hstar hc S hUn (F := F ∘ pushOut S δ)
    (hF.comp ((continuousOn_pushOut S δ).mono fun z hz => hz.2) fun z hz => hout hz)
    (fun z hz => h0 _ (hout hz)) m (fun q hq => ?_) γ hγ (fun i t => hoff (hmem i t)) hbd
  · rw [← key]
    exact Finset.sum_congr rfl fun i _ => congrArg logChange (funext fun t => (heq (hmem i t)).symm)
  · filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
    rw [← hm q hq]
    refine congrArg logChange (funext fun t => congrArg F ?_)
    have hn := norm_smallCircle_sub q hr.1.le t
    have hne : smallCircle q r t ≠ q := fun e => by simp [e] at hn; linarith [hr.1]
    rw [pushOut_eq hδ hdisj hq (hn.trans_le hr.2) hne, hn, smallCircle, smallCircle,
      add_sub_cancel_left, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr.1.ne']

end Complex

end
