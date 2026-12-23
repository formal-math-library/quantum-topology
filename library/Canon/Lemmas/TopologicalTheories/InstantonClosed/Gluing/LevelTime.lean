/-
The time at which each path of a family falls through a level.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Times at a level

A strictly falling function which varies continuously with a parameter takes a level at a time
which depends continuously on the parameter, and differentiably where the function does and falls
with non-zero speed.  Translations in time act continuously on paths with the topology of uniform
convergence on compact sets.

## Main definitions and results

* `FarTopology.InstantonClosed.exists_levelTime`: the time.
* `FarTopology.InstantonClosed.continuousAt_levelTime`: its continuity.
* `FarTopology.InstantonClosed.hasDerivAt_levelTime`: its derivative.
* `FarTopology.InstantonClosed.timeTranslate`: translations of paths, continuous.
-/

open Set Filter Topology Asymptotics

noncomputable section

namespace FarTopology.InstantonClosed

/-- A continuous function takes every level strictly between its limits. -/
theorem exists_levelTime {f : ℝ → ℝ} (hc : Continuous f) {a b ℓ : ℝ}
    (hbot : Tendsto f atBot (𝓝 a)) (htop : Tendsto f atTop (𝓝 b)) (hℓ : ℓ ∈ Ioo b a) :
    ∃ t, f t = ℓ :=
  mem_range_of_exists_le_of_exists_ge hc
    ((htop.eventually (gt_mem_nhds hℓ.1)).exists.imp fun _ => le_of_lt)
    ((hbot.eventually (lt_mem_nhds hℓ.2)).exists.imp fun _ => le_of_lt)

/-- **The time at a level is continuous.** -/
theorem continuousAt_levelTime {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ} {τ : X → ℝ}
    {x₀ : X} {ℓ : ℝ} (h : ∀ᶠ x in 𝓝 x₀, StrictAnti (f x) ∧ f x (τ x) = ℓ)
    (hc : ∀ t, ContinuousAt (fun x => f x t) x₀) : ContinuousAt τ x₀ := by
  obtain ⟨h0, h0τ⟩ := h.self_of_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h, (hc a).eventually (lt_mem_nhds (h0τ.symm.trans_lt (h0 ha)))]
      with x ⟨hx, hxτ⟩ hxa
    exact hx.lt_iff_gt.1 (hxτ.trans_lt hxa)
  · filter_upwards [h, (hc b).eventually (gt_mem_nhds ((h0 hb).trans_eq h0τ))]
      with x ⟨hx, hxτ⟩ hxb
    exact hx.lt_iff_gt.1 (hxb.trans_eq hxτ.symm)

/-- **The derivative of the time at a level.** -/
theorem hasDerivAt_levelTime {f : ℝ × ℝ → ℝ} {τ : ℝ → ℝ} {r a b : ℝ}
    (hf : HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (r, τ r))
    (hb : b ≠ 0) (hτ : ContinuousAt τ r) (h : ∀ᶠ s in 𝓝 r, f (s, τ s) = f (r, τ r)) :
    HasDerivAt τ (-a / b) r := by
  have hlim : Tendsto (fun s => (s, τ s)) (𝓝 r) (𝓝 (r, τ r)) :=
    continuousAt_id.prodMk hτ
  have h1 : (fun s => a * (s - r) + b * (τ s - τ r)) =o[𝓝 r]
      fun s => ((s - r, τ s - τ r) : ℝ × ℝ) := by
    refine ((hasFDerivAt_iff_isLittleO.1 hf).comp_tendsto hlim).neg_left.congr' ?_ (by rfl)
    filter_upwards [h] with s hs
    simp [hs]
  have hbnd : (fun s => ((s - r, τ s - τ r) : ℝ × ℝ)) =O[𝓝 r] fun s => s - r := by
    refine IsBigO.of_bound (2 * |a| / |b| + 1) ?_
    filter_upwards [h1.bound (show 0 < |b| / 2 by positivity)] with s hs
    simp only [Real.norm_eq_abs, Prod.norm_def] at hs ⊢
    have hb' : 0 < |b| := abs_pos.2 hb
    have h2 : |b| * |τ s - τ r| ≤ |a| * |s - r| + |b| / 2 * max |s - r| |τ s - τ r| := by
      have := abs_add_le (a * (s - r) + b * (τ s - τ r)) (-(a * (s - r)))
      rw [abs_neg, add_neg_cancel_comm, abs_mul, abs_mul] at this
      linarith
    refine max_le (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_left (by positivity))) ?_
    rcases le_total |τ s - τ r| |s - r| with hle | hle
    · exact hle.trans (le_mul_of_one_le_left (abs_nonneg _)
        (le_add_of_nonneg_left (by positivity)))
    · rw [max_eq_right hle] at h2
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg (s - r)))
      rw [le_div_iff₀ hb']
      linarith
  refine hasDerivAt_iff_isLittleO.2 ((h1.trans_isBigO hbnd).const_mul_left b⁻¹ |>.congr_left
    fun s => ?_)
  simp only [smul_eq_mul]
  field_simp
  ring

variable {Z V : Type*} [TopologicalSpace Z] [TopologicalSpace V]

/-- The translate in time of a path. -/
def timeTranslate (c : ℝ) (F : C(ℝ × Z, V)) : C(ℝ × Z, V) :=
  F.comp ⟨fun p => (p.1 + c, p.2), (continuous_fst.add continuous_const).prodMk continuous_snd⟩

/-- The value of a translate. -/
@[simp]
theorem timeTranslate_apply (c : ℝ) (F : C(ℝ × Z, V)) (p : ℝ × Z) :
    timeTranslate c F p = F (p.1 + c, p.2) := rfl

/-- Translations compose. -/
theorem timeTranslate_timeTranslate (c d : ℝ) (F : C(ℝ × Z, V)) :
    timeTranslate c (timeTranslate d F) = timeTranslate (c + d) F := by
  ext p
  simp [add_assoc]

/-- The translation by zero. -/
@[simp]
theorem timeTranslate_zero (F : C(ℝ × Z, V)) : timeTranslate 0 F = F := by
  ext p
  simp

/-- **Translations act continuously.** -/
theorem continuous_timeTranslate [LocallyCompactSpace Z] :
    Continuous fun q : ℝ × C(ℝ × Z, V) => timeTranslate q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval.comp (Continuous.prodMk (continuous_snd.comp continuous_fst)
    (((continuous_fst.comp continuous_snd).add (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd)))

end FarTopology.InstantonClosed

end
