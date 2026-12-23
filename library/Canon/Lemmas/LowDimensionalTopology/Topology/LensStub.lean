/-
A lens absorbs a cylinder under its floor.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.CylinderPush
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A stub under a lens

The lens with the cylinder of height one under its floor is carried onto the lens by a map that
keeps every meridian plane and fixes the top, so that the stub disappears.

## Main definitions and results

* `LowDimensionalTopology.LensStub.body`, `absorb`, `absorb_facts`, `absorb_injOn`, `exists_absorb_eq`.
-/

open Set Metric
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology.LensStub

/-- The lens with the cylinder under its floor. -/
def body : Set (ℂ × ℝ) := {p | -1 ≤ p.2 ∧ ‖p.1‖ ≤ 1 ∧ ‖p.1‖ + p.2 ≤ 1}

theorem isCompact_body : IsCompact body := by
  refine IsCompact.of_isClosed_subset ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_ fun p hp => ⟨mem_closedBall_zero_iff.2 hp.2.1,
      hp.1, by linarith [hp.2.2, norm_nonneg p.1]⟩
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le ((continuous_norm.comp continuous_fst).add continuous_snd) continuous_const))

/-- The factor of the radius. -/
def factor (r v : ℝ) : ℝ := 1 / 2 + max 0 ((2 * r + v - 1) / (2 * r))

/-- **The map absorbing the stub.** -/
def absorb (p : ℂ × ℝ) : ℂ × ℝ :=
  (factor ‖p.1‖ p.2 • p.1, min ((p.2 + 1) / 2) (1 - ‖p.1‖))

/-- The radius after absorbing. -/
theorem norm_absorb {p : ℂ × ℝ} (hp : p ∈ body) :
    ‖(absorb p).1‖ = max (‖p.1‖ / 2) ((3 * ‖p.1‖ + p.2 - 1) / 2) := by
  have hf : 0 ≤ factor ‖p.1‖ p.2 := by
    have := le_max_left 0 ((2 * ‖p.1‖ + p.2 - 1) / (2 * ‖p.1‖))
    rw [factor]
    linarith
  rw [absorb, norm_smul, Real.norm_of_nonneg hf]
  rcases (norm_nonneg p.1).eq_or_lt' with h | h
  · rw [h, mul_zero, zero_div, max_eq_left (by linarith [hp.2.2])]
  rw [factor, add_mul, max_mul_of_nonneg _ _ h.le, zero_mul]
  rw [show (2 * ‖p.1‖ + p.2 - 1) / (2 * ‖p.1‖) * ‖p.1‖ = (2 * ‖p.1‖ + p.2 - 1) / 2 by field_simp]
  rw [← max_add_add_left]
  congr 1 <;> ring

theorem continuousOn_absorb : ContinuousOn absorb body := by
  refine ContinuousOn.prodMk (fun p hp => ?_) (by fun_prop)
  rcases eq_or_ne p.1 0 with h | h
  · show Filter.Tendsto _ _ (nhds _)
    rw [show (fun x : ℂ × ℝ => factor ‖x.1‖ x.2 • x.1) p = 0 by simp [h]]
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp (h ▸
      (continuous_fst.continuousWithinAt (s := body) (x := p)).tendsto))
    filter_upwards [self_mem_nhdsWithin] with q hq
    show ‖(absorb q).1‖ ≤ ‖q.1‖
    rw [norm_absorb hq]
    exact max_le (half_le_self (norm_nonneg _)) (by linarith [hq.2.2])
  · have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 h
    have hd : ContinuousAt (fun q : ℂ × ℝ => (2 * ‖q.1‖ + q.2 - 1) / (2 * ‖q.1‖)) p :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero hn)
    exact ((continuousAt_const.add (continuousAt_const.max hd)).smul
      continuousAt_fst).continuousWithinAt

/-- The body goes into the lens, its top is fixed, and only the side and the bottom meet the
floor. -/
theorem absorb_facts {p : ℂ × ℝ} (hp : p ∈ body) :
    (0 ≤ (absorb p).2 ∧ ‖(absorb p).1‖ + (absorb p).2 ≤ 1) ∧
      (‖p.1‖ + p.2 = 1 → absorb p = p) ∧
      ((absorb p).2 = 0 ↔ ‖p.1‖ = 1 ∨ p.2 = -1) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h0 := norm_nonneg p.1
  refine ⟨⟨le_min (by linarith) (by linarith), ?_⟩, fun h => ?_, ?_⟩
  · rw [norm_absorb ⟨h1, h2, h3⟩]
    have ha := min_le_left ((p.2 + 1) / 2) (1 - ‖p.1‖)
    have hb := min_le_right ((p.2 + 1) / 2) (1 - ‖p.1‖)
    show max _ _ + min _ _ ≤ 1
    rcases max_choice (‖p.1‖ / 2) ((3 * ‖p.1‖ + p.2 - 1) / 2) with he | he <;> rw [he] <;> linarith
  · refine Prod.ext ?_ ((min_eq_right (by linarith)).trans (by linarith))
    rcases h0.eq_or_lt' with hz | hz
    · simp [absorb, norm_eq_zero.1 hz]
    · show factor ‖p.1‖ p.2 • p.1 = p.1
      rw [factor, show 2 * ‖p.1‖ + p.2 - 1 = ‖p.1‖ by linarith,
        max_eq_right (by positivity), show ‖p.1‖ / (2 * ‖p.1‖) = 1 / 2 by field_simp]
      norm_num
  · show min _ _ = 0 ↔ _
    constructor
    · intro h
      rcases min_choice ((p.2 + 1) / 2) (1 - ‖p.1‖) with he | he <;> rw [he] at h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h) <;> rw [h]
      · exact (min_eq_right (by linarith)).trans (sub_self 1)
      · exact (min_eq_left (by linarith)).trans (by norm_num)

/-- The map is one to one. -/
theorem absorb_injOn : InjOn absorb body := by
  intro p hp q hq h
  have hn : ‖(absorb p).1‖ = ‖(absorb q).1‖ := by rw [h]
  rw [norm_absorb hp, norm_absorb hq] at hn
  have hv : min ((p.2 + 1) / 2) (1 - ‖p.1‖) = min ((q.2 + 1) / 2) (1 - ‖q.1‖) := congrArg Prod.snd h
  have hrv : ‖p.1‖ = ‖q.1‖ ∧ p.2 = q.2 := by
    rcases le_total (2 * ‖p.1‖ + p.2) 1 with a | a <;>
      rcases le_total (2 * ‖q.1‖ + q.2) 1 with b | b
    all_goals
      first
      | rw [max_eq_left (by linarith : (3 * ‖p.1‖ + p.2 - 1) / 2 ≤ ‖p.1‖ / 2),
          min_eq_left (by linarith : (p.2 + 1) / 2 ≤ 1 - ‖p.1‖)] at *
      | rw [max_eq_right (by linarith : ‖p.1‖ / 2 ≤ (3 * ‖p.1‖ + p.2 - 1) / 2),
          min_eq_right (by linarith : 1 - ‖p.1‖ ≤ (p.2 + 1) / 2)] at *
      first
      | rw [max_eq_left (by linarith : (3 * ‖q.1‖ + q.2 - 1) / 2 ≤ ‖q.1‖ / 2),
          min_eq_left (by linarith : (q.2 + 1) / 2 ≤ 1 - ‖q.1‖)] at *
      | rw [max_eq_right (by linarith : ‖q.1‖ / 2 ≤ (3 * ‖q.1‖ + q.2 - 1) / 2),
          min_eq_right (by linarith : 1 - ‖q.1‖ ≤ (q.2 + 1) / 2)] at *
      constructor <;> linarith
  refine Prod.ext ?_ hrv.2
  have hf : 0 < factor ‖p.1‖ p.2 := add_pos_of_pos_of_nonneg one_half_pos (le_max_left _ _)
  have h1 : factor ‖p.1‖ p.2 • p.1 = factor ‖q.1‖ q.2 • q.1 := congrArg Prod.fst h
  rw [← hrv.1, ← hrv.2] at h1
  exact smul_right_injective ℂ hf.ne' h1

/-- It covers the lens. -/
theorem exists_absorb_eq {y : ℂ × ℝ} (h0 : 0 ≤ y.2) (h1 : ‖y.1‖ + y.2 ≤ 1) :
    ∃ p ∈ body, absorb p = y := by
  obtain ⟨z, w⟩ := y
  simp only at h0 h1
  have hn := norm_nonneg z
  have key : ∀ r v : ℝ, (r, v) ∈ {q : ℝ × ℝ | 0 ≤ q.1} → -1 ≤ v → r ≤ 1 → r + v ≤ 1 →
      max (r / 2) ((3 * r + v - 1) / 2) = ‖z‖ → min ((v + 1) / 2) (1 - r) = w →
      ∃ p ∈ body, absorb p = (z, w) := by
    intro r v hr hv1 hr1 hrv hmax hmin
    replace hr : (0 : ℝ) ≤ r := hr
    have hp : (((r / ‖z‖) • z : ℂ), v) ∈ body ∧ ‖((r / ‖z‖) • z : ℂ)‖ = r := by
      have hnorm : ‖((r / ‖z‖) • z : ℂ)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hn)]
        rcases hn.eq_or_lt' with h | h
        · rw [h, mul_zero]
          refine le_antisymm hr ?_
          linarith [(le_max_left (r / 2) ((3 * r + v - 1) / 2)).trans_eq hmax]
        · exact div_mul_cancel₀ _ h.ne'
      exact ⟨⟨hv1, hnorm.trans_le hr1, (congrArg (· + v) hnorm).trans_le hrv⟩, hnorm⟩
    refine ⟨_, hp.1, Prod.ext ?_ ((congrArg (fun t => min ((v + 1) / 2) (1 - t)) hp.2).trans hmin)⟩
    show factor _ v • (r / ‖z‖) • z = z
    rw [smul_smul]
    rcases hn.eq_or_lt' with h | h
    · simp [norm_eq_zero.1 h]
    have hm := norm_absorb hp.1
    simp only [absorb, norm_smul, hp.2, hmax, Real.norm_of_nonneg
      (show 0 ≤ factor r v from add_nonneg one_half_pos.le (le_max_left _ _))] at hm
    rw [hp.2, mul_div_assoc', hm, div_self h.ne', one_smul]
  rcases le_total (2 * ‖z‖ + w) 1 with h | h
  · refine key (2 * ‖z‖) (2 * w - 1) (show (0 : ℝ) ≤ 2 * ‖z‖ by positivity) (by linarith)
      (by linarith) (by linarith) ?_ ?_
    · rw [max_eq_left (by linarith)]
      ring
    · rw [min_eq_left (by linarith)]
      ring
  · refine key (1 - w) (2 * ‖z‖ + 1 - 3 * (1 - w)) (show (0 : ℝ) ≤ 1 - w by linarith) (by linarith)
      (by linarith) (by linarith) ?_ ?_
    · rw [max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (by linarith)]
      ring

end LowDimensionalTopology.LensStub

end
