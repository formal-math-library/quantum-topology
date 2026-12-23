/-
A continuous family of increasing maps of `[-1, 1]` with prescribed values at two moving nodes.
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real

/-!
# Fibre maps with prescribed nodes

Given continuous functions `p`, `q`, `d` on a space `X` with values in `[0, 1)`, where `p` and
`q` vanish exactly where `d` does, there is a continuous map `ψ : X × ℝ → ℝ` which is strictly
increasing on every fibre `{x} × [-1, 1]`, fixes `-1`, `0` and `1`, and takes `p x` to `d x` and
`-q x` to `-d x`. On `[0, 1]` the fibre map is piecewise linear with the one node `p x ↦ d x`,
and on `[-1, 0]` with the one node `-q x ↦ -d x`; the nodes may run into `0`, where the slope of
the first piece is undetermined, and the family stays continuous there.

* `MarkedSurface.fibreNode`: the piecewise linear map of `[0, 1]` with node `p ↦ d`.
* `MarkedSurface.continuous_mul_div_of_le`: a product `d * (a / p)` with `0 ≤ a ≤ p` is
  continuous when `d` vanishes wherever `p` does.
* `MarkedSurface.exists_fibreMap_nodes`: the family of fibre maps.
-/

open Set Filter Topology

namespace MarkedSurface

/-- For `0 < p < 1`, the piecewise linear map of `[0, 1]` which is linear on `[0, p]` and on
`[p, 1]` and takes `0`, `p`, `1` to `0`, `d`, `1`. For `p = 0` the first piece is absent and the
map is `s ↦ (1 - d) * s`, the identity when `d = 0`. -/
noncomputable def fibreNode (p d s : ℝ) : ℝ :=
  d * (min s p / p) + (1 - d) * (max (s - p) 0 / (1 - p))

/-- The piecewise linear map with node `p ↦ d` takes `0` to `0`. -/
theorem fibreNode_zero {p : ℝ} (hp : 0 ≤ p) (d : ℝ) : fibreNode p d 0 = 0 := by
  simp [fibreNode, min_eq_left hp, max_eq_right (neg_nonpos.2 hp)]

/-- The piecewise linear map with node `p ↦ d` takes `p` to `d`, also for `p = 0` when `d = 0`
there. -/
theorem fibreNode_node {p d : ℝ} (hpd : p = 0 → d = 0) : fibreNode p d p = d := by
  by_cases h : p = 0
  · simp [fibreNode, h, hpd h]
  · simp [fibreNode, div_self h]

/-- The piecewise linear map with node `p ↦ d` takes `1` to `1`. -/
theorem fibreNode_one {p d : ℝ} (hp1 : p < 1) (hpd : p = 0 → d = 0) : fibreNode p d 1 = 1 := by
  have h1 : 1 - p ≠ 0 := by linarith
  by_cases h : p = 0
  · simp [fibreNode, h, hpd h]
  · simp [fibreNode, min_eq_right hp1.le, max_eq_left (sub_nonneg.2 hp1.le), div_self h,
      div_self h1]

/-- The piecewise linear map with node `p ↦ d` is strictly increasing on `[0, 1]` when
`0 ≤ p < 1`, `0 ≤ d < 1` and `d` vanishes only if `p` does. -/
theorem fibreNode_strictMonoOn {p d : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hd : 0 ≤ d) (hd1 : d < 1)
    (hdp : d = 0 → p = 0) : StrictMonoOn (fibreNode p d) (Icc 0 1) := by
  intro s hs t _ hst
  have hA : d * (min s p / p) ≤ d * (min t p / p) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_min_right p hst.le) hp) hd
  have hB : (1 - d) * (max (s - p) 0 / (1 - p)) ≤ (1 - d) * (max (t - p) 0 / (1 - p)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (max_le_max_right 0 (by linarith)) (by linarith)) (by linarith)
  rcases lt_or_ge s p with hsp | hps
  · have hp' : 0 < p := hs.1.trans_lt hsp
    have hd' : 0 < d := lt_of_le_of_ne hd fun h => hp'.ne' (hdp h.symm)
    have hlt : d * (min s p / p) < d * (min t p / p) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
        (by rw [min_eq_left hsp.le]; exact lt_min hst hsp) hp') hd'
    unfold fibreNode
    linarith
  · have hlt : (1 - d) * (max (s - p) 0 / (1 - p)) < (1 - d) * (max (t - p) 0 / (1 - p)) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
        (by rw [max_eq_left (by linarith)]; exact lt_max_of_lt_left (by linarith))
        (by linarith)) (by linarith)
    unfold fibreNode
    linarith

/-- A product `d * (a / p)` of real functions is continuous when `0 ≤ a ≤ p` and `d` vanishes
wherever `p` does: at such a point the quotient, which lies in `[0, 1]`, need not be continuous,
and the product tends to `0` with `d`. -/
theorem continuous_mul_div_of_le {Y : Type*} [TopologicalSpace Y] {d a p : Y → ℝ}
    (hd : Continuous d) (ha : Continuous a) (hp : Continuous p) (ha0 : ∀ y, 0 ≤ a y)
    (hap : ∀ y, a y ≤ p y) (hpd : ∀ y, p y = 0 → d y = 0) :
    Continuous fun y => d y * (a y / p y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  by_cases h : p y₀ = 0
  · have h0 : d y₀ * (a y₀ / p y₀) = 0 := by rw [hpd y₀ h, zero_mul]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (E := ℝ) (a := fun y => |d y|) (fun y => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |a y / p y| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (ha0 y) ((ha0 y).trans (hap y)))]
        exact div_le_one_of_le₀ (hap y) ((ha0 y).trans (hap y))
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    · simpa [hpd y₀ h] using hd.abs.tendsto y₀
  · exact hd.continuousAt.mul (ha.continuousAt.div hp.continuousAt h)

/-- The piecewise linear maps with node `p ↦ d` depend continuously on `p`, `d` and the point,
as long as `0 ≤ p < 1`, the point is not negative and `d` vanishes wherever `p` does. -/
theorem continuous_fibreNode {Y : Type*} [TopologicalSpace Y] {p d s : Y → ℝ}
    (hp : Continuous p) (hd : Continuous d) (hs : Continuous s) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∀ y, p y < 1) (hs0 : ∀ y, 0 ≤ s y) (hpd : ∀ y, p y = 0 → d y = 0) :
    Continuous fun y => fibreNode (p y) (d y) (s y) := by
  unfold fibreNode
  refine (continuous_mul_div_of_le hd (hs.min hp) hp (fun y => le_min (hs0 y) (hp0 y))
    (fun y => min_le_right _ _) hpd).add ((continuous_const.sub hd).mul ?_)
  exact (((hs.sub hp).max continuous_const)).div (continuous_const.sub hp)
    fun y => by linarith [hp1 y]

/-- **Fibre maps with prescribed nodes.** For continuous `p`, `q`, `d` with values in `[0, 1)`,
where `p` and `q` vanish exactly where `d` does, there is a continuous `ψ : X × ℝ → ℝ` that is
strictly increasing on each fibre `{x} × [-1, 1]`, fixes `-1`, `0`, `1` and takes `p x` to `d x`
and `-q x` to `-d x`. -/
theorem exists_fibreMap_nodes {X : Type*} [TopologicalSpace X] {p q d : X → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hd : Continuous d)
    (hp0 : ∀ x, 0 ≤ p x ∧ p x < 1) (hq0 : ∀ x, 0 ≤ q x ∧ q x < 1)
    (hd0 : ∀ x, 0 ≤ d x ∧ d x < 1) (hpd : ∀ x, p x = 0 ↔ d x = 0)
    (hqd : ∀ x, q x = 0 ↔ d x = 0) :
    ∃ ψ : X × ℝ → ℝ, Continuous ψ ∧
      (∀ x, StrictMonoOn (fun r => ψ (x, r)) (Icc (-1 : ℝ) 1)) ∧
      (∀ x, ψ (x, -1) = -1) ∧ (∀ x, ψ (x, 1) = 1) ∧ (∀ x, ψ (x, 0) = 0) ∧
      (∀ x, ψ (x, p x) = d x) ∧ ∀ x, ψ (x, -q x) = -d x := by
  refine ⟨fun z => fibreNode (p z.1) (d z.1) (max z.2 0) - fibreNode (q z.1) (d z.1) (max (-z.2) 0),
    ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (continuous_fibreNode (hp.comp continuous_fst) (hd.comp continuous_fst)
      (continuous_snd.max continuous_const) (fun y => (hp0 y.1).1) (fun y => (hp0 y.1).2)
      (fun y => le_max_right _ _) fun y => (hpd y.1).1).sub
      (continuous_fibreNode (hq.comp continuous_fst) (hd.comp continuous_fst)
      (continuous_snd.neg.max continuous_const) (fun y => (hq0 y.1).1) (fun y => (hq0 y.1).2)
      (fun y => le_max_right _ _) fun y => (hqd y.1).1)
  · intro r₁ hr₁ r₂ hr₂ h
    have hF := fibreNode_strictMonoOn (hp0 x).1 (hp0 x).2 (hd0 x).1 (hd0 x).2 (hpd x).2
    have hG := fibreNode_strictMonoOn (hq0 x).1 (hq0 x).2 (hd0 x).1 (hd0 x).2 (hqd x).2
    have m₁ : max r₁ 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le hr₁.2 zero_le_one⟩
    have m₂ : max r₂ 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le hr₂.2 zero_le_one⟩
    have n₁ : max (-r₁) 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_right _ _, max_le (by linarith [hr₁.1]) zero_le_one⟩
    have n₂ : max (-r₂) 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_right _ _, max_le (by linarith [hr₂.1]) zero_le_one⟩
    have hm : max r₁ 0 ≤ max r₂ 0 := max_le_max_right 0 h.le
    have hn : max (-r₂) 0 ≤ max (-r₁) 0 := max_le_max_right 0 (neg_le_neg h.le)
    have h1 := hF.monotoneOn m₁ m₂ hm
    have h2 := hG.monotoneOn n₂ n₁ hn
    rcases lt_or_ge 0 r₂ with h0 | h0
    · have h3 := hF m₁ m₂ (by rw [max_eq_left h0.le]; exact max_lt h h0)
      simp only
      linarith
    · have h3 := hG n₂ n₁ (by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; exact neg_lt_neg h)
      simp only
      linarith
  · simp [fibreNode_zero (hp0 x).1, fibreNode_one (hq0 x).2 (hqd x).1]
  · simp [fibreNode_zero (hq0 x).1, fibreNode_one (hp0 x).2 (hpd x).1]
  · simp [fibreNode_zero (hq0 x).1, fibreNode_zero (hp0 x).1]
  · simp [max_eq_left (hp0 x).1, max_eq_right (neg_nonpos.2 (hp0 x).1), fibreNode_zero (hq0 x).1,
      fibreNode_node (hpd x).1]
  · simp [max_eq_left (hq0 x).1, max_eq_right (neg_nonpos.2 (hq0 x).1), fibreNode_zero (hp0 x).1,
      fibreNode_node (hqd x).1]

end MarkedSurface
