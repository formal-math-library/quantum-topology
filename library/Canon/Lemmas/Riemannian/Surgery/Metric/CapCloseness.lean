/-
The surgered metric is close to the standard cap.
-/
import Canon.Lemmas.Riemannian.Surgery.Metric.Gluing
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData

/-!
# The surgered metric as a cap

A metric close to the cylinder on a long shell, in the scale invariant norms of necks, gives after
surgery a metric close to the standard cap on a long ball, with as many derivatives as wanted, and
its scalar curvature on the unit ball is bounded by a universal constant.

* `Riemannian.MetricSurgery.exists_surgered_close`: closeness to the cap, as in surgery caps.
* `Riemannian.MetricSurgery.exists_scal_surgered_le`: the bound of the scalar curvature.
-/

open scoped ContDiff Topology
open Filter Set Metric

set_option maxSynthPendingDepth 5

namespace Riemannian.MetricSurgery

open StandardCap
open Coord (Space)
open Surgery (shell jetScal cylinder cylinder_apply)

variable {a b : ℝ}

/-- The difference between the surgered metric and the cap. -/
theorem surgered_sub_capCoord {n : ℕ} (a b : ℝ)
    (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    (fun z => surgered a b g z - capCoord z) =
      fun z => (weight a b z * capFactor z) • (g z - cylinder z) :=
  funext fun _ => add_sub_cancel_left _ _

/-- **The surgered metric is a cap**: for every quality `δ` there is a quality `δ'` of the neck
such that a metric `δ'`-close to the cylinder on the shell of width `1/δ'` gives a metric that is
`δ`-close to the standard cap on the ball of radius `exp (1/δ)`. -/
theorem exists_surgered_close {n : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (V : Set (Space n)),
      IsMetricOn g V → shell n δ'⁻¹ ⊆ V →
      (∀ j : ℕ, (j : ℝ) ≤ δ'⁻¹ → ∀ x ∈ shell n δ'⁻¹,
        ‖x‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => g z - cylinder z) x‖ ≤ δ') →
      IsMetricOn (surgered a b g) (Metric.ball 0 (Real.exp δ'⁻¹)) ∧
      ∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space n) (Real.exp δ⁻¹),
        (1 + ‖x‖) ^ (2 + j) *
          ‖iteratedFDeriv ℝ j (fun z => surgered a b g z - capCoord z) x‖ ≤ δ := by
  set N := ⌊δ⁻¹⌋₊
  have hS : IsCompact {z : Space n | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 4} := by
    refine isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const))
      ((isBounded_closedBall (x := (0 : Space n)) (r := 2)).subset fun z hz => ?_)
    rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z, hz.2]
  obtain ⟨C, hC, hCb⟩ := exists_norm_smul_le (F := Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (μ := fun z : Space n => weight a b z * capFactor z)
    ((contDiff_weight a b).mul contDiff_capFactor) hS N
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hsa1 : √a < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  set K := 3 ^ (2 + N) * C * ((√a) ^ (2 + N))⁻¹ + 2 ^ (2 + N) with hK
  have hK0 : 0 < K := by positivity
  set L := |Real.log (√a)| + 1 with hL
  refine ⟨min δ (min (δ / K) (1 / L)), lt_min hδ (lt_min (by positivity) (by positivity)),
    min_le_left _ _, fun g V hg hV hclose => ?_⟩
  set δ' := min δ (min (δ / K) (1 / L))
  have hδ' : 0 < δ' := lt_min hδ (lt_min (by positivity) (by positivity))
  have hle : δ⁻¹ ≤ δ'⁻¹ := inv_anti₀ hδ' (min_le_left _ _)
  have hlen : Real.exp (-δ'⁻¹) < √a := by
    rw [← Real.exp_log hsa, Real.exp_lt_exp]
    have : L ≤ δ'⁻¹ := (le_inv_comm₀ (by positivity) hδ').2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (one_div L).le))
    linarith [neg_abs_le (Real.log (√a)), abs_nonneg (Real.log (√a))]
  have hshell : ∀ x : Space n, a ≤ ‖x‖ ^ 2 → ‖x‖ < Real.exp δ'⁻¹ → x ∈ shell n δ'⁻¹ :=
    fun x hx hx' => ⟨hlen.trans_le ((Real.sqrt_le_left (norm_nonneg x)).2 hx), hx'⟩
  have hm := isMetricOn_surgered hab hg
  have hdom : Metric.ball (0 : Space n) (Real.exp δ'⁻¹) ⊆ {z | ‖z‖ ^ 2 < a} ∪ (V ∩ {0}ᶜ) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rcases lt_or_ge (‖x‖ ^ 2) a with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hV (hshell x h hx), fun (h0 : x = 0) => by simp [h0] at h; linarith⟩
  refine ⟨⟨Metric.isOpen_ball, hm.contDiffOn.mono hdom, hm.symm, fun z hz => hm.pos z (hdom hz)⟩,
    fun j hj x hx => ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hjN : j ≤ N := Nat.le_floor hj
  have hδK : δ' * K ≤ δ :=
    (le_div_iff₀ hK0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hK1 : 0 ≤ 3 ^ (2 + N) * C * ((√a) ^ (2 + N))⁻¹ := by positivity
  rw [surgered_sub_capCoord]
  rcases lt_or_ge (‖x‖ ^ 2) a with hxa | hxa
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (eventually_of_mem
      ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hxa)
      fun z (hz : ‖z‖ ^ 2 < a) => show _ = (fun _ => (0 : Space n →L[ℝ] Space n →L[ℝ] ℝ)) z by
        simp [weight_of_le hab hz.le]) j).eq_of_nhds]
    simp [hδ.le]
  have hxs := hshell x hxa (hx.trans_le (Real.exp_le_exp.2 hle))
  have hxV := hV hxs
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hxa; linarith
  have hxn : √a ≤ ‖x‖ := (Real.sqrt_le_left (norm_nonneg x)).2 hxa
  rcases le_or_gt (‖x‖ ^ 2) 4 with hx4 | hx4
  · have hbd : ∀ k ≤ N, ‖iteratedFDeriv ℝ k (fun z => g z - cylinder z) x‖ ≤
        δ' * ((√a) ^ (2 + N))⁻¹ := fun k hk => by
      have h := hclose k ((show (k : ℝ) ≤ δ⁻¹ from
        (Nat.cast_le.2 hk).trans (Nat.floor_le (inv_nonneg.2 hδ.le))).trans hle) x hxs
      have hpow : (√a) ^ (2 + N) ≤ ‖x‖ ^ (2 + k) :=
        (pow_le_pow_of_le_one hsa.le hsa1.le (by omega)).trans (pow_le_pow_left₀ hsa.le hxn _)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h)
    have hW : IsOpen (V ∩ ({0}ᶜ : Set (Space n))) := hg.isOpen.inter isOpen_compl_singleton
    have h := hCb _ _ hW ((hg.contDiffOn.mono inter_subset_left).sub
      (contDiffOn_cylinder.mono inter_subset_right)) x ⟨hxa, hx4⟩ ⟨hxV, hx0⟩ _ hbd j hjN
    have h3 : (1 + ‖x‖) ^ (2 + j) ≤ 3 ^ (2 + N) := by
      refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith [norm_nonneg x]
    calc _ ≤ 3 ^ (2 + N) * (C * (δ' * ((√a) ^ (2 + N))⁻¹)) :=
          mul_le_mul h3 h (norm_nonneg _) (by positivity)
      _ = δ' * (3 ^ (2 + N) * C * ((√a) ^ (2 + N))⁻¹) := by ring
      _ ≤ δ' * K := mul_le_mul_of_nonneg_left (by linarith [pow_pos (show (0 : ℝ) < 2 from two_pos) (2 + N)]) hδ'.le
      _ ≤ δ := hδK
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (eventually_of_mem
      ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hx4)
      fun z (hz : 4 < ‖z‖ ^ 2) => show _ = g z - cylinder z by
        rw [capFactor, exp_logFactor_of_one_le (by linarith), weight_of_ge hab (by linarith),
          one_mul, mul_inv_cancel₀ (by linarith), one_smul]) j).eq_of_nhds]
    have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by nlinarith [norm_nonneg x]
    calc _ ≤ 2 ^ (2 + j) * (‖x‖ ^ (2 + j) *
          ‖iteratedFDeriv ℝ j (fun z => g z - cylinder z) x‖) := by
          rw [← mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) (norm_nonneg _)
      _ ≤ 2 ^ (2 + N) * δ' := by
          refine mul_le_mul (pow_le_pow_right₀ one_le_two (by omega))
            (hclose j (hj.trans hle) x hxs) (by positivity) (by positivity)
      _ ≤ δ' * K := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) hδ'.le
      _ ≤ δ := hδK

/-- **The scalar curvature of a new cap is bounded**: there are a universal bound and a closeness
on the annulus that gives it on the closed unit ball. -/
theorem exists_scal_surgered_le (ha : 0 < a) (hab : a < b) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (V : Set (Space 3)),
      IsMetricOn g V → {z : Space 3 | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ⊆ V →
      (∀ z : Space 3, a ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ 1 → ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun w => g w - cylinder w) z‖ ≤ δ) →
      ∀ x : Space 3, ‖x‖ ^ 2 ≤ 1 → Coord.scal (surgered a b g) x ≤ C := by
  have hS : IsCompact {z : Space 3 | ‖z‖ ^ 2 ≤ 1} := by
    refine isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_norm.pow 2) continuous_const)
      ((isBounded_closedBall (x := (0 : Space 3)) (r := 1)).subset fun z hz => ?_)
    rw [mem_closedBall, dist_zero_right]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hz
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    ((Coord.contDiffOn_scal isMetricOn_capCoord).continuousOn.mono (subset_univ _))
  obtain ⟨η, hη, hstab⟩ := Surgery.exists_forall_scal_mem isMetricOn_capCoord hS (subset_univ _)
    (isOpen_Iio (a := C + 1)) fun z hz => mem_Iio.2 (by
      linarith [(Real.norm_eq_abs _).symm.le.trans (hC z hz),
        le_abs_self (Coord.scal capCoord z)])
  obtain ⟨B, hB, hBb⟩ := exists_norm_smul_le (F := Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ)
    (μ := fun z : Space 3 => weight a b z * capFactor z)
    ((contDiff_weight a b).mul contDiff_capFactor) hS 2
  refine ⟨C + 1, η / (B + 1), by positivity, fun g V hg hV hclose x hx => ?_⟩
  have hm := isMetricOn_surgered hab hg
  rcases lt_or_ge (‖x‖ ^ 2) a with hxa | hxa
  · refine (mem_Iio.1 (hstab _ x _ hx (Or.inl hxa) hm fun j _ => ?_)).le
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (eventually_of_mem
      ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hxa)
      fun w (hw : ‖w‖ ^ 2 < a) => show _ = (fun _ => (0 : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ)) w by
        simp [surgered_of_le hab hw.le]) j).eq_of_nhds]
    simp [hη.le]
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hxa; linarith
  set W := V ∩ ({0}ᶜ : Set (Space 3))
  have hWo : IsOpen W := hg.isOpen.inter isOpen_compl_singleton
  have hxW : x ∈ W := ⟨hV ⟨hxa, hx⟩, hx0⟩
  have hw : ContDiffOn ℝ ∞ (fun w => g w - cylinder w) W :=
    (hg.contDiffOn.mono inter_subset_left).sub (contDiffOn_cylinder.mono inter_subset_right)
  have hlt : B * (η / (B + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith), mul_comm η]
    exact mul_le_mul_of_nonneg_right (lt_add_one B).le hη.le
  refine (mem_Iio.1 (hstab _ x _ hx (Or.inr hxW) hm fun j hj => ?_)).le
  rw [surgered_sub_capCoord]
  exact (hBb _ W hWo hw x hx hxW _ (hclose x hxa hx) j hj).trans hlt

end Riemannian.MetricSurgery
