/-
The rate at which the profile of a model knot solution reaches the pole.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique
import Mathlib.Analysis.Convex.Deriv

/-!
# The profile near the edge

The square of the distance `w` of a profile from `log s · t₀` is convex, as the force is monotone,
and tends to zero at zero, so `w = O(√s)`.  The equation then gives `w'' = O(s^(-3/2))` and so
`w' = O(s^(-1/2))`.

## Main results

* `KapustinWitten.KnotEstimate.exists_profile_rates`: the three rates.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology RealInnerProductSpace

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- An exponential is close to one by its argument, up to its largest value. -/
theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  rcases le_total 0 x with h0 | h0
  · have h2 := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h0)), abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le,
      show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 h0)), abs_of_nonpos h0]
    nlinarith [Real.one_le_exp (neg_nonneg.2 h0)]

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w w' w'' : ℝ → V}

/-- A curve with `⟪w, w''⟫ ≥ 0` that tends to zero at zero is `O(√s)` there. -/
theorem norm_le_mul_sqrt_of_inner_nonneg
    (hd : ∀ s, 0 < s → HasDerivAt w (w' s) s ∧ HasDerivAt w' (w'' s) s)
    (hpos : ∀ s, 0 < s → 0 ≤ ⟪w s, w'' s⟫) (hlim : Tendsto w (𝓝[>] 0) (𝓝 0)) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) : ‖w s‖ ≤ ‖w 1‖ * √s := by
  set f : ℝ → ℝ := fun s => ⟪w s, w s⟫ with hf_def
  have hf1 : ∀ s, 0 < s → HasDerivAt f (2 * ⟪w s, w' s⟫) s := fun s hs =>
    ((hd s hs).1.inner ℝ (hd s hs).1).congr_deriv (by rw [real_inner_comm (w s) (w' s)]; ring)
  have hf2 : ∀ s, 0 < s → HasDerivAt (fun s => 2 * ⟪w s, w' s⟫)
      (2 * (⟪w s, w'' s⟫ + ⟪w' s, w' s⟫)) s := fun s hs =>
    ((hd s hs).1.inner ℝ (hd s hs).2).const_mul 2
  have hconv : ConvexOn ℝ (Ioi 0) f := convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (fun s hs => (hf1 s hs).continuousAt.continuousWithinAt)
    (f' := fun s => 2 * ⟪w s, w' s⟫) (f'' := fun s => 2 * (⟪w s, w'' s⟫ + ⟪w' s, w' s⟫))
    (fun x hx => (hf1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hf2 x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => by
      have := hpos x (interior_subset hx)
      have := real_inner_self_nonneg (x := w' x)
      positivity
  have hl : Tendsto (fun ε => (1 - s) / (1 - ε) * f ε + (s - ε) / (1 - ε) * f 1) (𝓝[>] 0)
      (𝓝 (s * f 1)) := by
    have h0 : Tendsto (fun ε => f ε) (𝓝[>] 0) (𝓝 0) := by
      simpa [f] using Tendsto.inner (𝕜 := ℝ) hlim hlim
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := ((tendsto_const_nhds (x := 1 - s)).div (hε.const_sub 1) (by norm_num)).mul h0 |>.add
      (((hε.const_sub s).div (hε.const_sub 1) (by norm_num)).mul_const (f 1))
    simpa using this
  have hle : f s ≤ s * f 1 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with ε hε
    have h1 : ε < 1 := hε.2.trans_le hs1
    have h1' := (sub_pos.2 h1).ne'
    refine le_of_eq_of_le (congrArg f ?_) (hconv.2 (mem_Ioi.2 hε.1) (mem_Ioi.2 one_pos)
      (div_nonneg (by linarith) (by linarith) : 0 ≤ (1 - s) / (1 - ε))
      (div_nonneg (by linarith [hε.2]) (by linarith) : 0 ≤ (s - ε) / (1 - ε))
      (by rw [← add_div, div_eq_one_iff_eq h1']; ring))
    simp only [smul_eq_mul]
    field_simp
    ring
  simp only [f, real_inner_self_eq_norm_sq] at hle
  rw [← Real.sqrt_sq (norm_nonneg (w s)), ← Real.sqrt_sq (norm_nonneg (w 1)),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hle.trans_eq (mul_comm _ _))

/-- A curve of order `√s` with second derivative of order `√s / s²` has first derivative of order
`√s / s`. -/
theorem norm_deriv_le_of_bounds
    (hd : ∀ s, 0 < s → HasDerivAt w (w' s) s ∧ HasDerivAt w' (w'' s) s) {M B : ℝ} (hM : 0 ≤ M)
    (hB0 : 0 ≤ B) (hsq : ∀ s, 0 < s → s ≤ 1 → ‖w s‖ ≤ M * √s)
    (hB : ∀ s, 0 < s → s ≤ 1 → ‖w'' s‖ ≤ B * (√s / s ^ 2)) {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ 1 / 2) : ‖w' s‖ ≤ (3 * M + 2 * B) * (√s / s) := by
  have hpos' : ∀ r ∈ Icc s (2 * s), 0 < r ∧ r ≤ 1 := fun r hr =>
    ⟨hs.trans_le hr.1, hr.2.trans (by linarith)⟩
  have h2s : √(2 * s) ≤ 2 * √s := by
    rw [Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩)
      (Real.sqrt_nonneg s)
  have h1 : ∀ r ∈ Icc s (2 * s), ‖w' r - w' s‖ ≤ 2 * B * (√s / s ^ 2) * s := fun r hr => by
    refine ((convex_Icc s (2 * s)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 2 * B * (√s / s ^ 2))
      (fun x hx => (hd x (hpos' x hx).1).2.hasDerivWithinAt) (fun x hx => ?_)
      (left_mem_Icc.2 (by linarith)) hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · refine (hB x (hpos' x hx).1 (hpos' x hx).2).trans ?_
      rw [mul_comm 2 B, mul_assoc B 2, ← mul_div_assoc 2]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
        ((Real.sqrt_le_sqrt hx.2).trans h2s) (pow_pos hs 2)
        (pow_le_pow_left₀ hs.le hx.1 2)) hB0
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr.1)]; linarith [hr.2]
  have h2 := (convex_Icc s (2 * s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => w r - r • w' s) (C := 2 * B * (√s / s ^ 2) * s)
    (fun x hx => ((hd x (hpos' x hx).1).1.sub
      ((hasDerivAt_id' x).smul_const _)).hasDerivWithinAt)
    (fun r hr => by rw [one_smul]; exact h1 r hr) (left_mem_Icc.2 (by linarith))
    (right_mem_Icc.2 (by linarith))
  rw [show w (2 * s) - (2 * s) • w' s - (w s - s • w' s) = w (2 * s) - w s - s • w' s by module,
    Real.norm_eq_abs, show 2 * s - s = s by ring, abs_of_pos hs,
    show 2 * B * (√s / s ^ 2) * s * s = 2 * B * √s by field_simp] at h2
  have h3 : ‖s • w' s‖ ≤ (3 * M + 2 * B) * √s := by
    have := norm_le_norm_add_norm_sub' (s • w' s) (w (2 * s) - w s)
    have := norm_sub_rev (s • w' s) (w (2 * s) - w s)
    have := norm_sub_le (w (2 * s)) (w s)
    have := (hsq _ (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left h2s hM)
    have := hsq s hs (by linarith)
    linarith
  rw [norm_smul, Real.norm_of_nonneg hs.le] at h3
  rw [← mul_div_assoc, le_div_iff₀ hs, mul_comm]
  exact h3

end Calculus

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}

/-- **The rates.**  A solution of the profile equation that is asymptotic to `log s · t₀` differs
from it by `O(√s)`, and its first two derivatives by one and two powers less. -/
theorem exists_profile_rates (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (D : RootData G t H e Λ m h) {q : ℝ → Matrix n n ℂ}
    (hq : ∀ s, 0 < s → q s ∈ knotTorus G t ∧ DifferentiableAt ℝ q s ∧
      HasDerivAt (deriv q) (rootForce e Λ h (q s)) s)
    (hlim : Tendsto (fun s => q s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0)) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ‖q s - Real.log s • t 0‖ ≤ C * √s ∧
      ‖deriv q s - s⁻¹ • t 0‖ ≤ C * (√s / s) ∧
      ‖rootForce e Λ h (q s) + (s ^ 2)⁻¹ • t 0‖ ≤ C * (√s / s ^ 2) := by
  let _ := Gauge.frobeniusInner n
  set w : ℝ → Matrix n n ℂ := fun s => q s - Real.log s • t 0 with hw_def
  set w' : ℝ → Matrix n n ℂ := fun s => deriv q s - s⁻¹ • t 0 with hw'_def
  set w'' : ℝ → Matrix n n ℂ := fun s => rootForce e Λ h (q s) + (s ^ 2)⁻¹ • t 0 with hw''_def
  have hd : ∀ s, 0 < s → HasDerivAt w (w' s) s ∧ HasDerivAt w' (w'' s) s := fun s hs =>
    ⟨(hq s hs).2.1.hasDerivAt.sub ((Real.hasDerivAt_log hs.ne').smul_const (t 0)),
      ((hq s hs).2.2.sub ((hasDerivAt_inv hs.ne').smul_const (t 0))).congr_deriv (by
        rw [hw''_def, neg_smul, sub_neg_eq_add])⟩
  have ht0 : t 0 ∈ knotTorus G t := mem_knotTorus.2 ⟨Submodule.subset_span (ht.1 0), rfl⟩
  have hwV : ∀ s, 0 < s → w s ∈ knotTorus G t := fun s hs =>
    sub_mem (hq s hs).1 (Submodule.smul_mem _ _ ht0)
  have hforce : ∀ s, 0 < s → w'' s = ∑ a, ((s ^ 2)⁻¹ * (‖e a‖ ^ 2 / 2) *
      (1 - Real.exp (-2 * Λ a (w s)))) • h a := fun s hs => by
    have hexp : ∀ a, Real.exp (-2 * Λ a (q s)) = (s ^ 2)⁻¹ * Real.exp (-2 * Λ a (w s)) :=
      fun a => by
        rw [show q s = w s + Real.log s • t 0 by simp [w], map_add, map_smul, D.degree,
          smul_eq_mul, mul_one, mul_add, Real.exp_add, mul_comm]
        congr 1
        rw [show -2 * Real.log s = -(Real.log (s ^ 2)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_neg, Real.exp_log (pow_pos hs 2)]
    simp only [w'', rootForce, hexp]
    rw [← sum_vector_eq hG ht D, Finset.smul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  have hpos : ∀ s, 0 < s → 0 ≤ ⟪w s, w'' s⟫ := fun s hs => by
    rw [hforce s hs, inner_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [real_inner_smul_right, real_inner_comm,
      show inner ℝ (h a) (w s) = Λ a (w s) from D.vector a _ (hwV s hs)]
    have : 0 ≤ (1 - Real.exp (-2 * Λ a (w s))) * Λ a (w s) := by
      rcases le_total 0 (Λ a (w s)) with h0 | h0
      · exact mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) h0
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.one_le_exp (by linarith))) h0
    rw [mul_assoc]
    exact mul_nonneg (by positivity) this
  have hsq : ∀ s, 0 < s → s ≤ 1 → ‖w s‖ ≤ ‖w 1‖ * √s := fun s hs hs1 =>
    norm_le_mul_sqrt_of_inner_nonneg hd hpos hlim hs hs1
  -- the second derivative
  set M := ‖w 1‖
  set B := ∑ a, ‖e a‖ ^ 2 / 2 * ‖h a‖ * (2 * ‖h a‖ * M * Real.exp (2 * ‖h a‖ * M))
  have hM : 0 ≤ M := norm_nonneg _
  have hB : ∀ s, 0 < s → s ≤ 1 → ‖w'' s‖ ≤ B * (√s / s ^ 2) := by
    intro s hs hs1
    rw [hforce s hs, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have hx : |-2 * Λ a (w s)| ≤ 2 * ‖h a‖ * M * √s := by
      rw [abs_mul, ← show ⟪h a, w s⟫ = Λ a (w s) from D.vector a _ (hwV s hs), abs_neg, abs_two,
        mul_assoc 2, mul_assoc 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hsq s hs hs1) (norm_nonneg _))) zero_le_two
    have hx' : |1 - Real.exp (-2 * Λ a (w s))| ≤
        2 * ‖h a‖ * M * √s * Real.exp (2 * ‖h a‖ * M) := by
      rw [abs_sub_comm]
      refine (abs_exp_sub_one_le_mul _).trans (mul_le_mul hx (Real.exp_le_exp.2 (hx.trans ?_))
        (Real.exp_pos _).le ((abs_nonneg _).trans hx))
      exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 hs1)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (s ^ 2)⁻¹ * (‖e a‖ ^ 2 / 2))]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by positivity))
      (norm_nonneg _)).trans_eq ?_
    ring
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => by positivity
  -- the first derivative
  clear_value B M
  refine ⟨B + 3 * M + B * 2, by linarith, fun s hs hs2 => ⟨?_, ?_, ?_⟩⟩
  · exact (hsq s hs (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.sqrt_nonneg s))
  · exact (norm_deriv_le_of_bounds hd hM hB0 hsq hB hs hs2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (hB s hs (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end KapustinWitten.KnotEstimate

end
