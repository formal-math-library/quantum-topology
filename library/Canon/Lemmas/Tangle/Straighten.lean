import Canon.Lemmas.Tangle.Gluing
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Straightening the ends of a tangle

A tangle whose arcs are not tangent to the top and bottom faces of the box at their end points
can be deformed, with fixed end points, into a tangle with straight ends in the sense of
`TangleB.HasStraightEnds`: near each of its two end points every arc is then a vertical segment
run at constant velocity (`TangleB.exists_fixedEndIsotopic_hasStraightEnds`).

The deformation pulls the horizontal position of each arc, near its two ends and by a cut-off
function of the parameter of the arc, onto the vertical line through the end point
(`TangleB.Curve.pull`), without changing the heights.  As the velocity is not horizontal near the
end points, the height is a parameter along the end pieces, so the pulled arcs stay embedded.
A change of parametrisation then makes the height an affine function of the parameter near the
end points.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Pulling an arc onto the vertical lines through its end points -/

namespace Curve

/-- A smooth cut-off function: it is `1` up to the time `η` and `0` from the time `2 η` on. -/
noncomputable def endBump (η t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t / η - 1)

/-- The cut-off function is `1` up to the time `η`. -/
theorem endBump_of_le {η t : ℝ} (hη : 0 < η) (ht : t ≤ η) : endBump η t = 1 := by
  have h : t / η - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hη]
    exact ht
  rw [endBump, Real.smoothTransition.zero_of_nonpos h, sub_zero]

/-- The cut-off function vanishes from the time `2 η` on. -/
theorem endBump_of_ge {η t : ℝ} (hη : 0 < η) (ht : 2 * η ≤ t) : endBump η t = 0 := by
  have h : 1 ≤ t / η - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hη]
    linarith
  rw [endBump, Real.smoothTransition.one_of_one_le h, sub_self]

/-- The cut-off function is nonnegative. -/
theorem endBump_nonneg (η t : ℝ) : 0 ≤ endBump η t :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The cut-off function is at most `1`. -/
theorem endBump_le_one (η t : ℝ) : endBump η t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- The cut-off function is smooth. -/
theorem contDiff_endBump (η : ℝ) : ContDiff ℝ ∞ (endBump η) :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const η).sub contDiff_const))

/-- The curve `γ` with its horizontal position pulled, by the proportion `u`, onto the vertical
line through `γ 0` for the times up to `η` and onto the vertical line through `γ 1` for the
times from `1 - η` on; the pull fades out between the times `η` and `2 η` from either end, and
the heights do not change. -/
noncomputable def pull (γ : ℝ → ℝ × ℝ × ℝ) (u η t : ℝ) : ℝ × ℝ × ℝ :=
  ((γ t).1 + u * endBump η t * ((γ 0).1 - (γ t).1) +
      u * endBump η (1 - t) * ((γ 1).1 - (γ t).1),
    (1 - u * endBump η t - u * endBump η (1 - t)) * (γ t).2.1, (γ t).2.2)

variable {γ : ℝ → ℝ × ℝ × ℝ} {u η t : ℝ}

/-- The pulled curve is smooth, jointly in the time and a parameter on which the proportion
depends smoothly. -/
theorem contDiff_pull (hγ : ContDiff ℝ ∞ γ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (η : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => pull γ (r p.1) η p.2 := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2).1 := contDiff_fst.comp (hγ.comp contDiff_snd)
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2).2.1 :=
    contDiff_fst.comp (contDiff_snd.comp (hγ.comp contDiff_snd))
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (hγ.comp contDiff_snd))
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.1 := hr.comp contDiff_fst
  have hb₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => endBump η p.2 :=
    (contDiff_endBump η).comp contDiff_snd
  have hb₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => endBump η (1 - p.2) :=
    (contDiff_endBump η).comp (contDiff_const.sub contDiff_snd)
  exact ((hx.add ((hu.mul hb₀).mul (contDiff_const.sub hx))).add
    ((hu.mul hb₁).mul (contDiff_const.sub hx))).prodMk
    ((((contDiff_const.sub (hu.mul hb₀)).sub (hu.mul hb₁)).mul hy).prodMk hz)

/-- The pulled curve is smooth. -/
theorem contDiff_pull_right (hγ : ContDiff ℝ ∞ γ) (u η : ℝ) : ContDiff ℝ ∞ (pull γ u η) :=
  (contDiff_pull hγ (contDiff_const (c := u)) η).comp (contDiff_prodMk_right (0 : ℝ))

/-- With proportion `0` nothing is pulled. -/
theorem pull_zero_left (γ : ℝ → ℝ × ℝ × ℝ) (η t : ℝ) : pull γ 0 η t = γ t := by
  ext <;> simp [pull]

/-- Away from its two ends the curve is not pulled. -/
theorem pull_of_mid (hη : 0 < η) (h1 : 2 * η ≤ t) (h2 : t ≤ 1 - 2 * η) : pull γ u η t = γ t := by
  rw [pull, endBump_of_ge hη h1, endBump_of_ge hη (by linarith)]
  ext <;> simp

/-- In the first half of the time the curve is only pulled towards its initial point. -/
theorem pull_of_le (hη : 0 < η) (h4 : 4 * η ≤ 1) (ht : t ≤ 1 / 2) :
    pull γ u η t = ((γ t).1 + u * endBump η t * ((γ 0).1 - (γ t).1),
      (1 - u * endBump η t) * (γ t).2.1, (γ t).2.2) := by
  rw [pull, endBump_of_ge hη (show 2 * η ≤ 1 - t by linarith)]
  ext <;> simp

/-- In the second half of the time the curve is only pulled towards its final point. -/
theorem pull_of_ge (hη : 0 < η) (h4 : 4 * η ≤ 1) (ht : 1 / 2 ≤ t) :
    pull γ u η t = ((γ t).1 + u * endBump η (1 - t) * ((γ 1).1 - (γ t).1),
      (1 - u * endBump η (1 - t)) * (γ t).2.1, (γ t).2.2) := by
  rw [pull, endBump_of_ge hη (show 2 * η ≤ t by linarith)]
  ext <;> simp

/-- The pulled curve starts where the curve starts, if this is in the plane `y = 0`. -/
theorem pull_zero (hη : 0 < η) (h4 : 4 * η ≤ 1) (h0 : (γ 0).2.1 = 0) : pull γ u η 0 = γ 0 := by
  rw [pull_of_le hη h4 (by norm_num), endBump_of_le hη hη.le]
  ext <;> simp [h0]

/-- The pulled curve ends where the curve ends, if this is in the plane `y = 0`. -/
theorem pull_one (hη : 0 < η) (h4 : 4 * η ≤ 1) (h1 : (γ 1).2.1 = 0) : pull γ u η 1 = γ 1 := by
  rw [pull_of_ge hη h4 (by norm_num), sub_self, endBump_of_le hη hη.le]
  ext <;> simp [h1]

/-- A point of the pulled curve at a time of `[0, 1]` is the point of the curve, or it lies in
one of the two end zones and is then as close to the end point as the point of the curve. -/
theorem pull_zone {ρ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hη : 0 < η) (h4 : 4 * η ≤ 1)
    (h0 : (γ 0).2.1 = 0) (h1 : (γ 1).2.1 = 0)
    (hF3 : ∀ e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η → dist (γ t) (γ e) < ρ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    pull γ u η t = γ t ∨
      ∃ e, (e = 0 ∨ e = 1) ∧ |t - e| ≤ 2 * η ∧ dist (pull γ u η t) (γ e) < ρ := by
  by_cases h : 2 * η ≤ t ∧ t ≤ 1 - 2 * η
  · exact Or.inl (pull_of_mid hη h.1 h.2)
  · right
    rcases not_and_or.1 h with h | h
    · have hte : |t - 0| ≤ 2 * η := by
        rw [sub_zero, abs_of_nonneg ht.1]
        linarith
      refine ⟨0, Or.inl rfl, hte, ?_⟩
      have hd := hF3 0 (Or.inl rfl) t ht hte
      rw [pull_of_le hη h4 (by linarith)]
      have hc0 : 0 ≤ u * endBump η t := mul_nonneg hu.1 (endBump_nonneg _ _)
      have hc1 : u * endBump η t ≤ 1 :=
        mul_le_one₀ hu.2 (endBump_nonneg _ _) (endBump_le_one _ _)
      generalize u * endBump η t = k at hc0 hc1
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hd ⊢
      refine ⟨?_, ?_, hd.2.2⟩
      · have e1 : (γ t).1 + k * ((γ 0).1 - (γ t).1) - (γ 0).1 = (1 - k) * ((γ t).1 - (γ 0).1) := by
          ring
        rw [e1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - k)]
        calc (1 - k) * |(γ t).1 - (γ 0).1| ≤ 1 * |(γ t).1 - (γ 0).1| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ρ := by rw [one_mul]; exact hd.1
      · have e1 : (1 - k) * (γ t).2.1 - (γ 0).2.1 = (1 - k) * ((γ t).2.1 - (γ 0).2.1) := by
          rw [h0]
          ring
        rw [e1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - k)]
        calc (1 - k) * |(γ t).2.1 - (γ 0).2.1| ≤ 1 * |(γ t).2.1 - (γ 0).2.1| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ρ := by rw [one_mul]; exact hd.2.1
    · have hte : |t - 1| ≤ 2 * η := by
        rw [abs_le]
        constructor <;> linarith [ht.2]
      refine ⟨1, Or.inr rfl, hte, ?_⟩
      have hd := hF3 1 (Or.inr rfl) t ht hte
      rw [pull_of_ge hη h4 (by linarith)]
      have hc0 : 0 ≤ u * endBump η (1 - t) := mul_nonneg hu.1 (endBump_nonneg _ _)
      have hc1 : u * endBump η (1 - t) ≤ 1 :=
        mul_le_one₀ hu.2 (endBump_nonneg _ _) (endBump_le_one _ _)
      generalize u * endBump η (1 - t) = k at hc0 hc1
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hd ⊢
      refine ⟨?_, ?_, hd.2.2⟩
      · have e1 : (γ t).1 + k * ((γ 1).1 - (γ t).1) - (γ 1).1 = (1 - k) * ((γ t).1 - (γ 1).1) := by
          ring
        rw [e1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - k)]
        calc (1 - k) * |(γ t).1 - (γ 1).1| ≤ 1 * |(γ t).1 - (γ 1).1| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ρ := by rw [one_mul]; exact hd.1
      · have e1 : (1 - k) * (γ t).2.1 - (γ 1).2.1 = (1 - k) * ((γ t).2.1 - (γ 1).2.1) := by
          rw [h1]
          ring
        rw [e1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - k)]
        calc (1 - k) * |(γ t).2.1 - (γ 1).2.1| ≤ 1 * |(γ t).2.1 - (γ 1).2.1| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ρ := by rw [one_mul]; exact hd.2.1

/-- The height is injective along a piece of a curve on which the velocity is never
horizontal. -/
theorem height_injective (hγ : ContDiff ℝ ∞ γ) {e τ : ℝ}
    (hF1 : ∀ t, |t - e| ≤ τ → (deriv γ t).2.2 ≠ 0) {t t' : ℝ} (ht : |t - e| ≤ τ)
    (ht' : |t' - e| ≤ τ) (h : (γ t).2.2 = (γ t').2.2) : t = t' := by
  by_contra hne
  wlog hlt : t < t' generalizing t t'
  · exact this ht' ht h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hcont : Continuous fun s => (γ s).2.2 :=
    continuous_snd.comp (continuous_snd.comp hγ.continuous)
  obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt hcont.continuousOn h
  refine hF1 x ?_ ?_
  · rw [abs_le] at ht ht' ⊢
    constructor <;> linarith [hx.1, hx.2]
  · rw [deriv_snd_snd (hγ.differentiable (by simp)).differentiableAt]
    exact hx0

end Curve

/-! ### The pulled tangle -/

/-- A continuous function which is positive on a compact set is bounded below there by all
sufficiently small positive numbers. -/
theorem eventually_two_mul_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {d : X → ℝ} (hd : ContinuousOn d K) (hpos : ∀ p ∈ K, 0 < d p) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ K, 2 * ρ ≤ d p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun ρ p hp => absurd hp (notMem_empty p)
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hd
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hpos p₀ hp₀))] with ρ hρ p hp
    have := isMinOn_iff.1 hmin p hp
    linarith [hρ.2]

/-- The arcs of a tangle which are not tangent to the faces at their end points have
non-horizontal velocity on whole pieces at their ends. -/
theorem eventually_deriv_snd_snd_ne_zero (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ τ →
      (deriv (T.arc i) t).2.2 ≠ 0 := by
  have key : ∀ (i : Fin a) (e : ℝ), (deriv (T.arc i) e).2.2 ≠ 0 → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ t, |t - e| ≤ τ → (deriv (T.arc i) t).2.2 ≠ 0 := by
    intro i e he
    have hc : Continuous fun t => (deriv (T.arc i) t).2.2 :=
      continuous_snd.comp (continuous_snd.comp ((T.arc_contDiff i).continuous_deriv (by simp)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne he)
    filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ t htτ
    exact hball (by rw [Real.dist_eq]; exact htτ.trans_lt hτ.2)
  filter_upwards [eventually_all.2 fun i => key i 0 (ht i).1,
    eventually_all.2 fun i => key i 1 (ht i).2] with τ h0 h1 i e he
  rcases he with rfl | rfl
  · exact h0 i
  · exact h1 i

/-- The points of an arc of a tangle near its ends are close to its end points. -/
theorem eventually_dist_arc_lt (T : TangleB a c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η →
      dist (T.arc i t) (T.arc i e) < ρ := by
  have key : ∀ (i : Fin a) (e : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t, |t - e| ≤ 2 * η →
      dist (T.arc i t) (T.arc i e) < ρ := by
    intro i e
    obtain ⟨ε, hε, hball⟩ :=
      Metric.continuousAt_iff.1 (T.arc_contDiff i).continuous.continuousAt ρ hρ
    filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with η hη t htη
    exact hball (by rw [Real.dist_eq]; linarith [hη.2])
  filter_upwards [eventually_all.2 fun i => key i 0,
    eventually_all.2 fun i => key i 1] with η h0 h1 i e he t _ hte
  rcases he with rfl | rfl
  · exact h0 i t hte
  · exact h1 i t hte

/-- The end points of the arcs of a tangle are isolated: only the points of the same arc at
nearby parameters are close to an end point. -/
theorem eventually_isolated (T : TangleB a c) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i i' e, e = 0 ∨ e = 1 → ∀ t' ∈ Icc (0 : ℝ) 1,
      dist (T.arc i' t') (T.arc i e) < 2 * ρ → i' = i ∧ |t' - e| < τ := by
  have key : ∀ (i i' : Fin a) (e : ℝ), e ∈ Icc (0 : ℝ) 1 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ t' ∈ Icc (0 : ℝ) 1, dist (T.arc i' t') (T.arc i e) < 2 * ρ →
        i' = i ∧ |t' - e| < τ := by
    intro i i' e he
    have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {t' | i' = i → τ ≤ |t' - e|}) := by
      refine isCompact_Icc.inter_right ?_
      by_cases hi : i' = i
      · have hset : {t' : ℝ | i' = i → τ ≤ |t' - e|} = {t' : ℝ | τ ≤ |t' - e|} := by
          ext t'
          simp [hi]
        rw [hset]
        exact isClosed_le continuous_const
          (continuous_abs.comp (continuous_id.sub continuous_const))
      · have hset : {t' : ℝ | i' = i → τ ≤ |t' - e|} = univ := by
          ext t'
          simp [hi]
        rw [hset]
        exact isClosed_univ
    have hd : Continuous fun t' => dist (T.arc i' t') (T.arc i e) :=
      (T.arc_contDiff i').continuous.dist continuous_const
    have hpos : ∀ t' ∈ Icc (0 : ℝ) 1 ∩ {t' | i' = i → τ ≤ |t' - e|},
        0 < dist (T.arc i' t') (T.arc i e) := by
      rintro t' ⟨ht', hmem⟩
      refine dist_pos.2 fun heq => ?_
      obtain ⟨hi, hte⟩ := T.arc_injective i' i t' ht' e he heq
      have h := hmem hi
      rw [hte, sub_self, abs_zero] at h
      linarith
    filter_upwards [eventually_two_mul_le_of_isCompact hK hd.continuousOn hpos]
      with ρ hρ t' ht' hlt
    by_contra hcon
    refine absurd (hρ t' ⟨ht', fun hi => ?_⟩) (not_le.2 hlt)
    by_contra hlt'
    exact hcon ⟨hi, not_le.1 hlt'⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun i' =>
      key i i' 0 ⟨le_rfl, zero_le_one⟩,
    eventually_all.2 fun i => eventually_all.2 fun i' =>
      key i i' 1 ⟨zero_le_one, le_rfl⟩] with ρ h0 h1 i i' e he
  rcases he with rfl | rfl
  · exact h0 i i'
  · exact h1 i i'

/-- The end points of the arcs of a tangle stay away from its closed components. -/
theorem eventually_le_dist_circle (T : TangleB a c) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j e, e = 0 ∨ e = 1 → ∀ t',
      2 * ρ ≤ dist (T.circle j t') (T.arc i e) := by
  have key : ∀ (i : Fin a) (j : Fin c) (e : ℝ), e ∈ Icc (0 : ℝ) 1 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ t', 2 * ρ ≤ dist (T.circle j t') (T.arc i e) := by
    intro i j e he
    have hd : Continuous fun t' => dist (T.circle j t') (T.arc i e) :=
      (T.circle_contDiff j).continuous.dist continuous_const
    have hpos : ∀ t' ∈ Icc (0 : ℝ) 1, 0 < dist (T.circle j t') (T.arc i e) := fun t' _ =>
      dist_pos.2 fun heq => T.arc_ne_circle i j e he t' heq.symm
    filter_upwards [eventually_two_mul_le_of_isCompact isCompact_Icc hd.continuousOn hpos]
      with ρ hρ t'
    have hfr : T.circle j (Int.fract t') = T.circle j t' := by
      have h1 := (T.circle_periodic j).sub_int_mul_eq (x := t') ⌊t'⌋
      rw [mul_one] at h1
      exact h1
    rw [← hfr]
    exact hρ (Int.fract t') ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      key i j 0 ⟨le_rfl, zero_le_one⟩,
    eventually_all.2 fun i => eventually_all.2 fun j =>
      key i j 1 ⟨zero_le_one, le_rfl⟩] with ρ h0 h1 i j e he
  rcases he with rfl | rfl
  · exact h0 i j
  · exact h1 i j

/-- The tangle whose arcs are the arcs of `T` pulled, by the proportion `u`, onto the vertical
lines through their end points, the closed components being those of `T`, under the conditions
that keep the pulled arcs embedded: a piece of length `τ` at each end of each arc on which the
velocity is never horizontal, an isolation radius `ρ` around the end points, and end zones of
length `2 η` that stay within `ρ` of the end points. -/
theorem exists_pull (T : TangleB a c) {u η τ ρ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hη : 0 < η)
    (hητ : 2 * η ≤ τ) (hτ : τ < 1 / 2)
    (hF1 : ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ τ → (deriv (T.arc i) t).2.2 ≠ 0)
    (hF2 : ∀ i i' e, e = 0 ∨ e = 1 → ∀ t' ∈ Icc (0 : ℝ) 1,
      dist (T.arc i' t') (T.arc i e) < 2 * ρ → i' = i ∧ |t' - e| < τ)
    (hF2c : ∀ i j e, e = 0 ∨ e = 1 → ∀ t', 2 * ρ ≤ dist (T.circle j t') (T.arc i e))
    (hF3 : ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η →
      dist (T.arc i t) (T.arc i e) < ρ) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = Curve.pull (T.arc i) u η t) ∧
      ∀ j t, T'.circle j t = T.circle j t := by
  have h4 : 4 * η ≤ 1 := by linarith
  have hy0 : ∀ i, (T.arc i 0).2.1 = 0 := fun i => (T.arc_zero_mem i).2.2.1
  have hy1 : ∀ i, (T.arc i 1).2.1 = 0 := fun i => (T.arc_one_mem i).2.2.1
  have zone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Curve.pull (T.arc i) u η t = T.arc i t ∨
      ∃ e, (e = 0 ∨ e = 1) ∧ |t - e| ≤ 2 * η ∧
        dist (Curve.pull (T.arc i) u η t) (T.arc i e) < ρ :=
    fun i t ht => Curve.pull_zone hu hη h4 (hy0 i) (hy1 i) (hF3 i) ht
  have hz : ∀ i t, (Curve.pull (T.arc i) u η t).2.2 = (T.arc i t).2.2 := fun _ _ => rfl
  have hinj : ∀ i e, e = 0 ∨ e = 1 → ∀ t t', |t - e| ≤ τ → |t' - e| ≤ τ →
      (T.arc i t).2.2 = (T.arc i t').2.2 → t = t' :=
    fun i e he t t' ht ht' h => Curve.height_injective (T.arc_contDiff i) (hF1 i e he) ht ht' h
  have hbox : ∀ (i : Fin a) (t x₀ k : ℝ), t ∈ Ioo (0 : ℝ) 1 → 0 < x₀ → x₀ < T.width → 0 ≤ k →
      k ≤ 1 → ((T.arc i t).1 + k * (x₀ - (T.arc i t).1), (1 - k) * (T.arc i t).2.1,
        (T.arc i t).2.2) ∈ openBox T.width T.height := by
    intro i t x₀ k ht hx0 hxw hk0 hk1
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := T.arc_mem_openBox i t ht
    have e2 : (1 - k) + k = 1 := by ring
    have hx := (convex_Ioo (0 : ℝ) T.width) (mem_Ioo.2 ⟨p1, p2⟩) (mem_Ioo.2 ⟨hx0, hxw⟩)
      (sub_nonneg.2 hk1) hk0 e2
    have hy := (convex_Ioo (-1 : ℝ) 1) (mem_Ioo.2 ⟨p3, p4⟩)
      (mem_Ioo.2 ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) (sub_nonneg.2 hk1) hk0 e2
    simp only [smul_eq_mul, mem_Ioo, mul_zero, add_zero] at hx hy
    exact ⟨by linarith [hx.1], by linarith [hx.2], hy.1, hy.2, p5, p6⟩
  refine ⟨{ width := T.width
            height := T.height
            width_pos := T.width_pos
            height_pos := T.height_pos
            arc := fun i => Curve.pull (T.arc i) u η
            circle := T.circle
            arc_contDiff := fun i => Curve.contDiff_pull_right (T.arc_contDiff i) u η
            circle_contDiff := T.circle_contDiff
            circle_periodic := T.circle_periodic
            arc_deriv_ne_zero := ?_
            circle_deriv_ne_zero := T.circle_deriv_ne_zero
            arc_injective := ?_
            circle_injective := T.circle_injective
            arc_ne_circle := ?_
            arc_mem_openBox := ?_
            circle_mem_openBox := T.circle_mem_openBox
            arc_zero_mem := ?_
            arc_one_mem := ?_ }, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · -- the velocity does not vanish
    intro i t ht h0
    have hd : DifferentiableAt ℝ (Curve.pull (T.arc i) u η) t :=
      ((Curve.contDiff_pull_right (T.arc_contDiff i) u η).differentiable
        (by simp)).differentiableAt
    have hdT : DifferentiableAt ℝ (T.arc i) t :=
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
    have hzv : (deriv (Curve.pull (T.arc i) u η) t).2.2 = (deriv (T.arc i) t).2.2 := by
      rw [Curve.deriv_snd_snd hd, Curve.deriv_snd_snd hdT]
      rfl
    by_cases h1 : t ≤ τ
    · refine hF1 i 0 (Or.inl rfl) t (by rw [sub_zero, abs_of_nonneg ht.1]; exact h1) ?_
      rw [← hzv, h0]
      rfl
    by_cases h2 : 1 - τ ≤ t
    · refine hF1 i 1 (Or.inr rfl) t (by rw [abs_le]; constructor <;> linarith [ht.2]) ?_
      rw [← hzv, h0]
      rfl
    · have hev : Curve.pull (T.arc i) u η =ᶠ[𝓝 t] T.arc i := by
        have hmem : Ioo (2 * η) (1 - 2 * η) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hmem] with x hx
        exact Curve.pull_of_mid hη hx.1.le hx.2.le
      rw [hev.deriv_eq] at h0
      exact T.arc_deriv_ne_zero i t ht h0
  · -- no double points
    intro i i' t ht t' ht' h
    have hzz : (T.arc i t).2.2 = (T.arc i' t').2.2 := by rw [← hz i t, ← hz i' t', h]
    rcases zone i t ht with hq | ⟨e, he, hte, hqe⟩ <;>
      rcases zone i' t' ht' with hq' | ⟨e', he', hte', hqe'⟩
    · exact T.arc_injective i i' t ht t' ht' (by rw [← hq, ← hq', h])
    · have hd : dist (T.arc i t) (T.arc i' e') < 2 * ρ := by
        rw [← hq, h]
        linarith [dist_nonneg.trans_lt hqe']
      obtain ⟨rfl, hte2⟩ := hF2 i' i e' he' t ht hd
      exact ⟨rfl, hinj _ e' he' t t' hte2.le (hte'.trans hητ) hzz⟩
    · have hd : dist (T.arc i' t') (T.arc i e) < 2 * ρ := by
        rw [← hq', ← h]
        linarith [dist_nonneg.trans_lt hqe]
      obtain ⟨rfl, hte2⟩ := hF2 i i' e he t' ht' hd
      exact ⟨rfl, hinj _ e he t t' (hte.trans hητ) hte2.le hzz⟩
    · have hd : dist (T.arc i' e') (T.arc i e) < 2 * ρ := by
        calc dist (T.arc i' e') (T.arc i e)
            ≤ dist (T.arc i' e') (Curve.pull (T.arc i') u η t') +
              dist (Curve.pull (T.arc i') u η t') (T.arc i e) := dist_triangle _ _ _
          _ < ρ + ρ := add_lt_add (by rw [dist_comm]; exact hqe') (by rw [← h]; exact hqe)
          _ = 2 * ρ := by ring
      have he'mem : e' ∈ Icc (0 : ℝ) 1 := by
        rcases he' with rfl | rfl <;> simp
      obtain ⟨rfl, hee⟩ := hF2 i i' e he e' he'mem hd
      have hee' : e' = e := by
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl
        · rfl
        · exfalso
          norm_num at hee
          linarith
        · exfalso
          norm_num at hee
          linarith
        · rfl
      subst hee'
      exact ⟨rfl, hinj _ e' he' t t' (hte.trans hητ) (hte'.trans hητ) hzz⟩
  · -- arcs avoid the closed components
    intro i j t ht t' h
    rcases zone i t ht with hq | ⟨e, he, hte, hqe⟩
    · exact T.arc_ne_circle i j t ht t' (by rw [← hq, h])
    · have h2 := hF2c i j e he t'
      rw [← h] at h2
      linarith [dist_nonneg.trans_lt hqe]
  · -- the interior of each arc lies in the open box
    intro i t ht
    rcases le_total t (1 / 2) with h | h
    · rw [Curve.pull_of_le hη h4 h]
      exact hbox i t _ _ ht (T.arc_zero_mem i).1 (T.arc_zero_mem i).2.1
        (mul_nonneg hu.1 (Curve.endBump_nonneg _ _))
        (mul_le_one₀ hu.2 (Curve.endBump_nonneg _ _) (Curve.endBump_le_one _ _))
    · rw [Curve.pull_of_ge hη h4 h]
      exact hbox i t _ _ ht (T.arc_one_mem i).1 (T.arc_one_mem i).2.1
        (mul_nonneg hu.1 (Curve.endBump_nonneg _ _))
        (mul_le_one₀ hu.2 (Curve.endBump_nonneg _ _) (Curve.endBump_le_one _ _))
  · intro i
    rw [Curve.pull_zero hη h4 (hy0 i)]
    exact T.arc_zero_mem i
  · intro i
    rw [Curve.pull_one hη h4 (hy1 i)]
    exact T.arc_one_mem i

/-- A tangle whose arcs are not tangent to the faces at their end points can be deformed, with
fixed end points, into a tangle whose arcs run near their two ends on the vertical lines through
their end points, with the heights of the original arcs. -/
theorem exists_fixedEndIsotopic_vertical (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ (V : TangleB a c) (η : ℝ), 0 < η ∧ η < 1 / 4 ∧ T.FixedEndIsotopic V ∧
      (∀ i t, t ≤ η → V.arc i t = ((T.arc i 0).1, 0, (T.arc i t).2.2)) ∧
      (∀ i t, 1 - η ≤ t → V.arc i t = ((T.arc i 1).1, 0, (T.arc i t).2.2)) ∧
      ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ η → (deriv (T.arc i) t).2.2 ≠ 0 := by
  obtain ⟨τ, ⟨hF1, hτ2⟩, hτ⟩ := (((eventually_deriv_snd_snd_ne_zero T ht).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and self_mem_nhdsWithin).exists
  have hτ : 0 < τ := hτ
  obtain ⟨ρ, ⟨hF2, hF2c⟩, hρ⟩ := (((eventually_isolated T hτ).and
    (eventually_le_dist_circle T)).and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  obtain ⟨η, ⟨hF3, hητ⟩, hη⟩ := (((eventually_dist_arc_lt T hρ).and
    (Ioo_mem_nhdsGT (half_pos hτ))).and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have hητ' : 2 * η ≤ τ := by linarith [hητ.2]
  have h4 : 4 * η ≤ 1 := by linarith [hτ2.2]
  have hy0 : ∀ i, (T.arc i 0).2.1 = 0 := fun i => (T.arc_zero_mem i).2.2.1
  have hy1 : ∀ i, (T.arc i 1).2.1 = 0 := fun i => (T.arc_one_mem i).2.2.1
  choose F hFw hFh hFa hFc using fun s : ℝ => exists_pull T (u := Real.smoothTransition s)
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ hη hητ' hτ2.2 hF1 hF2 hF2c
    hF3
  have hF : IsSmoothFamily F := by
    refine IsSmoothFamily.of_forall (fun s => (hFw s).trans (hFw 0).symm)
      (fun s => (hFh s).trans (hFh 0).symm) (fun i => ?_) (fun j => ?_)
    · simp only [hFa]
      exact Curve.contDiff_pull (T.arc_contDiff i) Real.smoothTransition.contDiff η
    · simp only [hFc]
      exact (T.circle_contDiff j).comp contDiff_snd
  have hE : HasFixedEnds F := HasFixedEnds.of_forall
    (fun s i => by rw [hFa, hFa, Curve.pull_zero hη h4 (hy0 i), Curve.pull_zero hη h4 (hy0 i)])
    (fun s i => by rw [hFa, hFa, Curve.pull_one hη h4 (hy1 i), Curve.pull_one hη h4 (hy1 i)])
  have h0 : T.IsReparam (F 0) := isReparam_of_eqOn (hFw 0).symm (hFh 0).symm
    (fun i t _ => by rw [hFa, Real.smoothTransition.zero, Curve.pull_zero_left])
    (fun j t => hFc 0 j t)
  refine ⟨F 1, η, hη, by linarith [hτ2.2], ⟨F, hF, hE, h0, IsReparam.refl _⟩, fun i t h => ?_,
    fun i t h => ?_, fun i e he t h => hF1 i e he t (by linarith)⟩
  · rw [hFa, Real.smoothTransition.one, Curve.pull_of_le hη h4 (by linarith),
      Curve.endBump_of_le hη h]
    ext <;> simp
  · rw [hFa, Real.smoothTransition.one, Curve.pull_of_ge hη h4 (by linarith),
      Curve.endBump_of_le hη (by linarith)]
    ext <;> simp

/-! ### Reparametrising by the height near the ends -/

/-- A continuous function without zeros on an interval has everywhere on it the sign of its
value at the centre. -/
theorem mul_pos_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {e η : ℝ}
    (h : ∀ t, |t - e| ≤ η → f t ≠ 0) {t : ℝ} (ht : |t - e| ≤ η) : 0 < f e * f t := by
  by_contra hcon
  have hη : 0 ≤ η := (abs_nonneg _).trans ht
  have he : f e ≠ 0 := h e (by rw [sub_self, abs_zero]; exact hη)
  have h0 : (0 : ℝ) ∈ uIcc (f e) (f t) := by
    rw [mem_uIcc]
    rcases lt_or_gt_of_ne he with h1 | h1
    · refine Or.inl ⟨h1.le, ?_⟩
      by_contra h2
      exact hcon (mul_pos_of_neg_of_neg h1 (not_le.1 h2))
    · refine Or.inr ⟨?_, h1.le⟩
      by_contra h2
      exact hcon (mul_pos h1 (not_le.1 h2))
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hf.continuousOn h0
  exact h x ((abs_sub_left_of_mem_uIcc hx).trans ht) hx0

/-- A smooth function whose derivative does not vanish on an interval agrees there, up to a
sign, with an increasing diffeomorphism of the line. -/
theorem exists_isIncrDiffeo_eq_mul {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) {e η : ℝ} (hη : 0 < η)
    (h : ∀ t, |t - e| ≤ η → deriv z t ≠ 0) :
    ∃ (G : ℝ → ℝ) (s : ℝ), IsIncrDiffeo G ∧ s * s = 1 ∧ ∀ t, |t - e| ≤ η → G t = s * z t := by
  have hc : Continuous (deriv z) := hz.continuous_deriv (by simp)
  have he : deriv z e ≠ 0 := h e (by rw [sub_self, abs_zero]; exact hη.le)
  have habs : 0 < |deriv z e| := abs_pos.2 he
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = deriv z e / |deriv z e| := ⟨_, rfl⟩
  have hss : s * s = 1 := by
    rw [hs, div_mul_div_comm, abs_mul_abs_self]
    exact div_self (mul_self_ne_zero.2 he)
  have hd : ∀ t ∈ Icc (e - η) (e + η), 0 < deriv (fun t => s * z t) t := by
    intro t ht
    have hzt : HasDerivAt (fun t => s * z t) (s * deriv z t) t :=
      ((hz.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul s
    rw [hzt.deriv, hs, div_mul_eq_mul_div]
    exact div_pos (mul_pos_of_forall_ne_zero hc h
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) habs
  obtain ⟨G, hG, hGeq⟩ := IsIncrDiffeo.exists_extension (by linarith : e - η ≤ e + η)
    isOpen_univ (subset_univ _) (contDiff_const.mul hz).contDiffOn hd
  exact ⟨G, s, hG, hss, fun t ht =>
    hGeq ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩⟩

/-- An increasing diffeomorphism `G` of the line becomes affine of slope `κ` near `e` after a
change of parameter that fixes `e` and keeps the points at distance at most `1` from `e` within
`η` of `e`, as soon as `κ` is at most the increase of `G` over `η` on either side of `e`. -/
theorem IsIncrDiffeo.exists_affine {G : ℝ → ℝ} (hG : IsIncrDiffeo G) (e : ℝ) {η κ : ℝ}
    (hκ : 0 < κ) (h₁ : κ ≤ G (e + η) - G e) (h₂ : κ ≤ G e - G (e - η)) :
    ∃ ψ : ℝ → ℝ, IsIncrDiffeo ψ ∧ ψ e = e ∧
      ∀ t, |t - e| ≤ 1 → |ψ t - e| ≤ η ∧ G (ψ t) = G e + κ * (t - e) := by
  have haff : IsIncrDiffeo fun t : ℝ => G e + κ * (t - e) := by
    refine ⟨by fun_prop, fun t => ?_, fun y => ⟨(y - G e) / κ + e, by field_simp; ring⟩⟩
    have hd : HasDerivAt (fun t : ℝ => G e + κ * (t - e)) κ t := by
      simpa using (((hasDerivAt_id t).sub_const e).const_mul κ).const_add (G e)
    rw [hd.deriv]
    exact hκ
  refine ⟨fun t => Function.invFun G (G e + κ * (t - e)), hG.invFun.comp haff, ?_, fun t ht => ?_⟩
  · show Function.invFun G (G e + κ * (e - e)) = e
    rw [sub_self, mul_zero, add_zero, hG.invFun_apply]
  · have hval : G (Function.invFun G (G e + κ * (t - e))) = G e + κ * (t - e) :=
      hG.apply_invFun _
    refine ⟨?_, hval⟩
    have hm := hG.strictMono
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have k1 := mul_nonneg hκ.le (show (0 : ℝ) ≤ t - e + 1 by linarith)
    have k2 := mul_nonneg hκ.le (show (0 : ℝ) ≤ 1 - (t - e) by linarith)
    rw [abs_le]
    constructor
    · have h3 : G (e - η) ≤ G (Function.invFun G (G e + κ * (t - e))) := by
        rw [hval]
        linarith
      linarith [hm.le_iff_le.1 h3]
    · have h3 : G (Function.invFun G (G e + κ * (t - e))) ≤ G (e + η) := by
        rw [hval]
        linarith
      linarith [hm.le_iff_le.1 h3]

/-- A change of parameter that makes a function affine near `0` and near `1`, with slopes of
the same absolute value: if the derivative of the smooth function `z` does not vanish within `η`
of `0` and of `1`, there is an increasing diffeomorphism `φ` of the line fixing `0` and `1` such
that `z ∘ φ` is affine on the parameters within `1 / 3` of `0` and of `1`, which `φ` keeps within
`η` of `0` and of `1`. -/
theorem exists_isIncrDiffeo_affine_ends {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) {η : ℝ} (hη : 0 < η)
    (hη4 : η < 1 / 4) (h : ∀ e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ η → deriv z t ≠ 0) :
    ∃ (φ : ℝ → ℝ) (κ s₀ s₁ : ℝ), IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ 0 < κ ∧ s₀ * s₀ = 1 ∧
      s₁ * s₁ = 1 ∧ ∀ t, |t| < 1 / 3 → (|φ t| ≤ η ∧ z (φ t) = z 0 + κ * s₀ * t) ∧
        |φ (1 + t) - 1| ≤ η ∧ z (φ (1 + t)) = z 1 + κ * s₁ * t := by
  obtain ⟨G₀, s₀, hG₀, hs₀, hG₀z⟩ := exists_isIncrDiffeo_eq_mul hz hη (h 0 (Or.inl rfl))
  obtain ⟨G₁, s₁, hG₁, hs₁, hG₁z⟩ := exists_isIncrDiffeo_eq_mul hz hη (h 1 (Or.inr rfl))
  have p1 : 0 < G₀ (0 + η) - G₀ 0 := sub_pos.2 (hG₀.strictMono (by linarith))
  have p2 : 0 < G₀ 0 - G₀ (0 - η) := sub_pos.2 (hG₀.strictMono (by linarith))
  have p3 : 0 < G₁ (1 + η) - G₁ 1 := sub_pos.2 (hG₁.strictMono (by linarith))
  have p4 : 0 < G₁ 1 - G₁ (1 - η) := sub_pos.2 (hG₁.strictMono (by linarith))
  obtain ⟨κ, hκ, k1, k2, k3, k4⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ G₀ (0 + η) - G₀ 0 ∧
      κ ≤ G₀ 0 - G₀ (0 - η) ∧ κ ≤ G₁ (1 + η) - G₁ 1 ∧ κ ≤ G₁ 1 - G₁ (1 - η) :=
    ⟨min (min (G₀ (0 + η) - G₀ 0) (G₀ 0 - G₀ (0 - η)))
        (min (G₁ (1 + η) - G₁ 1) (G₁ 1 - G₁ (1 - η))),
      lt_min (lt_min p1 p2) (lt_min p3 p4), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ψ₀, hψ₀, hψ₀0, hψ₀p⟩ := hG₀.exists_affine 0 hκ k1 k2
  obtain ⟨ψ₁, hψ₁, hψ₁1, hψ₁p⟩ := hG₁.exists_affine 1 hκ k3 k4
  have hle : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), ψ₀ t ≤ ψ₁ t := by
    intro t ht
    have a1 := (abs_le.1 (hψ₀p t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])).1).2
    have a2 := (abs_le.1 (hψ₁p t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])).1).1
    linarith
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show (1 / 3 : ℝ) < 2 / 3 by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hψ₀.contDiff.contDiffOn hψ₁.contDiff.contDiffOn
    (fun t _ => hψ₀.deriv_pos t) (fun t _ => hψ₁.deriv_pos t) hle
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨t₀, ht₀⟩ := hψ₀.surjective y
    obtain ⟨t₁, ht₁⟩ := hψ₁.surjective y
    by_cases c0 : t₀ ≤ 1 / 3
    · exact ⟨t₀, (hφ0 t₀ c0).trans ht₀⟩
    by_cases c1 : 2 / 3 ≤ t₁
    · exact ⟨t₁, (hφ1 t₁ c1).trans ht₁⟩
    have hy0 : φ (1 / 3) ≤ y := by
      rw [hφ0 _ le_rfl, ← ht₀]
      exact (hψ₀.strictMono (not_le.1 c0)).le
    have hy1 : y ≤ φ (2 / 3) := by
      rw [hφ1 _ le_rfl, ← ht₁]
      exact (hψ₁.strictMono (not_le.1 c1)).le
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
      hφ.continuous.continuousOn ⟨hy0, hy1⟩
    exact ⟨t, ht⟩
  refine ⟨φ, κ, s₀, s₁, ⟨hφ, hφd, hsurj⟩, ?_, ?_, hκ, hs₀, hs₁, fun t ht => ?_⟩
  · rw [hφ0 0 (by norm_num)]
    exact hψ₀0
  · rw [hφ1 1 (by norm_num)]
    exact hψ₁1
  · obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    obtain ⟨b0, v0⟩ := hψ₀p t (by rw [sub_zero]; exact ht.le.trans (by norm_num))
    obtain ⟨b1, v1⟩ := hψ₁p (1 + t) (by rw [add_sub_cancel_left]; exact ht.le.trans (by norm_num))
    rw [hφ0 t (by linarith), hφ1 (1 + t) (by linarith)]
    rw [sub_zero] at b0
    refine ⟨⟨b0, ?_⟩, b1, ?_⟩
    · have E : s₀ * z (ψ₀ t) = s₀ * z 0 + κ * (t - 0) := by
        rw [← hG₀z (ψ₀ t) (by rw [sub_zero]; exact b0),
          ← hG₀z 0 (by rw [sub_self, abs_zero]; exact hη.le)]
        exact v0
      linear_combination s₀ * E + (z 0 - z (ψ₀ t)) * hs₀
    · have E : s₁ * z (ψ₁ (1 + t)) = s₁ * z 1 + κ * (1 + t - 1) := by
        rw [← hG₁z (ψ₁ (1 + t)) b1, ← hG₁z 1 (by rw [sub_self, abs_zero]; exact hη.le)]
        exact v1
      linear_combination s₁ * E + (z 1 - z (ψ₁ (1 + t))) * hs₁

/-- A tangle whose arcs run near their two ends on vertical lines, with heights of
non-vanishing derivative, has a reparametrisation with straight ends and vertical velocities at
the end points. -/
theorem exists_isReparam_hasStraightEnds (V : TangleB a c) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4)
    {x₀ x₁ : Fin a → ℝ} {z : Fin a → ℝ → ℝ} (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hz' : ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ η → deriv (z i) t ≠ 0)
    (h0 : ∀ i t, t ≤ η → V.arc i t = (x₀ i, 0, z i t))
    (h1 : ∀ i t, 1 - η ≤ t → V.arc i t = (x₁ i, 0, z i t)) :
    ∃ S : TangleB a c, V.IsReparam S ∧ S.HasStraightEnds ∧
      (∀ i, S.arc i 0 = V.arc i 0 ∧ S.arc i 1 = V.arc i 1) ∧
      ∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
        (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0 := by
  choose φ κ s₀ s₁ hφ hφ0 hφ1 hκ hs₀ hs₁ hp using fun i =>
    exists_isIncrDiffeo_affine_ends (hz i) hη hη4 (hz' i)
  have harc : ∀ i, ContDiff ℝ ∞ fun t => V.arc i (φ i t) := fun i =>
    (V.arc_contDiff i).comp (hφ i).contDiff
  have hR : V.IsReparamOf V.width V.height (fun i t => V.arc i (φ i t)) V.circle :=
    ⟨Equiv.refl _, Equiv.refl _, φ, fun _ t => t, rfl, rfl,
      fun i => ⟨hφ i, hφ0 i, hφ1 i, fun t _ => rfl⟩,
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨S, hS, hSarc⟩ : ∃ S : TangleB a c, V.IsReparam S ∧ ∀ i t, S.arc i t = V.arc i (φ i t) :=
    ⟨mkOfReparam V.width V.height (fun i t => V.arc i (φ i t)) V.circle harc ⟨V, hR⟩,
      isReparam_mkOfReparam harc ⟨V, hR⟩ hR, fun _ _ => rfl⟩
  -- the arcs of `S` near their ends
  have e0 : ∀ i t, |t| < 1 / 3 → S.arc i t = (x₀ i, 0, z i 0 + κ i * s₀ i * t) := by
    intro i t ht
    obtain ⟨⟨b, v⟩, -⟩ := hp i t ht
    rw [hSarc, h0 i _ (abs_le.1 b).2, v]
  have e1 : ∀ i t, |t| < 1 / 3 → S.arc i (1 + t) = (x₁ i, 0, z i 1 + κ i * s₁ i * t) := by
    intro i t ht
    obtain ⟨-, b, v⟩ := hp i t ht
    rw [hSarc, h1 i _ (by linarith [(abs_le.1 b).1]), v]
  have d0 : ∀ i, HasDerivAt (S.arc i) (0, 0, κ i * s₀ i) 0 := by
    intro i
    have hev : S.arc i =ᶠ[𝓝 0] fun t => (x₀ i, 0, z i 0 + κ i * s₀ i * t) := by
      filter_upwards [Ioo_mem_nhds (show (-(1 / 3) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
      exact e0 i t (abs_lt.2 ht)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h3 : HasDerivAt (fun t : ℝ => z i 0 + κ i * s₀ i * t) (κ i * s₀ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (κ i * s₀ i)).const_add (z i 0)
    exact (hasDerivAt_const (0 : ℝ) (x₀ i)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h3)
  have d1 : ∀ i, HasDerivAt (S.arc i) (0, 0, κ i * s₁ i) 1 := by
    intro i
    have hev : S.arc i =ᶠ[𝓝 1] fun t => (x₁ i, 0, z i 1 + κ i * s₁ i * (t - 1)) := by
      filter_upwards [Ioo_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 4 / 3 by norm_num)] with t ht
      have h := e1 i (t - 1) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rwa [add_sub_cancel] at h
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h3 : HasDerivAt (fun t : ℝ => z i 1 + κ i * s₁ i * (t - 1)) (κ i * s₁ i) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (κ i * s₁ i)).const_add (z i 1)
    exact (hasDerivAt_const (1 : ℝ) (x₁ i)).prodMk ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk h3)
  have habs : ∀ s : ℝ, s * s = 1 → |s| = 1 := by
    intro s hs
    have h := abs_mul_abs_self s
    rw [hs] at h
    nlinarith [abs_nonneg s]
  refine ⟨S, hS, fun i => ⟨⟨1 / 3, by norm_num, fun t ht => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_, fun i => ?_⟩
  · rw [(d0 i).deriv, e0 i t ht, e0 i 0 (by norm_num)]
    ext <;> simp
    ring
  · have h10 := e1 i 0 (by norm_num)
    rw [add_zero] at h10
    rw [(d1 i).deriv, e1 i t ht, h10]
    ext <;> simp
    ring
  · rw [(d0 i).deriv, (d1 i).deriv]
    simp [Prod.norm_def, habs _ (hs₀ i), habs _ (hs₁ i)]
  · exact ⟨by rw [hSarc, hφ0], by rw [hSarc, hφ1]⟩
  · rw [(d0 i).deriv, (d1 i).deriv]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Straightening the ends.**  A tangle whose arcs are not tangent to the top and bottom
faces of the box at their end points can be deformed, with fixed end points, into a tangle with
straight ends, whose arcs have the same end points and are vertical there. -/
theorem exists_fixedEndIsotopic_hasStraightEnds (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ S : TangleB a c, T.FixedEndIsotopic S ∧ S.HasStraightEnds ∧
      (∀ i, S.arc i 0 = T.arc i 0 ∧ S.arc i 1 = T.arc i 1) ∧
      ∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
        (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0 := by
  obtain ⟨V, η, hη, hη4, hTV, hV0, hV1, hd⟩ := exists_fixedEndIsotopic_vertical T ht
  have hz : ∀ i, ContDiff ℝ ∞ fun t => (T.arc i t).2.2 := fun i =>
    contDiff_snd.comp (contDiff_snd.comp (T.arc_contDiff i))
  obtain ⟨S, hVS, hS, hends, hvert⟩ := exists_isReparam_hasStraightEnds V hη hη4 hz
    (fun i e he t h => by
      rw [← Curve.deriv_snd_snd ((T.arc_contDiff i).differentiable (by simp)).differentiableAt]
      exact hd i e he t h) hV0 hV1
  refine ⟨S, hTV.trans hVS.fixedEndIsotopic, hS, fun i => ⟨?_, ?_⟩, hvert⟩
  · rw [(hends i).1, hV0 i 0 hη.le]
    exact Prod.ext rfl (Prod.ext (T.arc_zero_mem i).2.2.1.symm rfl)
  · rw [(hends i).2, hV1 i 1 (by linarith)]
    exact Prod.ext rfl (Prod.ext (T.arc_one_mem i).2.2.1.symm rfl)

end TangleB
