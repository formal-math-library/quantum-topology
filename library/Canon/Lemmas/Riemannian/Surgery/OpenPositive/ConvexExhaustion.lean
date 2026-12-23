/-
A convex exhaustion of an unbounded non-negatively curved space.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The exhaustion by distances to far points

For a base point `o` of a proper unbounded metric space put
`farFunction o x = limsup (d o y - d x y)` as `y` leaves all compact sets.  It is `1`-Lipschitz.
In a non-negatively curved space it is convex along segments, it grows at unit speed along some
ray from every point and its sublevel sets are compact.  It replaces the supremum of Busemann
functions of Cheeger and Gromoll.

* `LocalModels.farFunction`, `LocalModels.lipschitzWith_farFunction`.
* `LocalModels.IsNonnegCurved.farFunction_le`: convexity.
* `LocalModels.IsNonnegCurved.exists_farFunction_ray`: the rays.
* `LocalModels.IsNonnegCurved.isCompact_setOf_farFunction_le`: compact sublevel sets.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace LocalModels

variable {X : Type*} [MetricSpace X]

/-- The upper limit of `d o y - d x y` as `y` leaves all compact sets. -/
def farFunction (o x : X) : ℝ :=
  limsup (fun y => dist o y - dist x y) (cocompact X)

/-- The functions in the limit are bounded. -/
theorem isBoundedUnder_le_far (o x : X) (l : Filter X) :
    l.IsBoundedUnder (· ≤ ·) fun y => dist o y - dist x y :=
  isBoundedUnder_of ⟨dist o x, fun y => by linarith [dist_triangle o x y]⟩

/-- The functions in the limit are bounded below. -/
theorem isCoboundedUnder_le_far (o x : X) (l : Filter X) [l.NeBot] :
    l.IsCoboundedUnder (· ≤ ·) fun y => dist o y - dist x y :=
  (isBoundedUnder_of ⟨-dist x o, fun y => by linarith [dist_triangle x o y]⟩ :
    l.IsBoundedUnder (· ≥ ·) fun y => dist o y - dist x y).isCoboundedUnder_le

variable {o x y : X}

/-- A bound from below of the function. -/
theorem le_farFunction_of_frequently {C : ℝ}
    (h : ∃ᶠ z in cocompact X, C ≤ dist o z - dist x z) : C ≤ farFunction o x :=
  le_limsup_of_frequently_le h (isBoundedUnder_le_far o x _)

/-- Far points stay below every larger value. -/
theorem eventually_far_lt {C : ℝ} (h : farFunction o x < C) :
    ∀ᶠ z in cocompact X, dist o z - dist x z < C :=
  eventually_lt_of_limsup_lt h (isBoundedUnder_le_far o x _)

section Noncompact

variable [NoncompactSpace X]

/-- A bound from above of the function. -/
theorem farFunction_le_of_eventually {C : ℝ}
    (h : ∀ᶠ z in cocompact X, dist o z - dist x z ≤ C) : farFunction o x ≤ C :=
  limsup_le_of_le (isCoboundedUnder_le_far o x _) h

/-- Some far points come above every smaller value. -/
theorem frequently_lt_far {C : ℝ} (h : C < farFunction o x) :
    ∃ᶠ z in cocompact X, C < dist o z - dist x z :=
  frequently_lt_of_lt_limsup (isCoboundedUnder_le_far o x _) h

/-- The function vanishes at the base point. -/
theorem farFunction_self (o : X) : farFunction o o = 0 := by
  simp [farFunction]

/-- The function grows no faster than the distance. -/
theorem farFunction_le_add (o x y : X) : farFunction o x ≤ farFunction o y + dist x y := by
  refine le_of_forall_pos_le_add fun ε hε => farFunction_le_of_eventually ?_
  filter_upwards [eventually_far_lt (lt_add_of_pos_right (farFunction o y) hε)] with z hz
  linarith [dist_triangle y x z, dist_comm x y]

/-- The function is `1`-Lipschitz. -/
theorem lipschitzWith_farFunction (o : X) : LipschitzWith 1 (farFunction o) :=
  LipschitzWith.of_le_add fun x y => farFunction_le_add o x y

end Noncompact

variable [ProperSpace X]

/-- A ray: an isometric image of a half line. -/
private theorem exists_limit_ray (hX : IsNonnegCurved X) (x : X) (z : ℕ → X)
    (hz : Tendsto (fun n => dist x (z n)) atTop atTop) :
    ∃ σ : ℝ → X, σ 0 = x ∧ (∀ s ≥ 0, ∀ t ≥ 0, dist (σ s) (σ t) = |s - t|) ∧
      ∃ (U : Ultrafilter ℕ) (c : ℕ → ℝ → X), (U : Filter ℕ) ≤ atTop ∧
        (∀ t, Tendsto (fun n => c n t) U (𝓝 (σ t))) ∧
        ∀ t ≥ 0, ∀ᶠ n in atTop, ∃ γ, IsSeg γ x (z n) ∧ t ≤ dist x (z n) ∧
          c n t = γ (t / dist x (z n)) := by
  choose γ hγ using fun n => hX.exists_seg x (z n)
  set c : ℕ → ℝ → X := fun n t => γ n (max 0 (min (t / dist x (z n)) 1))
  have hmem : ∀ a : ℝ, max 0 (min a 1) ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hct : ∀ t ≥ 0, ∀ᶠ n in atTop, t ≤ dist x (z n) ∧ 0 < dist x (z n) ∧
      max 0 (min (t / dist x (z n)) 1) = t / dist x (z n) := fun t ht => by
    filter_upwards [hz.eventually_ge_atTop (t + 1)] with n hn
    have h1 : 0 < dist x (z n) := by linarith
    exact ⟨by linarith, h1, by rw [min_eq_left ((div_le_one h1).2 (by linarith)),
      max_eq_right (div_nonneg ht h1.le)]⟩
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨σ, hσ⟩ := exists_tendsto_of_bounded U c x fun t => ⟨|t|, by
    refine Eventually.filter_mono hU (Eventually.of_forall fun n => ?_)
    rw [dist_comm, (hγ n).dist_left (hmem _)]
    rcases (dist_nonneg (x := x) (y := z n)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact abs_nonneg t
    · rw [max_mul_of_nonneg _ _ h.le, zero_mul, min_mul_of_nonneg _ _ h.le, div_mul_cancel₀ _ h.ne']
      exact max_le (abs_nonneg t) ((min_le_left _ _).trans (le_abs_self t))⟩
  refine ⟨σ, ?_, fun s hs t ht => ?_, U, c, hU, hσ, fun t ht => ?_⟩
  · refine tendsto_nhds_unique (hσ 0) (tendsto_const_nhds.congr fun n => ?_)
    simp [c, (hγ n).1]
  · refine tendsto_nhds_unique ((hσ s).dist (hσ t)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [((hct s hs).and (hct t ht)).filter_mono hU] with n hn
    obtain ⟨⟨-, h1, h2⟩, -, -, h3⟩ := hn
    simp only [c]
    rw [(hγ n).2.2 _ (hmem _) _ (hmem _), h2, h3, ← sub_div, abs_div, abs_of_pos h1,
      div_mul_cancel₀ _ h1.ne']
  · filter_upwards [hct t ht] with n hn
    exact ⟨γ n, hγ n, hn.1, by simp [c, hn.2.2]⟩

variable [NoncompactSpace X]

/-- **Convexity.** The function is convex along segments. -/
theorem IsNonnegCurved.farFunction_le (hX : IsNonnegCurved X) (o : X) {γ : ℝ → X}
    (hγ : IsSeg γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    farFunction o (γ t) ≤ (1 - t) * farFunction o x + t * farFunction o y := by
  refine le_of_forall_pos_le_add fun ε hε => farFunction_le_of_eventually ?_
  filter_upwards [eventually_far_lt (lt_add_of_pos_right (farFunction o x) (half_pos hε)),
    eventually_far_lt (lt_add_of_pos_right (farFunction o y) (half_pos hε)),
    (tendsto_dist_right_cocompact_atTop x).eventually_ge_atTop
      (dist x y ^ 2 / ε + dist x y + 1)] with z hx hy hz
  have h0 : 0 ≤ dist x y ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hc := hX.comparison hγ z t ht
  set a := dist z x
  set b := dist z y
  set L := dist x y
  set d := dist z (γ t)
  set A := (1 - t) * a + t * b with hA
  have hab : a - L ≤ b := by linarith [dist_triangle z y x, dist_comm x y]
  have h1 : A ^ 2 - t * (1 - t) * L ^ 2 ≤ d ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (a - b))]
  have hA1 : L ^ 2 / ε + 1 ≤ A := by
    have := mul_le_mul_of_nonneg_left hab ht.1
    nlinarith [mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x := x) (y := y))]
  have hd : A ≤ d + ε / 2 := by
    by_contra hlt
    have hd0 : 0 ≤ d := dist_nonneg
    have h2 : L ^ 2 ≤ ε * (A - 1) := by
      rw [div_add' _ _ _ hε.ne', div_le_iff₀ hε] at hA1
      linarith
    have h3 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
    nlinarith [not_le.1 hlt]
  rw [dist_comm x z] at hx
  rw [dist_comm y z] at hy
  rw [dist_comm (γ t) z, ← sub_le_iff_le_add]
  have e1 := mul_le_mul_of_nonneg_left hx.le (sub_nonneg.2 ht.2)
  have e2 := mul_le_mul_of_nonneg_left hy.le ht.1
  rw [hA] at hd
  linear_combination hd + e1 + e2

/-- **Rays of steepest ascent.** From every point starts a ray along which the function grows at
unit speed. -/
theorem IsNonnegCurved.exists_farFunction_ray (hX : IsNonnegCurved X) (o x : X) :
    ∃ σ : ℝ → X, σ 0 = x ∧ (∀ s ≥ 0, ∀ t ≥ 0, dist (σ s) (σ t) = |s - t|) ∧
      ∀ s ≥ 0, farFunction o (σ s) = farFunction o x + s := by
  have hn : ∀ n : ℕ, ∃ z, (n : ℝ) ≤ dist x z ∧
      farFunction o x - 1 / (n + 1) < dist o z - dist x z := fun n => by
    obtain ⟨z, hz, hzd⟩ := ((frequently_lt_far (show farFunction o x - 1 / ((n : ℝ) + 1) <
      farFunction o x from sub_lt_self _ (by positivity))).and_eventually
        ((tendsto_dist_left_cocompact_atTop x).eventually_ge_atTop (n : ℝ))).exists
    exact ⟨z, hzd, hz⟩
  choose z hz hzf using hn
  have hlim : Tendsto (fun n => dist x (z n)) atTop atTop :=
    tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  obtain ⟨σ, h0, hσ, U, c, hU, hc, hseg⟩ := exists_limit_ray hX x z hlim
  refine ⟨σ, h0, hσ, fun s hs => le_antisymm ?_ ?_⟩
  · have := farFunction_le_add o (σ s) x
    rwa [← h0, hσ s hs 0 le_rfl, h0, sub_zero, abs_of_nonneg hs] at this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ n in (U : Filter ℕ), farFunction o x + s - ε < dist o (z n) - dist (σ s) (z n) := by
    filter_upwards [(hseg s hs).filter_mono hU,
      (hc s).eventually (ball_mem_nhds _ (half_pos hε)),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)
        |>.filter_mono hU] with n hn hball hsmall
    obtain ⟨γ, hγ, hsn, he⟩ := hn
    rw [he] at hball
    rcases (dist_nonneg (x := x) (y := z n)).eq_or_lt with h | h
    · rw [← h, div_zero, hγ.1] at hball
      have := hzf n
      linarith [dist_triangle (σ s) x (z n), dist_comm x (σ s)]
    have hr := hγ.dist_right (t := s / dist x (z n)) ⟨by positivity, (div_le_one h).2 hsn⟩
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h.ne'] at hr
    linarith [hzf n, dist_triangle (σ s) (γ (s / dist x (z n))) (z n),
      dist_comm (σ s) (γ (s / dist x (z n))), mem_ball.1 hball]
  rw [← sub_le_iff_le_add]
  refine le_farFunction_of_frequently fun hcon => ?_
  have hz' : Tendsto z U (cocompact X) := by
    rw [← cobounded_eq_cocompact, ← tendsto_dist_left_atTop_iff x]
    exact hlim.mono_left hU
  obtain ⟨n, h1, h2⟩ := ((hz'.eventually hcon).and hev).exists
  exact h1 h2.le

/-- **Compact sublevel sets.** -/
theorem IsNonnegCurved.isCompact_setOf_farFunction_le (hX : IsNonnegCurved X) (o : X) (C : ℝ) :
    IsCompact {x | farFunction o x ≤ C} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (lipschitzWith_farFunction o).continuous continuous_const) ?_
  by_contra hb
  rw [Metric.isBounded_iff_subset_closedBall o] at hb
  push Not at hb
  choose z hzC hzd using fun n : ℕ => not_subset.1 (hb n)
  simp only [mem_closedBall, not_le, mem_ofPred_eq] at hzC hzd
  have hlim : Tendsto (fun n => dist o (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by rw [dist_comm]; exact (hzd n).le) tendsto_natCast_atTop_atTop
  obtain ⟨σ, h0, hσ, U, c, hU, hc, hseg⟩ := exists_limit_ray hX o z hlim
  set t := max C 0 + 1
  have ht : 0 ≤ t := by positivity
  have h1 : farFunction o (σ t) ≤ max C 0 := by
    refine le_of_tendsto (((lipschitzWith_farFunction o).continuous.tendsto _).comp (hc t)) ?_
    filter_upwards [(hseg t ht).filter_mono hU] with n hn
    obtain ⟨γ, hγ, htn, he⟩ := hn
    have hmem : t / dist o (z n) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht dist_nonneg, div_le_one_of_le₀ htn dist_nonneg⟩
    have := hX.farFunction_le o hγ hmem
    rw [farFunction_self, mul_zero, zero_add] at this
    rw [Function.comp_apply, he]
    refine this.trans ((mul_le_mul_of_nonneg_left ((hzC n).trans (le_max_left C 0)) hmem.1).trans ?_)
    exact mul_le_of_le_one_left (le_max_right _ _) hmem.2
  have h2 : t ≤ farFunction o (σ t) := by
    refine le_farFunction_of_frequently ?_
    have hcc : Tendsto σ atTop (cocompact X) := by
      rw [← cobounded_eq_cocompact, ← tendsto_dist_left_atTop_iff o]
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [← h0, hσ 0 le_rfl s hs, zero_sub, abs_neg, abs_of_nonneg hs, id]
    refine hcc.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop t] with s hs
    have h3 := hσ 0 le_rfl s (ht.trans hs)
    have h4 := hσ t ht s (ht.trans hs)
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (ht.trans hs)] at h3
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs)] at h4
    linarith
  exact absurd (h2.trans h1) (by linarith [lt_add_one (max C 0)])

end LocalModels
