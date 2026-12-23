/-
Side functions of staircases.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Glue
import Canon.Lemmas.Surface.FlatCover.Parity.Model
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Side functions of staircases

A side function of a family of pieces is locally constant off the family and, across every
straight stretch with `n` passages, changes by `(-1) ^ n`. A family with an even number of ends
at every point has one, unique up to sign, and it depends, near a point, only on the numbers of
passages near it.

## Main results

* `Surface.FlatCover.IsSideOn`: side functions.
* `Surface.FlatCover.IsPieces.exists_isSide`: existence.
* `Surface.FlatCover.IsSideOn.sameSide`, `IsSideOn.congr`: uniqueness and locality.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] (D : FlatCover G X)

/-- Near `x` the set `L` is the line of constant `d ∘ e`, for `d` the real or imaginary part. -/
structure IsLine (L : Set X) (e : OpenPartialHomeomorph X ℂ) (d : ℂ → ℝ) (x : X) : Prop where
  mem_charts : e ∈ D.charts
  mem_source : x ∈ e.source
  coord : d = Complex.re ∨ d = Complex.im
  eventually_iff : ∀ᶠ y in 𝓝 x, y ∈ L ↔ d (e y) = d (e x)

/-- The function changes by the factor `ε` across the line of constant `d ∘ e` at `x`. -/
def FlipsIn (L : Set X) (f : X → ℤˣ) (e : OpenPartialHomeomorph X ℂ) (d : ℂ → ℝ) (x : X)
    (ε : ℤˣ) : Prop :=
  ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, y ∉ L → f y = σ * if d (e y) < d (e x) then ε else 1

/-- A side function of a family of pieces on a set `U`. -/
structure IsSideOn (g : ι → ℝ → X) (a : ι → ℝ) (f : X → ℤˣ) (U : Set X) : Prop where
  eventually_eq : ∀ x ∈ U, x ∉ pieceSet g a → ∀ᶠ y in 𝓝 x, f y = f x
  flipsIn : ∀ x ∈ U, ∀ (e : OpenPartialHomeomorph X ℂ) (d : ℂ → ℝ) (n : ℕ),
    D.IsLine (pieceSet g a) e d x →
      (∀ᶠ y in 𝓝[≠] x, y ∈ pieceSet g a → multiplicity g a y = n) →
        FlipsIn (pieceSet g a) f e d x ((-1) ^ n)

variable {D} {L : Set X} {f f' : X → ℤˣ} {e e' : OpenPartialHomeomorph X ℂ} {d d' : ℂ → ℝ}
  {x : X} {ε : ℤˣ}

/-- The real and the imaginary part cut out different lines. -/
theorem not_eventually_im_eq_iff_re_eq (z : ℂ) :
    ¬ ∀ᶠ w in 𝓝 z, (w.im = z.im ↔ w.re = z.re) := by
  intro h
  have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[≠] 0) (𝓝 z) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (show Continuous fun t : ℝ => z + (t : ℂ) by fun_prop).tendsto 0
  obtain ⟨t, ht0, ht'⟩ :=
    ((eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({0}ᶜ : Set ℝ)) => ht).and
      (ht.eventually h)).exists
  simp at ht'
  exact ht0 ht'

/-- **Changing the chart.** A change across a line reads the same in every chart in which the set
is a line. -/
theorem FlipsIn.congr_chart (h : D.IsLine L e d x) (h' : D.IsLine L e' d' x)
    (hf : FlipsIn L f e d x ε) : FlipsIn L f e' d' x ε := by
  obtain ⟨s, c, hc⟩ := D.compatible e h.mem_charts e' h'.mem_charts x ⟨h.mem_source, h'.mem_source⟩
  have hlin : ∀ᶠ y in 𝓝 x, d' (e' y) - d' (e' x) = ((s : ℤ) : ℝ) * (d' (e y) - d' (e x)) := by
    filter_upwards [hc] with y hy
    rw [hy, hc.self_of_nhds]
    rcases h'.coord with rfl | rfl <;> simp <;> ring
  have hs : ((s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  have hiff : ∀ᶠ y in 𝓝 x, d (e y) = d (e x) ↔ d' (e y) = d' (e x) := by
    filter_upwards [h.eventually_iff, h'.eventually_iff, hlin] with y h1 h2 h3
    rw [← h1, h2, ← sub_eq_zero, h3, mul_eq_zero, or_iff_right hs, sub_eq_zero]
  have hiff' : ∀ᶠ w in 𝓝 (e x), d w = d (e x) ↔ d' w = d' (e x) := by
    have h1 := e.continuousAt_symm (e.map_source h.mem_source)
    rw [ContinuousAt, e.left_inv h.mem_source] at h1
    filter_upwards [h1.eventually hiff,
      e.open_target.mem_nhds (e.map_source h.mem_source)] with w hw hwt
    rwa [e.right_inv hwt] at hw
  have hdd : d = d' := by
    rcases h.coord with rfl | rfl <;> rcases h'.coord with rfl | rfl
    · rfl
    · exact absurd (hiff'.mono fun w hw => hw.symm) (not_eventually_im_eq_iff_re_eq _)
    · exact absurd hiff' (not_eventually_im_eq_iff_re_eq _)
    · rfl
  subst hdd
  obtain ⟨σ, hσ⟩ := hf
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨σ, ?_⟩
    filter_upwards [hσ, hlin] with y h1 h2 hy
    rw [h1 hy]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [Units.val_one, Int.cast_one, one_mul] at h2
    constructor <;> intro <;> linarith
  · refine ⟨σ * ε, ?_⟩
    filter_upwards [hσ, hlin, h.eventually_iff] with y h1 h2 h3 hy
    have hne : d (e y) ≠ d (e x) := fun he => hy (h3.2 he)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h2
    rw [h1 hy]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt, if_neg (by linarith), mul_one]
    · rw [if_neg (not_lt.2 hgt.le), if_pos (by linarith), mul_one, mul_assoc, Int.units_mul_self,
        mul_one]

/-- Functions agreeing up to sign flip alike. -/
theorem FlipsIn.congr_side (hf : FlipsIn L f e d x ε) (h : Parity.SameSide L f f' x) :
    FlipsIn L f' e d x ε := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ * σ, (hσ.and hτ).mono fun y hy hyL => by rw [hy.2 hyL, hy.1 hyL, mul_assoc]⟩

/-- Two functions with the same flip agree up to sign. -/
theorem FlipsIn.sameSide (hf : FlipsIn L f e d x ε) (hf' : FlipsIn L f' e d x ε) :
    Parity.SameSide L f f' x := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hf'
  refine ⟨τ * σ, (hσ.and hτ).mono fun y hy hyL => ?_⟩
  rw [hy.2 hyL, hy.1 hyL, mul_assoc τ, ← mul_assoc σ, Int.units_mul_self, one_mul]

/-- A line has points as near as wanted to each of its points and different from it. -/
theorem IsLine.exists_near (h : D.IsLine L e d x) {P : X → Prop} (hP : ∀ᶠ y in 𝓝[≠] x, P y) :
    ∃ y, y ≠ x ∧ y ∈ L ∧ P y := by
  obtain ⟨u, hu, hdu⟩ : ∃ u : ℂ, u ≠ 0 ∧ ∀ (t : ℝ) (z : ℂ), d (z + t * u) = d z := by
    rcases h.coord with rfl | rfl
    · exact ⟨I, I_ne_zero, fun t z => by simp⟩
    · exact ⟨1, one_ne_zero, fun t z => by simp⟩
  have hp : Tendsto (fun t : ℝ => e x + (t : ℂ) * u) (𝓝[≠] 0) (𝓝 (e x)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (show Continuous fun t : ℝ => e x + (t : ℂ) * u by fun_prop).tendsto 0
  have hs := (e.continuousAt_symm (e.map_source h.mem_source)).tendsto.comp hp
  rw [e.left_inv h.mem_source] at hs
  obtain ⟨t, ⟨ht, hiff, himp⟩, ht0⟩ := (((hp.eventually (e.open_target.eventually_mem
    (e.map_source h.mem_source))).and ((hs.eventually h.eventually_iff).and
      (hs.eventually (eventually_nhdsWithin_iff.1 hP)))).and self_mem_nhdsWithin).exists
  simp only [Function.comp_apply] at hiff himp
  rw [e.right_inv ht, hdu] at hiff
  have hne : e.symm (e x + (t : ℂ) * u) ≠ x := by
    intro h0
    have h1 := e.right_inv ht
    rw [h0, left_eq_add, mul_eq_zero, ofReal_eq_zero] at h1
    exact h1.elim ht0 hu
  exact ⟨_, hne, hiff.2 rfl, himp hne⟩

/-- The punctured disc is connected. -/
theorem isPreconnected_ball_sdiff_singleton (z : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  have h : Metric.ball z r \ {z} =
      (fun p : ℝ × ℝ => z + p.1 * exp (p.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hw, hwz⟩
      refine ⟨(‖w - z‖, arg (w - z)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hwz), ?_⟩, trivial⟩, ?_⟩
      · rwa [Metric.mem_ball, dist_eq_norm] at hw
      · simp [norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨s, θ⟩, ⟨⟨hs, hsr⟩, -⟩, rfl⟩
      exact ⟨by simpa [Metric.mem_ball, abs_of_pos hs] using hsr, by simp [hs.ne']⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The product of the signs of the four half axes `k` above the quadrant of a point. -/
noncomputable def cornerSign (m : Fin 4 → ℕ) (w : ℂ) : ℤˣ :=
  if 0 < w.re ∧ 0 ≤ w.im then (-1) ^ (m 1 + m 2 + m 3)
  else if w.re ≤ 0 ∧ 0 < w.im then (-1) ^ (m 2 + m 3)
  else if w.re < 0 ∧ w.im ≤ 0 then (-1) ^ m 3
  else 1

/-- The coordinate which is constant on a half axis. -/
noncomputable def axisCoord (k : Fin 4) : ℂ → ℝ :=
  if k = 0 ∨ k = 2 then Complex.im else Complex.re

/-- The coordinate of the horizontal half axes is the imaginary part, that of the vertical ones
the real part. -/
theorem axisCoord_zero : axisCoord 0 = Complex.im := rfl

/-- The coordinate of the upper half axis. -/
theorem axisCoord_one : axisCoord 1 = Complex.re := rfl

/-- The coordinate of the left half axis. -/
theorem axisCoord_two : axisCoord 2 = Complex.im := rfl

/-- The coordinate of the lower half axis. -/
theorem axisCoord_three : axisCoord 3 = Complex.re := rfl

/-- **The flip of the quadrant function.** Across the half axis `k` it changes by `(-1) ^ m k`. -/
theorem cornerSign_flip {m : Fin 4 → ℕ} (hm : Even (∑ k, m k)) (k : Fin 4) {r : ℝ} (hr : 0 < r) :
    ∃ σ : ℤˣ, ∀ᶠ w in 𝓝 ((r : ℂ) * I ^ (k : ℕ)), (m k = 0 ∨ axisCoord k w ≠ 0) →
      cornerSign m w = σ * if axisCoord k w < 0 then (-1) ^ m k else 1 := by
  have heven : (-1 : ℤˣ) ^ (m 0 + m 1 + m 2 + m 3) = 1 := by
    rw [Even.neg_one_pow]
    simpa [Fin.sum_univ_four] using hm
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨(-1) ^ (m 1 + m 2 + m 3), ?_⟩
    filter_upwards [continuous_re.continuousAt.eventually
      (eventually_gt_nhds (b := 0) (by simp [hr]))] with w hw _
    rw [axisCoord_zero]
    rcases lt_or_ge w.im 0 with hi | hi
    · rw [cornerSign, if_neg (by simp [hi.not_ge]), if_neg (by simp [hw.not_ge]),
        if_neg (by simp [hw.le.not_gt]), if_pos hi, ← pow_add,
        show m 1 + m 2 + m 3 + m 0 = m 0 + m 1 + m 2 + m 3 by ring, heven]
    · rw [cornerSign, if_pos ⟨hw, hi⟩, if_neg hi.not_gt, mul_one]
  · refine ⟨(-1) ^ (m 1 + m 2 + m 3), ?_⟩
    filter_upwards [continuous_im.continuousAt.eventually
      (eventually_gt_nhds (b := 0) (by simp [hr]))] with w hw h0
    rw [axisCoord_one] at h0 ⊢
    rcases lt_trichotomy w.re 0 with hi | hi | hi
    · rw [cornerSign, if_neg (by simp [hi.le.not_gt]), if_pos ⟨hi.le, hw⟩, if_pos hi, ← pow_add,
        show m 1 + m 2 + m 3 + m 1 = m 1 + m 1 + (m 2 + m 3) by ring, pow_add _ (m 1 + m 1),
        pow_add _ (m 1), Int.units_mul_self, one_mul]
    · rw [cornerSign, if_neg (by simp [hi]), if_pos ⟨hi.le, hw⟩, if_neg (by simp [hi]), mul_one,
        h0.resolve_right (by simp [hi]), zero_add]
    · rw [cornerSign, if_pos ⟨hi, hw.le⟩, if_neg hi.le.not_gt, mul_one]
  · refine ⟨(-1) ^ (m 2 + m 3), ?_⟩
    filter_upwards [continuous_re.continuousAt.eventually
      (eventually_lt_nhds (b := 0) (by simp [pow_succ, hr]))] with w hw h0
    rw [axisCoord_two] at h0 ⊢
    rcases lt_trichotomy w.im 0 with hi | hi | hi
    · rw [cornerSign, if_neg (by simp [hw.le.not_gt]), if_neg (by simp [hi.le.not_gt]),
        if_pos ⟨hw, hi.le⟩, if_pos hi, ← pow_add,
        show m 2 + m 3 + m 2 = m 2 + m 2 + m 3 by ring, pow_add _ (m 2 + m 2), pow_add _ (m 2),
        Int.units_mul_self, one_mul]
    · rw [cornerSign, if_neg (by simp [hw.le.not_gt]), if_neg (by simp [hi]),
        if_pos ⟨hw, hi.le⟩, if_neg (by simp [hi]), mul_one, h0.resolve_right (by simp [hi]),
        zero_add]
    · rw [cornerSign, if_neg (by simp [hw.le.not_gt]), if_pos ⟨hw.le, hi⟩, if_neg hi.le.not_gt,
        mul_one]
  · refine ⟨1, ?_⟩
    filter_upwards [continuous_im.continuousAt.eventually
      (eventually_lt_nhds (b := 0) (by simp [pow_succ, hr]))] with w hw _
    rw [axisCoord_three, one_mul, cornerSign, if_neg (by simp [hw.not_ge]),
      if_neg (by simp [hw.le.not_gt])]
    rcases lt_or_ge w.re 0 with hi | hi
    · rw [if_pos ⟨hi, hw.le⟩, if_pos hi]
    · rw [if_neg (by simp [hi.not_gt]), if_neg hi.not_gt]

/-- A coordinate of a difference is the difference of the coordinates. -/
theorem axisCoord_sub (k : Fin 4) (z w : ℂ) :
    axisCoord k (z - w) = axisCoord k z - axisCoord k w := by
  rcases em (k = 0 ∨ k = 2) with h | h <;> simp [axisCoord, h]

variable {g : ι → ℝ → X} {a : ι → ℝ}

/-- Off a closed set the quotient of two sides agrees near each point. -/
theorem IsSideOn.sameSide_of_notMem {U U' : Set X} (hf : D.IsSideOn g a f U)
    (hf' : D.IsSideOn g a f' U') (hx : x ∈ U) (hx' : x ∈ U') (hxL : x ∉ pieceSet g a) :
    Parity.SameSide (pieceSet g a) f f' x :=
  Parity.SameSide.of_eventually_eq (hf.eventually_eq x hx hxL) (hf'.eventually_eq x hx' hxL)

/-- **Locality.** A side function of a family is one of every family with as many passages
through each point of an open set. -/
theorem IsSideOn.congr_family {ι' : Type*} {g' : ι' → ℝ → X} {a' : ι' → ℝ} [T2Space X]
    (hP : D.IsPieces g a) (hP' : D.IsPieces g' a') {U : Set X} (hf : D.IsSideOn g a f U)
    (hU : IsOpen U) (h : ∀ y ∈ U, multiplicity g' a' y = multiplicity g a y) :
    D.IsSideOn g' a' f U := by
  have hiff : ∀ y ∈ U, y ∈ pieceSet g' a' ↔ y ∈ pieceSet g a := fun y hy => by
    rw [hP.mem_pieceSet_iff, hP'.mem_pieceSet_iff, h y hy]
  refine ⟨fun x hx hxL => hf.eventually_eq x hx (mt (hiff x hx).2 hxL),
    fun x hx e d n hl hn => ?_⟩
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have hl' : D.IsLine (pieceSet g a) e d x :=
    ⟨hl.mem_charts, hl.mem_source, hl.coord, (hl.eventually_iff.and hev).mono fun y hy => by
      rw [← hiff y hy.2, hy.1]⟩
  obtain ⟨σ, hσ⟩ := hf.flipsIn x hx e d n hl'
    ((hn.and (hev.filter_mono nhdsWithin_le_nhds)).mono fun y hy hyL => by
      rw [← h y hy.2, hy.1 ((hiff y hy.2).2 hyL)])
  exact ⟨σ, (hσ.and hev).mono fun y hy hyL => hy.1 (mt (hiff y hy.2).2 hyL)⟩

/-- **Near a point the family consists of lines.** Around a point in a natural chart, in a small
punctured neighbourhood, each point of the family lies on a line with a constant number of
passages. -/
theorem IsPieces.exists_lines [T2Space X] (hP : D.IsPieces g a)
    (he : e ∈ D.charts) (hx : x ∈ e.source) :
    ∃ (ρ : ℝ) (m : Fin 4 → ℕ), 0 < ρ ∧ Metric.ball (e x) ρ ⊆ e.target ∧
      (Even (∑ k, m k) ↔ Even (ends g a x)) ∧
      (∀ (k : Fin 4) (r : ℝ), 0 < r → r < ρ →
        multiplicity g a (e.symm (e x + r * I ^ (k : ℕ))) = m k) ∧
      ∀ z ∈ e.source, e z ∈ Metric.ball (e x) ρ → z ≠ x → z ∈ pieceSet g a →
        ∃ (k : Fin 4) (r : ℝ), 0 < r ∧ e z = e x + r * I ^ (k : ℕ) ∧ m k ≠ 0 ∧
          D.IsLine (pieceSet g a) e (axisCoord k) z ∧ axisCoord k (e z) = axisCoord k (e x) ∧
          ∀ᶠ y in 𝓝 z, y ∈ pieceSet g a → multiplicity g a y = m k := by
  obtain ⟨ρ, m, hρ, htar, hpar, hcount, hon, -⟩ := hP.exists_model he hx
  refine ⟨ρ, m, hρ, htar, hpar, hcount, fun z hz hzb hne hzL => ?_⟩
  obtain ⟨k, r, hr, hez⟩ := hon z hz hzb hzL hne
  have hrρ : r < ρ := by
    rwa [Metric.mem_ball, dist_eq_norm, hez, add_sub_cancel_left, norm_mul_I_pow,
      abs_of_pos hr] at hzb
  have hmult : ∀ (y : X) (r' : ℝ), y ∈ e.source → 0 < r' → r' < ρ →
      e y = e x + r' * I ^ (k : ℕ) → multiplicity g a y = m k := by
    intro y r' hy hr' hr'ρ hey
    rw [← hcount k r' hr' hr'ρ, ← hey, e.left_inv hy]
  have hk : axisCoord k (e z) = axisCoord k (e x) := by
    rw [← sub_eq_zero, ← axisCoord_sub, hez, add_sub_cancel_left]
    fin_cases k <;> simp [axisCoord, pow_succ]
  have hm0 : m k ≠ 0 := hmult z r hz hr hrρ hez ▸ hP.mem_pieceSet_iff.1 hzL
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ e.source ∧ e y ∈ Metric.ball (e x) ρ ∧ ‖e y - e z‖ < r / 2 :=
    (e.open_source.eventually_mem hz).and (((e.continuousAt hz).eventually
      (Metric.isOpen_ball.eventually_mem hzb)).and
        (((e.continuousAt hz).sub continuousAt_const).norm.eventually
          (eventually_lt_nhds (by simpa using hr))))
  -- a nearby point of the family is on the same half axis
  have hray : ∀ᶠ y in 𝓝 z, (y ∈ pieceSet g a ↔ axisCoord k (e y) = axisCoord k (e z)) ∧
      (y ∈ pieceSet g a → multiplicity g a y = m k) := by
    filter_upwards [hnear] with y ⟨hy, hyb, hyd⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyb
    have hfwd : y ∈ pieceSet g a → ∃ r' : ℝ, 0 < r' ∧ e y = e x + r' * I ^ (k : ℕ) := by
      intro hyL
      have hyne : y ≠ x := by
        rintro rfl
        rw [hez, sub_add_cancel_left, norm_neg, norm_mul_I_pow, abs_of_pos hr] at hyd
        linarith
      obtain ⟨j, r', hr', hey⟩ := hon y hy (by rwa [Metric.mem_ball, dist_eq_norm]) hyL hyne
      obtain rfl : j = k := by
        by_contra hjk
        rw [hey, hez, add_sub_add_left_eq_sub] at hyd
        have h1 := (Complex.abs_re_le_norm _).trans_lt hyd
        have h2 := (Complex.abs_im_le_norm _).trans_lt hyd
        rw [abs_lt] at h1 h2
        fin_cases j <;> fin_cases k <;> simp [pow_succ] at h1 h2 hjk <;> linarith
      exact ⟨r', hr', hey⟩
    have hbwd : axisCoord k (e y) = axisCoord k (e z) →
        ∃ r' : ℝ, 0 < r' ∧ e y = e x + r' * I ^ (k : ℕ) := by
      intro h
      have h1 := (Complex.abs_re_le_norm _).trans_lt hyd
      have h2 := (Complex.abs_im_le_norm _).trans_lt hyd
      rw [abs_lt] at h1 h2
      rw [hez] at h h1 h2
      fin_cases k
      · exact ⟨(e y - e x).re, by simp at h1 ⊢; linarith,
          Complex.ext (by simp) (by simpa [axisCoord] using h)⟩
      · exact ⟨(e y - e x).im, by simp at h2 ⊢; linarith,
          Complex.ext (by simpa [axisCoord] using h) (by simp)⟩
      · exact ⟨-(e y - e x).re, by simp [pow_succ] at h1 ⊢; linarith,
          Complex.ext (by simp [pow_succ]) (by simpa [axisCoord, pow_succ] using h)⟩
      · exact ⟨-(e y - e x).im, by simp [pow_succ] at h2 ⊢; linarith,
          Complex.ext (by simpa [axisCoord, pow_succ] using h) (by simp [pow_succ])⟩
    have hval : (∃ r' : ℝ, 0 < r' ∧ e y = e x + r' * I ^ (k : ℕ)) →
        multiplicity g a y = m k := by
      rintro ⟨r', hr', hey⟩
      refine hmult y r' hy hr' ?_ hey
      rwa [hey, add_sub_cancel_left, norm_mul_I_pow, abs_of_pos hr'] at hyb
    refine ⟨⟨fun hyL => ?_, fun h => hP.mem_pieceSet_iff.2 (hval (hbwd h) ▸ hm0)⟩,
      fun hyL => hval (hfwd hyL)⟩
    obtain ⟨r', -, hey⟩ := hfwd hyL
    rw [hk, ← sub_eq_zero, ← axisCoord_sub, hey, add_sub_cancel_left]
    fin_cases k <;> simp [axisCoord, pow_succ]
  refine ⟨k, r, hr, hez, hm0, ⟨he, hz, ?_, hray.mono fun y hy => hy.1⟩, hk,
    hray.mono fun y hy => hy.2⟩
  rcases em (k = 0 ∨ k = 2) with h | h <;> simp [axisCoord, h]

/-- The complement of a family is dense. -/
theorem IsPieces.dense_compl [T2Space X] (hP : D.IsPieces g a) : Dense (pieceSet g a)ᶜ := by
  intro x
  by_cases hxL : x ∈ pieceSet g a
  swap
  · exact subset_closure hxL
  obtain ⟨e, he, hx⟩ := hP.exists_chart_of_mem hxL
  obtain ⟨ρ, m, hρ, htar, -, -, hlines⟩ := hP.exists_lines he hx
  have hp : Tendsto (fun t : ℝ => e x + (t : ℂ) * (1 + I)) (𝓝[>] 0) (𝓝 (e x)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (show Continuous fun t : ℝ => e x + (t : ℂ) * (1 + I) by fun_prop).tendsto 0
  have hs := (e.continuousAt_symm (e.map_source hx)).tendsto.comp hp
  rw [e.left_inv hx] at hs
  refine mem_closure_of_tendsto hs ?_
  filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hρ), self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t) hL
  have hy := e.right_inv (htar ht)
  simp only [Function.comp_apply] at hL
  have hne : e.symm (e x + (t : ℂ) * (1 + I)) ≠ x := by
    intro h
    rw [h] at hy
    have := congrArg Complex.re hy
    simp at this
    linarith
  obtain ⟨k, r, -, hr, -⟩ := hlines _ (e.map_target (htar ht)) (hy.symm ▸ ht) hne hL
  rw [hy, add_right_inj] at hr
  fin_cases k <;> simp [Complex.ext_iff, pow_succ] at hr <;> linarith

/-- **Uniqueness at a point.** Two side functions on a punctured neighbourhood of a point in a
natural chart agree up to sign near it. -/
theorem IsSideOn.sameSide_of_punctured [T2Space X] {U : Set X} (hP : D.IsPieces g a)
    (he : e ∈ D.charts) (hx : x ∈ e.source) (hU : U ∈ 𝓝 x) (hf : D.IsSideOn g a f (U \ {x}))
    (hf' : D.IsSideOn g a f' (U \ {x})) (hxL : x ∈ pieceSet g a) :
    Parity.SameSide (pieceSet g a) f f' x := by
  obtain ⟨ρ, m, hρ, -, -, -, hlines⟩ := hP.exists_lines he hx
  have h1 := e.continuousAt_symm (e.map_source hx)
  rw [ContinuousAt, e.left_inv hx] at h1
  obtain ⟨ρ', hρ', hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (h1 hU)
    (e.open_target.mem_nhds (e.map_source hx))) (Metric.ball_mem_nhds _ hρ))
  set W := e.symm '' (Metric.ball (e x) ρ' \ {e x}) with hWdef
  have hW : IsPreconnected W := (isPreconnected_ball_sdiff_singleton _ _).image _
    (e.continuousOn_symm.mono fun z hz => (hsub hz.1).1.2)
  have hsame : ∀ z ∈ W, Parity.SameSide (pieceSet g a) f f' z := by
    rintro _ ⟨w, ⟨hw, hwx⟩, rfl⟩
    obtain ⟨⟨hwU, hwt⟩, hwb⟩ := hsub hw
    have hew := e.right_inv hwt
    have hne : e.symm w ≠ x := fun h => hwx (by rw [mem_singleton_iff, ← hew, h])
    have hzU : e.symm w ∈ U \ {x} := ⟨hwU, hne⟩
    by_cases hzL : e.symm w ∈ pieceSet g a
    · obtain ⟨k, r, -, -, -, hl, -, hn⟩ :=
        hlines _ (e.map_target hwt) (by rw [hew]; exact hwb) hne hzL
      exact (hf.flipsIn _ hzU _ _ _ hl (hn.filter_mono nhdsWithin_le_nhds)).sameSide
        (hf'.flipsIn _ hzU _ _ _ hl (hn.filter_mono nhdsWithin_le_nhds))
    · exact hf.sameSide_of_notMem hf' hzU hzU hzL
  obtain ⟨σ, hσ⟩ := Parity.exists_forall_eq_mul hW hP.dense_compl hsame
  refine ⟨σ, ?_⟩
  filter_upwards [e.open_source.eventually_mem hx, (e.continuousAt hx).eventually
    (Metric.ball_mem_nhds _ hρ')] with y hy hyb hyL
  exact hσ y ⟨e y, ⟨hyb, fun h => hyL ((e.injOn hy hx (by simpa using h)).symm ▸ hxL)⟩,
    e.left_inv hy⟩ hyL

/-- Two side functions agree up to sign near each point where both are defined. -/
theorem IsSideOn.sameSide [T2Space X] {U U' : Set X} (hP : D.IsPieces g a)
    (hf : D.IsSideOn g a f U) (hf' : D.IsSideOn g a f' U') (hU : U ∈ 𝓝 x) (hU' : U' ∈ 𝓝 x) :
    Parity.SameSide (pieceSet g a) f f' x := by
  by_cases hxL : x ∈ pieceSet g a
  · obtain ⟨e, he, hx⟩ := hP.exists_chart_of_mem hxL
    refine IsSideOn.sameSide_of_punctured (U := U ∩ U') hP he hx
      (inter_mem hU hU') ⟨fun y hy => hf.eventually_eq y hy.1.1,
        fun y hy => hf.flipsIn y hy.1.1⟩
      ⟨fun y hy => hf'.eventually_eq y hy.1.2, fun y hy => hf'.flipsIn y hy.1.2⟩ hxL
  · exact hf.sameSide_of_notMem hf' (mem_of_mem_nhds hU) (mem_of_mem_nhds hU') hxL

/-- **A local side function.** Around a point of the family where an even number of pieces end
there is a side function. -/
theorem IsPieces.exists_isSideOn [T2Space X] (hP : D.IsPieces g a) (hev : Even (ends g a x))
    (hxL : x ∈ pieceSet g a) : ∃ (U : Set X) (s : X → ℤˣ), IsOpen U ∧ x ∈ U ∧ D.IsSideOn g a s U := by
  obtain ⟨e, he, hx⟩ := hP.exists_chart_of_mem hxL
  obtain ⟨ρ, m, hρ, htar, hpar, hcount, hlines⟩ := hP.exists_lines he hx
  have hm : Even (∑ k, m k) := hpar.2 hev
  set V := e.source ∩ e ⁻¹' Metric.ball (e x) ρ
  have hVo : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxV : x ∈ V := ⟨hx, Metric.mem_ball_self hρ⟩
  set s : X → ℤˣ := fun y => cornerSign m (e y - e x)
  have hsub : ∀ z ∈ e.source, Tendsto (fun y => e y - e x) (𝓝 z) (𝓝 (e z - e x)) := fun z hz =>
    ((e.continuousAt hz).sub continuousAt_const).tendsto
  -- off the family the quadrant function is constant
  have hout : ∀ z ∈ V, z ∉ pieceSet g a → ∀ᶠ y in 𝓝 z, s y = s z := by
    rintro z ⟨hz, hzb⟩ hzL
    have hne : z ≠ x := fun h => hzL (h ▸ hxL)
    have hew : e z - e x ≠ 0 := sub_ne_zero.2 fun h => hne (e.injOn hz hx h)
    by_cases hax : (e z - e x).re = 0 ∨ (e z - e x).im = 0
    · obtain ⟨k, r, hr, hk⟩ : ∃ (k : Fin 4) (r : ℝ), 0 < r ∧ e z - e x = r * I ^ (k : ℕ) := by
        rcases hax with h | h
        · rcases lt_or_gt_of_ne (fun h' => hew (Complex.ext h h') : (e z - e x).im ≠ 0) with hi | hi
          · exact ⟨3, -(e z - e x).im, neg_pos.2 hi,
              Complex.ext (by simp [pow_succ, h]) (by simp [pow_succ])⟩
          · exact ⟨1, (e z - e x).im, hi, Complex.ext (by simp [h]) (by simp)⟩
        · rcases lt_or_gt_of_ne (fun h' => hew (Complex.ext h' h) : (e z - e x).re ≠ 0) with hi | hi
          · exact ⟨2, -(e z - e x).re, neg_pos.2 hi,
              Complex.ext (by simp [pow_succ]) (by simp [pow_succ, h])⟩
          · exact ⟨0, (e z - e x).re, hi, Complex.ext (by simp) (by simp [h])⟩
      have hm0 : m k = 0 := by
        by_contra h0
        refine hzL (hP.mem_pieceSet_iff.2 ?_)
        have hez : e z = e x + r * I ^ (k : ℕ) := sub_eq_iff_eq_add'.1 hk
        have hrρ : r < ρ := by
          rwa [mem_preimage, Metric.mem_ball, dist_eq_norm, hk, norm_mul_I_pow,
            abs_of_pos hr] at hzb
        rw [← e.left_inv hz, hez, hcount k r hr hrρ]
        exact h0
      obtain ⟨σ, hσ⟩ := cornerSign_flip hm k hr
      rw [← hk] at hσ
      have h1 : ∀ᶠ y in 𝓝 z, s y = σ := by
        filter_upwards [(hsub z hz).eventually hσ] with y hy
        simp only [s]
        rw [hy (Or.inl hm0), hm0, pow_zero, ite_self, mul_one]
      exact h1.mono fun y hy => hy.trans h1.self_of_nhds.symm
    · push Not at hax
      have hev : ∀ᶠ w in 𝓝 (e z - e x),
          (0 < w.re ↔ 0 < (e z - e x).re) ∧ (0 < w.im ↔ 0 < (e z - e x).im) ∧
            w.re ≠ 0 ∧ w.im ≠ 0 := by
        have hsgn : ∀ {F : ℂ → ℝ}, Continuous F → ∀ {w₀ : ℂ}, F w₀ ≠ 0 →
            ∀ᶠ w in 𝓝 w₀, (0 < F w ↔ 0 < F w₀) ∧ F w ≠ 0 := by
          intro F hF w₀ h0
          rcases lt_or_gt_of_ne h0 with h | h
          · filter_upwards [hF.continuousAt.eventually (eventually_lt_nhds h)] with w hw
            exact ⟨iff_of_false hw.le.not_gt h.le.not_gt, hw.ne⟩
          · filter_upwards [hF.continuousAt.eventually (eventually_gt_nhds h)] with w hw
            exact ⟨iff_of_true hw h, hw.ne'⟩
        filter_upwards [hsgn continuous_re hax.1, hsgn continuous_im hax.2] with w h1 h2
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      filter_upwards [(hsub z hz).eventually hev] with y ⟨h1, h2, h3, h4⟩
      simp only [s, cornerSign]
      have n1 : ∀ {u : ℝ}, u ≠ 0 → (0 ≤ u ↔ 0 < u) := fun h => h.symm.le_iff_lt
      have n2 : ∀ {u : ℝ}, u ≠ 0 → (u ≤ 0 ↔ ¬ 0 < u) ∧ (u < 0 ↔ ¬ 0 < u) := fun h =>
        ⟨not_lt.symm, ⟨fun h' => h'.le.not_gt, fun h' => lt_of_le_of_ne (not_lt.1 h') h⟩⟩
      simp only [n1 h4, (n2 h3).1, (n2 h3).2, (n2 h4).1, n1 hax.2, (n2 hax.1).1, (n2 hax.1).2,
        (n2 hax.2).1, h1, h2]
  -- across a half axis it flips
  have hflip : D.IsSideOn g a s (V \ {x}) := by
    refine ⟨fun z hz => hout z hz.1, fun z hz e' d n hl hn => ?_⟩
    have hzL : z ∈ pieceSet g a := hl.eventually_iff.self_of_nhds.2 rfl
    obtain ⟨k, r, hr, hez, -, hl0, hk, hn0⟩ := hlines z hz.1.1 hz.1.2 hz.2 hzL
    obtain ⟨y, -, hyL, hny, hny0⟩ :=
      hl.exists_near (hn.and (hn0.filter_mono nhdsWithin_le_nhds))
    obtain rfl : n = m k := (hny hyL).symm.trans (hny0 hyL)
    refine FlipsIn.congr_chart hl0 hl ?_
    obtain ⟨σ, hσ⟩ := cornerSign_flip hm k hr
    rw [show (r : ℂ) * I ^ (k : ℕ) = e z - e x by rw [hez]; ring] at hσ
    refine ⟨σ, ?_⟩
    filter_upwards [(hsub z hz.1.1).eventually hσ, hl0.eventually_iff] with y hy hiff hyL
    simp only [s]
    rw [hy (Or.inr ?_), axisCoord_sub, ← hk]
    · simp only [sub_neg]
    · rw [axisCoord_sub, ← hk, sub_ne_zero]
      exact fun h => hyL (hiff.2 h)
  refine ⟨V, s, hVo, hxV, ⟨fun z hz => hout z hz, fun z hz e' d n hl hn => ?_⟩⟩
  rcases eq_or_ne z x with rfl | hne
  swap
  · exact hflip.flipsIn z ⟨hz, hne⟩ e' d n hl hn
  -- at the centre compare with the step across the line
  set φ : X → ℤˣ := fun y => if d (e' y) < d (e' z) then (-1) ^ n else 1
  have hφflip : FlipsIn (pieceSet g a) φ e' d z ((-1) ^ n) :=
    ⟨1, Eventually.of_forall fun y _ => (one_mul _).symm⟩
  obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1
    (hl.eventually_iff.and ((eventually_nhdsWithin_iff.1 hn).and
      (e'.open_source.eventually_mem hl.mem_source)))
  have hφ : D.IsSideOn g a φ ((W ∩ V) \ {z}) := by
    refine ⟨fun y hy hyL => ?_, fun y hy e'' d' n' hl' hn' => ?_⟩
    · obtain ⟨hiff, -, hys⟩ := hW y hy.1.1
      have hc : ContinuousAt (fun w => d (e' w)) y := by
        rcases hl.coord with rfl | rfl
        exacts [continuous_re.continuousAt.comp (e'.continuousAt hys),
          continuous_im.continuousAt.comp (e'.continuousAt hys)]
      simp only [φ]
      rcases lt_or_gt_of_ne (fun h => hyL (hiff.2 h) : d (e' y) ≠ d (e' z)) with h | h
      · filter_upwards [hc.eventually (eventually_lt_nhds h)] with w hw
        rw [if_pos h, if_pos hw]
      · filter_upwards [hc.eventually (eventually_gt_nhds h)] with w hw
        rw [if_neg h.not_gt, if_neg hw.not_gt]
    · have hyL : y ∈ pieceSet g a := hl'.eventually_iff.self_of_nhds.2 rfl
      obtain ⟨hiff, -, hys⟩ := hW y hy.1.1
      have hl'' : D.IsLine (pieceSet g a) e' d y :=
        ⟨hl.mem_charts, hys, hl.coord, (eventually_of_mem (hWo.mem_nhds hy.1.1) fun w hw => by
          rw [(hW w hw).1, hiff.1 hyL])⟩
      obtain ⟨w, -, hwL, hw1, hw2⟩ := hl'.exists_near
        (hn'.and ((hWo.eventually_mem hy.1.1).and
          (eventually_ne_nhds (mem_singleton_iff.not.1 hy.2)) |>.filter_mono nhdsWithin_le_nhds))
      obtain rfl : n' = n := (hw1 hwL).symm.trans ((hW w hw2.1).2.1 hw2.2 hwL)
      refine FlipsIn.congr_chart hl'' hl' ⟨1, Eventually.of_forall fun w _ => ?_⟩
      simp only [φ, one_mul, hiff.1 hyL]
  refine hφflip.congr_side ?_
  exact hφ.sameSide_of_punctured (U := W ∩ V) hP he hx
    (inter_mem (hWo.mem_nhds hzW) (hVo.mem_nhds hxV))
    ⟨fun y hy => hflip.eventually_eq y ⟨hy.1.2, hy.2⟩,
      fun y hy => hflip.flipsIn y ⟨hy.1.2, hy.2⟩⟩ hxL

/-- Off the family the constant one is a side function. -/
theorem isSideOn_compl_pieceSet :
    D.IsSideOn g a (fun _ => 1) (pieceSet g a)ᶜ :=
  ⟨fun _ _ _ => Eventually.of_forall fun _ => rfl,
    fun _ hx _ _ _ hl _ => absurd (hl.eventually_iff.self_of_nhds.2 rfl) hx⟩

/-- **Local side functions everywhere.** Around each point where an even number of pieces end
there is a side function. -/
theorem IsPieces.exists_isSideOn_of_even [T2Space X] (hP : D.IsPieces g a)
    (hev : Even (ends g a x)) :
    ∃ (U : Set X) (s : X → ℤˣ), IsOpen U ∧ x ∈ U ∧ D.IsSideOn g a s U := by
  by_cases hxL : x ∈ pieceSet g a
  · exact hP.exists_isSideOn hev hxL
  · exact ⟨_, _, hP.isClosed_pieceSet.isOpen_compl, hxL, isSideOn_compl_pieceSet⟩

/-- **The side function of a cycle.** On a simply connected space a family with an even number of
ends at every point has a side function. -/
theorem IsPieces.exists_isSide [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hP : D.IsPieces g a) (hev : ∀ x, Even (ends g a x)) :
    ∃ f, D.IsSideOn g a f univ := by
  choose U s hUo hxU hs using fun x => hP.exists_isSideOn_of_even (hev x)
  obtain ⟨f, hf, hfU⟩ := Parity.exists_side hUo (fun x => ⟨x, hxU x⟩) hP.isClosed_pieceSet
    hP.dense_compl (fun i x hx => (hs i).eventually_eq x hx.1 hx.2)
    fun i j x hx => (hs i).sameSide hP (hs j) ((hUo i).mem_nhds hx.1) ((hUo j).mem_nhds hx.2)
  exact ⟨f, fun x _ hxL => hf x hxL, fun x _ e d n hl hn =>
    ((hs x).flipsIn x (hxU x) e d n hl hn).congr_side (hfU x x (hxU x))⟩

end Surface.FlatCover
