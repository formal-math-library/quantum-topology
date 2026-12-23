import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Interpolation
import Mathlib.Order.Monotone.Union

/-!
# The quadrant domain with the ellipses upright

A shear of the half-space makes the two ellipse quarters in the sides of the quadrant domain
vertical: on the sides the new coordinate is the size of the ellipse through the point, shifted.

## Main definitions

* `Canon.SeifertHandle.ellipseSize`: the size of the ellipse through a point of a side;
* `Canon.SeifertHandle.ellipseChartFun`, `Canon.SeifertHandle.ellipseChartInv`: the domain as a half-space in these coordinates.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- The size of the ellipse `u² + (4φ/3)² = 1` through the point `(u, φ)`. -/
def ellipseSize (u φ : ℝ) : ℝ := √(u ^ 2 + (4 * φ / 3) ^ 2)

theorem ellipseSize_sq (u φ : ℝ) : ellipseSize u φ ^ 2 = u ^ 2 + (4 * φ / 3) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem ellipseSize_nonneg (u φ : ℝ) : 0 ≤ ellipseSize u φ := Real.sqrt_nonneg _

theorem le_ellipseSize {u φ : ℝ} : |u| ≤ ellipseSize u φ ∧ |4 * φ / 3| ≤ ellipseSize u φ :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (4 * φ / 3)]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg u])⟩

/-- The shifted size on a half-line, made the identity from three on. -/
def ellipseLevelHalf (σ w : ℝ) : ℝ :=
  if w ≤ 6 / 5 then ellipseSize w σ - 2 / 3
  else if w ≤ 3 then ellipseSize (6 / 5) σ - 2 / 3 +
    (3 - (ellipseSize (6 / 5) σ - 2 / 3)) * (w - 6 / 5) * (5 / 9)
  else w

theorem continuous_ellipseLevelHalf : Continuous fun p : ℝ × ℝ => ellipseLevelHalf p.1 p.2 := by
  refine continuous_if_le continuous_snd continuous_const
    (by unfold ellipseSize; fun_prop) ?_ fun p hp => ?_
  · refine Continuous.continuousOn ?_
    refine continuous_if_le continuous_snd continuous_const
      (by unfold ellipseSize; fun_prop) (by fun_prop) fun p hp => ?_
    rw [hp]; ring
  · rw [hp, if_pos (by norm_num)]; ring

theorem ellipseSize_top_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : ellipseSize (6 / 5) σ ≤ 2 := by
  rw [ellipseSize, Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [hσ.1, hσ.2]⟩

theorem strictMonoOn_ellipseLevelHalf {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (ellipseLevelHalf σ) (Ici 0) := fun a ha b _ h => by
  have ha0 : 0 ≤ a := ha
  have hQ := ellipseSize_top_le hσ
  have hmono : ∀ x y : ℝ, 0 ≤ x → x < y → ellipseSize x σ < ellipseSize y σ := fun x y hx hxy =>
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  unfold ellipseLevelHalf
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · linarith [hmono a b ha0 h]
  · have : ellipseSize a σ ≤ ellipseSize (6 / 5) σ := by
      rcases h₁.eq_or_lt with rfl | h'
      · exact le_rfl
      · exact (hmono a _ ha0 h').le
    nlinarith
  · have : ellipseSize a σ ≤ ellipseSize (6 / 5) σ := by
      rcases h₁.eq_or_lt with rfl | h'
      · exact le_rfl
      · exact (hmono a _ ha0 h').le
    linarith
  all_goals nlinarith

/-- The shifted size on the line, odd under the exchange of the two sides. -/
def ellipseLevel (σ w : ℝ) : ℝ :=
  if 0 ≤ w then ellipseLevelHalf σ w else -ellipseLevelHalf (1 - σ) (-w)

theorem ellipseLevelHalf_zero {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ellipseLevelHalf σ 0 = 4 * σ / 3 - 2 / 3 := by
  rw [ellipseLevelHalf, if_pos (by norm_num), ellipseSize, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (by linarith [hσ.1])]

theorem one_sub_mem {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : 1 - σ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hσ.2], by linarith [hσ.1]⟩

theorem continuous_ellipseLevel : Continuous fun p : ℝ × ℝ => ellipseLevel (clampUnit p.1) p.2 := by
  have hc : Continuous fun p : ℝ × ℝ => clampUnit p.1 := continuous_clampUnit.comp continuous_fst
  refine continuous_if_le continuous_const continuous_snd
    (continuous_ellipseLevelHalf.comp (hc.prodMk continuous_snd)).continuousOn
    (continuous_ellipseLevelHalf.comp
      ((continuous_const.sub hc).prodMk continuous_snd.neg)).neg.continuousOn fun p hp => ?_
  have h : clampUnit p.1 ∈ Icc (0 : ℝ) 1 := ⟨clampUnit_nonneg _, clampUnit_le_one _⟩
  simp only [← hp, neg_zero, ellipseLevelHalf_zero h,
    ellipseLevelHalf_zero (one_sub_mem h)]
  ring

theorem strictMono_ellipseLevel {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    StrictMono (ellipseLevel σ) := by
  refine StrictMonoOn.Iic_union_Ici (a := 0) (fun a ha b hb h => ?_) (fun a ha b hb h => ?_)
  · have ha' : a ≤ 0 := ha
    have hb' : b ≤ 0 := hb
    have e : ∀ x ≤ (0 : ℝ), ellipseLevel σ x = -ellipseLevelHalf (1 - σ) (-x) := fun x hx => by
      rcases hx.eq_or_lt with rfl | hx
      · rw [ellipseLevel, if_pos le_rfl, neg_zero, ellipseLevelHalf_zero hσ,
          ellipseLevelHalf_zero (one_sub_mem hσ)]
        ring
      · rw [ellipseLevel, if_neg hx.not_ge]
    rw [e a ha', e b hb']
    exact neg_lt_neg (strictMonoOn_ellipseLevelHalf (one_sub_mem hσ)
      (show (0 : ℝ) ≤ -b by linarith) (show (0 : ℝ) ≤ -a by linarith) (by linarith))
  · rw [ellipseLevel, ellipseLevel, if_pos (show (0 : ℝ) ≤ a from ha),
      if_pos (show (0 : ℝ) ≤ b from hb)]
    exact strictMonoOn_ellipseLevelHalf hσ ha hb h

theorem ellipseLevel_eq_self {σ w : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (h : 3 ≤ |w|) :
    ellipseLevel σ w = w := by
  have e : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x, 3 ≤ x → ellipseLevelHalf σ x = x := fun σ hσ x hx => by
    unfold ellipseLevelHalf
    split_ifs with h₁ h₂
    · linarith
    · rw [show x = 3 by linarith]; ring
    · rfl
  rcases le_or_gt 0 w with hw | hw
  · rw [ellipseLevel, if_pos hw, e σ hσ w (by rwa [abs_of_nonneg hw] at h)]
  · rw [ellipseLevel, if_neg hw.not_ge,
      e _ (one_sub_mem hσ) (-w) (by rwa [abs_of_neg hw] at h), neg_neg]

/-- The motion along the line that makes the ellipses upright, tapered off the strip. -/
def ellipseTilt : FibreShear (ℝ × ℝ) where
  toFun x w := (1 - taper x.1 x.2) * w + taper x.1 x.2 * ellipseLevel (clampUnit x.1) w
  continuous := by
    have h := continuous_ellipseLevel.comp
      (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
    have ht : Continuous fun p : (ℝ × ℝ) × ℝ => taper p.1.1 p.1.2 := by unfold taper; fun_prop
    exact ((continuous_const.sub ht).mul continuous_snd).add (ht.mul h)
  strictMono x := strictMono_blend
    (strictMono_ellipseLevel ⟨clampUnit_nonneg _, clampUnit_le_one _⟩) (taper_mem x.1 x.2)
  exists_bound x := exists_bound_of_eq_self
    ((continuous_const.mul continuous_id).add (continuous_const.mul
      (continuous_ellipseLevel.comp (continuous_const.prodMk continuous_id)))) 3
    fun w hw => by
      rw [ellipseLevel_eq_self ⟨clampUnit_nonneg _, clampUnit_le_one _⟩ hw]; ring

/-- The coordinates with the ellipses upright, as a map of the domain. -/
def ellipseChartFun (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := alongShear ellipseTilt (toHalfFun p)

/-- The inverse of `ellipseChartFun` on the half-space. -/
def ellipseChartInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := fromHalfFun ((alongShear ellipseTilt).symm q)

theorem continuous_ellipseChartFun : Continuous ellipseChartFun :=
  (alongShear ellipseTilt).continuous.comp continuous_toHalfFun

theorem alongShear_symm_mem {F : FibreShear (ℝ × ℝ)} {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    (alongShear F).symm q ∈ halfSpace := hq

theorem continuousOn_ellipseChartInv : ContinuousOn ellipseChartInv halfSpace :=
  continuousOn_fromHalfFun.comp (alongShear ellipseTilt).symm.continuous.continuousOn
    fun _ hq => alongShear_symm_mem hq

theorem ellipseChartFun_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ellipseChartFun p ∈ halfSpace :=
  toHalfFun_mem hp

theorem ellipseChartInv_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) : ellipseChartInv q ∈ box :=
  fromHalfFun_mem (alongShear_symm_mem hq)

theorem ellipseChartInv_ellipseChartFun {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ellipseChartInv (ellipseChartFun p) = p := by
  rw [ellipseChartInv, ellipseChartFun, Homeomorph.symm_apply_apply, fromHalfFun_toHalfFun hp]

theorem ellipseChartFun_ellipseChartInv {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    ellipseChartFun (ellipseChartInv q) = q := by
  rw [ellipseChartInv, ellipseChartFun, toHalfFun_fromHalfFun (alongShear_symm_mem hq),
    Homeomorph.apply_symm_apply]

theorem ellipseChartFun_side {u φ : ℝ} (hu : 0 ≤ u) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    ellipseChartFun (u, 0, φ) = (ellipseLevelHalf φ u, φ, 0) := by
  have e : toHalfFun (u, 0, φ) = (u, φ, 0) := by
    simp [toHalfFun, min_eq_right hu]; ring
  rw [ellipseChartFun, e, alongShear_apply]
  simp [ellipseTilt, taper_of_mem hφ, clampUnit_of_mem hφ, ellipseLevel, hu]

/-- The walls of the quadrant domain in the coordinates with the ellipses upright. -/
def uprightWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.1 ≤ 4 * q.2.1 / 3 - 2 / 3},
    {q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ 4 * q.2.1 / 3 - 2 / 3 ≤ q.1},
    {q | q.2.2 = 0 ∧ (q.2.1 ≤ 0 ∨ 1 ≤ q.2.1)}]

theorem ellipseChartFun_mem_uprightWall_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (i : Fin 3) :
    ellipseChartFun p ∈ uprightWall i ↔ p ∈ boxWall i := by
  rw [← toHalfFun_mem_halfWall_iff hp i, ellipseChartFun, alongShear_apply]
  generalize toHalfFun p = q
  obtain ⟨w, s, τ⟩ := q
  by_cases hτ : τ = 0
  swap
  · fin_cases i <;> exact ⟨fun h => absurd h.1 hτ, fun h => absurd h.1 hτ⟩
  subst hτ
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  swap
  · fin_cases i
    · exact ⟨fun h => absurd h.2.1 hs, fun h => absurd h.2.1 hs⟩
    · exact ⟨fun h => absurd h.2.1 hs, fun h => absurd h.2.1 hs⟩
    · exact Iff.rfl
  have h0 : ellipseLevel s 0 = 4 * s / 3 - 2 / 3 := by
    rw [ellipseLevel, if_pos le_rfl, ellipseLevelHalf_zero hs]
  have hm := strictMono_ellipseLevel hs
  simp only [ellipseTilt, taper_of_mem hs, clampUnit_of_mem hs, sub_self, zero_mul, one_mul,
    zero_add]
  fin_cases i
  · show (0 : ℝ) = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ ellipseLevel s w ≤ 4 * s / 3 - 2 / 3 ↔
      (0 : ℝ) = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ w ≤ 0
    rw [← h0, hm.le_iff_le]
  · show (0 : ℝ) = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ 4 * s / 3 - 2 / 3 ≤ ellipseLevel s w ↔
      (0 : ℝ) = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ w
    rw [← h0, hm.le_iff_le]
  · exact Iff.rfl

/-- The exchange of the two ellipses in the quadrant domain. -/
def boxExchange (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.2.1, p.1, 1 - p.2.2)

/-- The exchange of the two ellipses in the half-space. -/
def halfExchange (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-q.1, 1 - q.2.1, q.2.2)

theorem clampUnit_one_sub (x : ℝ) : clampUnit (1 - x) = 1 - clampUnit x := by
  rcases le_total x 0 with h | h
  · rw [clampUnit_of_nonpos h, clampUnit_of_one_le (by linarith), sub_zero]
  rcases le_total x 1 with h' | h'
  · rw [clampUnit_of_mem ⟨h, h'⟩, clampUnit_of_mem ⟨by linarith, by linarith⟩]
  · rw [clampUnit_of_one_le h', clampUnit_of_nonpos (by linarith), sub_self]

theorem ellipseChartFun_boxExchange (p : ℝ × ℝ × ℝ) :
    ellipseChartFun (boxExchange p) = halfExchange (ellipseChartFun p) := by
  have hj : |2 * (1 - p.2.2) - 1| = |2 * p.2.2 - 1| := by
    rw [show 2 * (1 - p.2.2) - 1 = -(2 * p.2.2 - 1) by ring, abs_neg]
  have e : toHalfFun (boxExchange p) = halfExchange (toHalfFun p) := by
    simp only [toHalfFun, boxExchange, halfExchange, hj, min_comm p.2.1 p.1]
    refine Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [ellipseChartFun, ellipseChartFun, e]
  generalize toHalfFun p = q
  obtain ⟨w, s, τ⟩ := q
  have ht : taper (1 - s) τ = taper s τ := by
    rw [taper, taper, show -(1 - s) = s - 1 by ring, show 1 - s - 1 = -s by ring]
    ring_nf
  have hl : ellipseLevel (clampUnit (1 - s)) (-w) = -ellipseLevel (clampUnit s) w := by
    have h : clampUnit s ∈ Icc (0 : ℝ) 1 := ⟨clampUnit_nonneg _, clampUnit_le_one _⟩
    rw [clampUnit_one_sub]
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · rw [ellipseLevel, ellipseLevel, if_pos (by linarith), if_neg hw.not_ge, neg_neg]
    · rw [neg_zero, ellipseLevel, ellipseLevel, if_pos le_rfl, if_pos le_rfl,
        ellipseLevelHalf_zero h, ellipseLevelHalf_zero (one_sub_mem h)]
      ring
    · rw [ellipseLevel, ellipseLevel, if_neg (by linarith), if_pos hw.le, neg_neg, sub_sub_cancel]
  simp only [alongShear_apply, halfExchange, ellipseTilt, ht, hl]
  refine Prod.ext ?_ rfl
  ring

theorem ellipseChartFun_eq_toHalfFun {p : ℝ × ℝ × ℝ}
    (h : 3 ≤ |(toHalfFun p).1| ∨ 1 ≤ |(toHalfFun p).2.2| ∨ (toHalfFun p).2.1 ≤ -1 ∨
      2 ≤ (toHalfFun p).2.1) : ellipseChartFun p = toHalfFun p := by
  rw [ellipseChartFun, alongShear_apply]
  refine Prod.ext ?_ rfl
  show (1 - taper _ _) * _ + taper _ _ * ellipseLevel _ _ = _
  rcases h with h | h | h | h
  · rw [ellipseLevel_eq_self ⟨clampUnit_nonneg _, clampUnit_le_one _⟩ h]; ring
  all_goals
    rw [taper_of_far (by first | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h) |
      exact Or.inl h)]; ring

theorem ellipseChartFun_pos {u v φ : ℝ} (hp : (u, v, φ) ∈ box) (hv : v ≤ 1 / 10)
    (hN : ellipseSize u φ ∈ Icc (19 / 20 : ℝ) (21 / 20)) :
    0 < (ellipseChartFun (u, v, φ)).1 := by
  obtain ⟨hu, hv0, hφ0, hφ1⟩ := hp
  simp only at hu hv0 hφ0 hφ1
  have hsq : 361 / 400 ≤ u ^ 2 + (4 * φ / 3) ^ 2 := by
    rw [← ellipseSize_sq]; nlinarith [hN.1]
  set m := min u v with hm
  have hm0 : 0 ≤ m := le_min hu hv0
  have hm1 : m ≤ 1 / 10 := (min_le_right u v).trans hv
  have hk : |2 * φ - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  set s := 1 / 2 + (2 * φ - 1) * (1 / 2 + m) with hs
  have hs0 : φ - 1 / 10 ≤ s := by nlinarith
  set τ := (1 - |2 * φ - 1|) * m with hτ
  have hτ1 : |τ| ≤ 1 / 10 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hm0)]
    nlinarith [abs_nonneg (2 * φ - 1)]
  have hχ : 4 / 5 ≤ taper s τ := by
    refine le_max_of_le_right ?_
    have h1 : max (-s) 0 + max (s - 1) 0 ≤ 1 / 10 := by
      rcases max_cases (-s) 0 with ⟨e, c⟩ | ⟨e, c⟩ <;>
        rcases max_cases (s - 1) 0 with ⟨e', c'⟩ | ⟨e', c'⟩ <;> rw [e, e'] <;> nlinarith
    linarith
  obtain ⟨-, hχ1⟩ := taper_mem s τ
  have hw : -(1 / 10) ≤ u - v := by linarith
  show 0 < (1 - taper s τ) * (u - v) + taper s τ * ellipseLevel (clampUnit s) (u - v)
  set σ := clampUnit s
  have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨clampUnit_nonneg _, clampUnit_le_one _⟩
  have hσ0 : φ - 1 / 10 ≤ σ := by
    rcases le_total s 1 with h | h
    · exact hs0.trans (le_max_of_le_right (le_min le_rfl h))
    · rw [show σ = 1 from clampUnit_of_one_le h]; linarith
  rcases le_or_gt 0 (u - v) with hd | hd
  · suffices 0 < ellipseLevel σ (u - v) by
      have := mul_le_mul_of_nonneg_right hχ this.le
      nlinarith
    rw [ellipseLevel, if_pos hd]
    have h65 : u - v ≤ 6 / 5 := by
      have := (abs_le.1 ((le_ellipseSize (u := u) (φ := φ)).1.trans hN.2)).2
      linarith
    rw [ellipseLevelHalf, if_pos h65]
    have : (2 / 3 : ℝ) < ellipseSize (u - v) σ := by
      rw [ellipseSize, Real.lt_sqrt (by norm_num)]
      rcases le_total φ (1 / 10) with hf | hf
      · have hu' : 9 / 10 ≤ u := by nlinarith
        have := pow_le_pow_left₀ (by norm_num) (show 4 / 5 ≤ u - v by linarith) 2
        nlinarith [sq_nonneg σ]
      · have hσ' := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ φ - 1 / 10) hσ0 2
        rcases le_total u (1 / 10) with hu' | hu'
        · have hf' : 7 / 10 ≤ φ := by nlinarith
          have := pow_le_pow_left₀ (by norm_num) (show 3 / 5 ≤ σ by linarith) 2
          nlinarith [sq_nonneg (u - v)]
        · have hw' := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ u - 1 / 10)
            (show u - 1 / 10 ≤ u - v by linarith) 2
          linarith [sq_nonneg (u - 3 / 5), sq_nonneg (4 * φ / 3 - 4 / 5)]
    linarith
  · suffices 1 / 20 < ellipseLevel σ (u - v) by
      have := mul_le_mul_of_nonneg_right hχ (show (0 : ℝ) ≤ ellipseLevel σ (u - v) by linarith)
      nlinarith
    rw [ellipseLevel, if_neg hd.not_ge, ellipseLevelHalf, if_pos (by linarith)]
    have : ellipseSize (-(u - v)) (1 - σ) < 2 / 3 - 1 / 20 := by
      rw [ellipseSize, Real.sqrt_lt' (by norm_num)]
      have hf : 7 / 10 ≤ φ := by nlinarith
      have h₁ := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ -(u - v))
        (show -(u - v) ≤ 1 / 10 by linarith) 2
      have h₂ := pow_le_pow_left₀ (by linarith [hσ.2] : (0 : ℝ) ≤ 1 - σ)
        (show 1 - σ ≤ 2 / 5 by linarith) 2
      linarith
    linarith

end Canon.SeifertHandle

end
