import Canon.Lemmas.Skein.Curl.Chain
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Strips of the standard cube along walks on the grid

The band along a walk on the square grid which comes in along the first axis, wanders through
the nine unit squares about the origin and leaves along the first axis, is turned into a strip of
the standard cube of `ℝ³` in the sense of `Skein.StripSurgery.IsStripOn`: the grid is scaled by
`1 / 2`, the parameter along the walk is a smooth increasing function `Skein.Curl.param m` of the
variable `t` of the strip, affine on `[-9/10, 9/10]`, and outside the squares the narrow band of
half-width `1 / 128` widens to the flat strip `(t, s / 4, 0)` of half-width `1 / 4`, which it is
for `5/4 ≤ |t|`.  A height function of the parameter along the walk lifts the strip off the plane
where the walk crosses itself.

## Main definitions and statements

* `Skein.Curl.param m`: the parameter along the walk; `Skein.Curl.pinch`: the widening.
* `Skein.Curl.IsCurlWalk c m r`: the walks to which the construction applies.
* `Skein.Curl.strip c m H`: the strip.
* `Skein.Curl.IsCurlWalk.isStripOn`: the strip is an embedded band of the standard cube, if its
  height function separates the passages of the walk through a common grid point.
-/

open scoped ContDiff Topology
open Set Filter SmoothReparam

noncomputable section

namespace Skein.Curl

/-! ### The parameter along the walk -/

/-- The parameter along a walk with `2 m + 5` cells between its straight ends, as a function of
the variable `t` of the strip: `2 t + 2` for `t ≤ -1`, `(2 + m) (t + 1)` for `|t| ≤ 9/10`, and
`2 t + 2 + 2 m` for `1 ≤ t`. -/
def param (m : ℤ) (t : ℝ) : ℝ :=
  2 * t + 2 + m * (step (-1) (-(9 / 10)) t * (t + 1) + step (9 / 10) 1 t * (1 - t))

/-- The parameter along the walk is smooth. -/
theorem contDiff_param (m : ℤ) : ContDiff ℝ ∞ (param m) := by
  unfold param
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).add (contDiff_const.mul
    (((contDiff_step _ _).mul (contDiff_id.add contDiff_const)).add
      ((contDiff_step _ _).mul (contDiff_const.sub contDiff_id))))

/-- The parameter along the walk for `t ≤ -1`. -/
theorem param_of_le (m : ℤ) {t : ℝ} (ht : t ≤ -1) : param m t = 2 * t + 2 := by
  unfold param
  rw [step_of_le (by norm_num) ht, step_of_le (by norm_num) (by linarith)]
  ring

/-- The parameter along the walk for `1 ≤ t`. -/
theorem param_of_ge (m : ℤ) {t : ℝ} (ht : 1 ≤ t) : param m t = 2 * t + 2 + 2 * m := by
  unfold param
  rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) ht]
  ring

/-- The parameter along the walk is affine for `|t| ≤ 9/10`. -/
theorem param_mid (m : ℤ) {t : ℝ} (h1 : -(9 / 10) ≤ t) (h2 : t ≤ 9 / 10) :
    param m t = (2 + m) * (t + 1) := by
  unfold param
  rw [step_of_ge (by norm_num) h1, step_of_le (by norm_num) h2]
  ring

/-- The derivative of the parameter along the walk. -/
theorem hasDerivAt_param (m : ℤ) (t : ℝ) : HasDerivAt (param m)
    (2 + m * (deriv (step (-1) (-(9 / 10))) t * (t + 1) + step (-1) (-(9 / 10)) t +
      (deriv (step (9 / 10) 1) t * (1 - t) - step (9 / 10) 1 t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 t := (hasDerivAt_id t).add_const 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
  have h3 : HasDerivAt (fun t : ℝ => step (-1) (-(9 / 10)) t * (t + 1) +
      step (9 / 10) 1 t * (1 - t)) (deriv (step (-1) (-(9 / 10))) t * (t + 1) +
      step (-1) (-(9 / 10)) t * 1 + (deriv (step (9 / 10) 1) t * (1 - t) +
      step (9 / 10) 1 t * -1)) t :=
    ((hasDerivAt_step (-1) (-(9 / 10)) t).mul h1).add ((hasDerivAt_step (9 / 10) 1 t).mul h2)
  have h4 : HasDerivAt (fun t : ℝ => 2 * t + 2 + m * (step (-1) (-(9 / 10)) t * (t + 1) +
      step (9 / 10) 1 t * (1 - t))) (2 * 1 + m * (deriv (step (-1) (-(9 / 10))) t * (t + 1) +
      step (-1) (-(9 / 10)) t * 1 + (deriv (step (9 / 10) 1) t * (1 - t) +
      step (9 / 10) 1 t * -1))) t :=
    (((hasDerivAt_id t).const_mul 2).add_const 2).add (h3.const_mul (m : ℝ))
  exact h4.congr_deriv (by ring)

/-- The derivative of the parameter along the walk is at least `2`. -/
theorem two_le_deriv_param {m : ℤ} (hm : 0 ≤ m) (t : ℝ) : 2 ≤ deriv (param m) t := by
  rw [(hasDerivAt_param m t).deriv]
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have a1 : 0 ≤ deriv (step (-1) (-(9 / 10))) t * (t + 1) := by
    rcases le_total t (-1) with h | h
    · rw [deriv_step_of_le (by norm_num) h, zero_mul]
    · exact mul_nonneg (deriv_step_nonneg (by norm_num) t) (by linarith)
  have a2 : 0 ≤ deriv (step (9 / 10) 1) t * (1 - t) := by
    rcases le_total 1 t with h | h
    · rw [deriv_step_of_ge (by norm_num) h, zero_mul]
    · exact mul_nonneg (deriv_step_nonneg (by norm_num) t) (by linarith)
  have a3 : step (9 / 10) 1 t ≤ step (-1) (-(9 / 10)) t := by
    rcases le_total t (9 / 10) with h | h
    · rw [step_of_le (by norm_num) h]
      exact step_nonneg _ _ _
    · rw [step_of_ge (by norm_num : (-1 : ℝ) < -(9 / 10)) (by linarith)]
      exact step_le_one _ _ _
  nlinarith [mul_nonneg hm' a1, mul_nonneg hm' a2, mul_nonneg hm' (sub_nonneg.2 a3)]

/-- The parameter along the walk is strictly increasing. -/
theorem strictMono_param {m : ℤ} (hm : 0 ≤ m) : StrictMono (param m) :=
  strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (two_le_deriv_param hm t)

/-- Every value in `[-1/2, 2 m + 9/2]` of the parameter along the walk is taken on
`[-5/4, 5/4]`. -/
theorem exists_param_eq {m : ℤ} {Λ : ℝ} (h1 : -(1 / 2) ≤ Λ) (h2 : Λ ≤ 2 * m + 9 / 2) :
    ∃ t ∈ Icc (-(5 / 4) : ℝ) (5 / 4), param m t = Λ := by
  have hcont : ContinuousOn (param m) (Icc (-(5 / 4) : ℝ) (5 / 4)) :=
    (contDiff_param m).continuous.continuousOn
  have h := intermediate_value_Icc (by norm_num : (-(5 / 4) : ℝ) ≤ 5 / 4) hcont
  rw [param_of_le m (by norm_num), param_of_ge m (by norm_num)] at h
  obtain ⟨t, ht, hΛ⟩ := h (show Λ ∈ Icc (2 * -(5 / 4) + 2 : ℝ) (2 * (5 / 4) + 2 + 2 * m) from
    ⟨by linarith, by linarith⟩)
  exact ⟨t, ht, hΛ⟩

/-! ### The widening of the band -/

/-- The widening function: `0` for `|t| ≤ 5/4` and `1` for `2 ≤ |t|`. -/
def pinch (t : ℝ) : ℝ :=
  step (5 / 4) 2 t + step (5 / 4) 2 (-t)

/-- The widening function is smooth. -/
theorem contDiff_pinch : ContDiff ℝ ∞ pinch :=
  (contDiff_step _ _).add ((contDiff_step _ _).comp contDiff_neg)

/-- The widening function vanishes for `|t| ≤ 5/4`. -/
theorem pinch_of_abs_le {t : ℝ} (h : |t| ≤ 5 / 4) : pinch t = 0 := by
  rw [abs_le] at h
  unfold pinch
  rw [step_of_le (by norm_num) h.2, step_of_le (by norm_num) (by linarith [h.1])]
  ring

/-- The widening function is `1` for `2 ≤ |t|`. -/
theorem pinch_of_le_abs {t : ℝ} (h : 2 ≤ |t|) : pinch t = 1 := by
  unfold pinch
  rcases le_abs.1 h with h | h
  · rw [step_of_ge (by norm_num) h, step_of_le (by norm_num) (by linarith)]
    ring
  · rw [step_of_le (by norm_num) (by linarith), step_of_ge (by norm_num) h]
    ring

/-- The widening function is nonnegative. -/
theorem pinch_nonneg (t : ℝ) : 0 ≤ pinch t :=
  add_nonneg (step_nonneg _ _ _) (step_nonneg _ _ _)

/-- The widening function is at most `1`. -/
theorem pinch_le_one (t : ℝ) : pinch t ≤ 1 := by
  unfold pinch
  rcases le_total t 0 with h | h
  · rw [step_of_le (by norm_num) (by linarith), zero_add]
    exact step_le_one _ _ _
  · rw [step_of_le (by norm_num : (5 / 4 : ℝ) < 2) (by linarith : -t ≤ 5 / 4), add_zero]
    exact step_le_one _ _ _

/-! ### Walks through the nine squares about the origin -/

/-- The unit vector of a whole number of turns. -/
theorem dirX_four_mul (r : ℤ) : dirX (4 * r) = 1 := by
  simp [dirX]

/-- The unit vector of a whole number of turns. -/
theorem dirY_four_mul (r : ℤ) : dirY (4 * r) = 0 := by
  simp [dirY]

/-- Rotating by a whole number of turns is the identity. -/
theorem quarter_four_mul (r : ℤ) (p : ℝ × ℝ) : quarter (4 * r) p = p := by
  simp [quarter, dirX_four_mul, dirY_four_mul]

/-- The walks to which the construction of strips applies.  The walk comes in along the first
axis, with the straight cells at the grid points `(j - 2, 0)` for `j ≤ 0`; its next `2 m + 3`
cells lie in the nine unit squares about the origin; and it leaves along the first axis, with the
straight cells at the grid points `(j - 2 m - 2, 0)` for `2 m + 4 ≤ j`, after `r` full turns to
the left.  Moreover it does not run through an edge of the grid in both directions. -/
structure IsCurlWalk (c : ℤ → Cell) (m r : ℤ) : Prop where
  /-- The cells form a walk. -/
  walk : IsWalk c
  /-- The number `m` is not negative. -/
  nonneg : 0 ≤ m
  /-- The number `m` is at most `3`. -/
  le : m ≤ 3
  /-- The straight cells on the way in. -/
  left : ∀ j ≤ 0, c j = ⟨j - 2, 0, 0, Turn.straight⟩
  /-- The straight cells on the way out. -/
  right : ∀ j, 2 * m + 4 ≤ j → c j = ⟨j - 2 * m - 2, 0, 4 * r, Turn.straight⟩
  /-- The cells in between lie in the nine unit squares about the origin. -/
  mid : ∀ j, 0 < j → j < 2 * m + 4 → |(c j).gx| ≤ 1 ∧ |(c j).gy| ≤ 1
  /-- No edge of the grid is run through in both directions. -/
  edge : ∀ j j', (c (j - 1)).gx = (c j').gx → (c (j - 1)).gy = (c j').gy →
    (c j).gx = (c (j' - 1)).gx → (c j).gy = (c (j' - 1)).gy → False

/-- The band along the walk on the way in is the straight band along the first axis. -/
theorem IsCurlWalk.chain_left {c : ℤ → Cell} {m r : ℤ} (hc : IsCurlWalk c m r) {Λ : ℝ}
    (hΛ : Λ ≤ 1 / 2) (s : ℝ) :
    chain c (Λ, s) = (Λ - 2, 1 / 16 * StripSurgery.clamp s / 4) := by
  have hr := sub_round_mem Λ
  have key : ∀ j : ℤ, j ≤ 0 → |Λ - j| < 3 / 4 →
      chain c (Λ, s) = (Λ - 2, 1 / 16 * StripSurgery.clamp s / 4) := by
    intro j hj hlt
    rw [chain_eq_cellBand hc.walk j hlt]
    unfold cellBand
    rw [hc.left j hj]
    simp only [cellMap, Cell.place, quarter_zero]
    ext
    · simp only
      push_cast
      ring
    · simp
  by_cases h0 : round Λ ≤ 0
  · exact key _ h0 ((abs_sub_round Λ).trans_lt (by norm_num))
  · have h1 : (1 : ℝ) ≤ round Λ := by exact_mod_cast (by omega : (1 : ℤ) ≤ round Λ)
    refine key 0 le_rfl ?_
    rw [abs_lt]
    push_cast
    constructor <;> linarith [hr.1]

/-- The band along the walk on the way out is the straight band along the first axis. -/
theorem IsCurlWalk.chain_right {c : ℤ → Cell} {m r : ℤ} (hc : IsCurlWalk c m r) {Λ : ℝ}
    (hΛ : 2 * (m : ℝ) + 7 / 2 ≤ Λ) (s : ℝ) :
    chain c (Λ, s) = (Λ - 2 * m - 2, 1 / 16 * StripSurgery.clamp s / 4) := by
  have hr := sub_round_mem Λ
  have h0 : 2 * m + 4 ≤ round Λ := by
    by_contra hcon
    have h1 : round Λ ≤ 2 * m + 3 := by omega
    have h2 : (round Λ : ℝ) ≤ 2 * m + 3 := by exact_mod_cast h1
    linarith [hr.2]
  rw [chain_eq_cellBand hc.walk (round Λ) ((abs_sub_round Λ).trans_lt (by norm_num))]
  unfold cellBand
  rw [hc.right _ h0]
  simp only [cellMap, Cell.place, quarter_four_mul]
  ext
  · simp only
    push_cast
    ring
  · simp

/-- The part of the band along the walk between the parameters `-1/2` and `2 m + 9/2` lies in a
rectangle. -/
theorem IsCurlWalk.chain_bound {c : ℤ → Cell} {m r : ℤ} (hc : IsCurlWalk c m r) {Λ s : ℝ}
    (h1 : -(1 / 2) ≤ Λ) (h2 : Λ ≤ 2 * m + 9 / 2) (hs : |s| ≤ 1) :
    |(chain c (Λ, s)).1| ≤ 5 / 2 ∧ |(chain c (Λ, s)).2| ≤ 3 / 2 := by
  have hcl : StripSurgery.clamp s = s := StripSurgery.clamp_of_abs_le (by linarith)
  have hs' := abs_le.1 hs
  rcases le_or_gt Λ (1 / 2) with h | h
  · rw [hc.chain_left h, hcl]
    constructor <;> rw [abs_le] <;> constructor <;> simp only <;> linarith [hs'.1, hs'.2]
  · rcases le_or_gt (2 * (m : ℝ) + 7 / 2) Λ with h' | h'
    · rw [hc.chain_right h', hcl]
      constructor <;> rw [abs_le] <;> constructor <;> simp only <;> linarith [hs'.1, hs'.2]
    · have hr := sub_round_mem Λ
      have j0 : 0 < round Λ := by
        by_contra hcon
        have : (round Λ : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 hcon)
        linarith [hr.2]
      have j1 : round Λ < 2 * m + 4 := by
        by_contra hcon
        have : ((2 * m + 4 : ℤ) : ℝ) ≤ round Λ := by exact_mod_cast (not_lt.1 hcon)
        push_cast at this
        linarith [hr.1]
      obtain ⟨g1, g2⟩ := hc.mid _ j0 j1
      have g1' : |((c (round Λ)).gx : ℝ)| ≤ 1 := by exact_mod_cast g1
      have g2' : |((c (round Λ)).gy : ℝ)| ≤ 1 := by exact_mod_cast g2
      have hsq := chain_mem_closedSquare hc.walk (round Λ) (Λ := Λ) (s := s)
        (abs_sub_round Λ) hs
      have a1 := abs_le.1 hsq.1
      have a2 := abs_le.1 hsq.2
      have b1 := abs_le.1 g1'
      have b2 := abs_le.1 g2'
      constructor <;> rw [abs_le] <;> constructor <;>
        linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

/-! ### The strip -/

/-- The strip of the standard cube along a walk `c` through the nine squares about the origin,
with the height function `H` of the parameter along the walk: the band along the walk, scaled
by `1 / 2`, at the parameter `param m t`, lifted to the height `H / 32`, and widened on the way
in and on the way out to the flat strip of half-width `1 / 4`. -/
def strip (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(chain c (param m q.1, q.2)).1 / 2,
    (chain c (param m q.1, q.2)).2 / 2 + (q.2 - StripSurgery.clamp q.2) / 4 +
      pinch q.1 * (31 / 128) * StripSurgery.clamp q.2,
    H (param m q.1) / 32]

variable {c : ℤ → Cell} {m r : ℤ} {H : ℝ → ℝ}

/-- The first coordinate of the strip. -/
theorem strip_apply_zero (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) (q : ℝ × ℝ) :
    strip c m H q 0 = (chain c (param m q.1, q.2)).1 / 2 := by
  simp [strip]

/-- The second coordinate of the strip. -/
theorem strip_apply_one (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) (q : ℝ × ℝ) :
    strip c m H q 1 = (chain c (param m q.1, q.2)).2 / 2 + (q.2 - StripSurgery.clamp q.2) / 4 +
      pinch q.1 * (31 / 128) * StripSurgery.clamp q.2 := by
  simp [strip]

/-- The third coordinate of the strip. -/
theorem strip_apply_two (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) (q : ℝ × ℝ) :
    strip c m H q 2 = H (param m q.1) / 32 := by
  simp [strip]

/-- The strip is smooth. -/
theorem IsCurlWalk.contDiff_strip (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (strip c m H) := by
  have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => param m q.1 := (contDiff_param m).comp contDiff_fst
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => chain c (param m q.1, q.2) :=
    (contDiff_chain hc.walk).comp (hp.prodMk contDiff_snd)
  have hcl : ContDiff ℝ ∞ fun q : ℝ × ℝ => StripSurgery.clamp q.2 :=
    StripSurgery.contDiff_clamp.comp contDiff_snd
  have hpi : ContDiff ℝ ∞ fun q : ℝ × ℝ => pinch q.1 := contDiff_pinch.comp contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [strip] using hG.fst.div_const 2
  · simpa [strip] using ((hG.snd.div_const 2).add ((contDiff_snd.sub hcl).div_const 4)).add
      ((hpi.mul contDiff_const).mul hcl)
  · simpa [strip] using (hH.comp hp).div_const 32

/-- The parameter along the walk stays on the way in for `t ≤ -9/10`. -/
theorem IsCurlWalk.param_le (hc : IsCurlWalk c m r) {t : ℝ} (ht : t ≤ -(9 / 10)) :
    param m t ≤ 1 / 2 := by
  have h1 := (strictMono_param hc.nonneg).monotone ht
  rw [param_mid m le_rfl (by norm_num)] at h1
  have h2 : (m : ℝ) ≤ 3 := by exact_mod_cast hc.le
  linarith

/-- The parameter along the walk is on the way out for `9/10 ≤ t`. -/
theorem IsCurlWalk.le_param (hc : IsCurlWalk c m r) {t : ℝ} (ht : 9 / 10 ≤ t) :
    2 * (m : ℝ) + 7 / 2 ≤ param m t := by
  have h1 := (strictMono_param hc.nonneg).monotone ht
  rw [param_mid m (by norm_num) le_rfl] at h1
  have h2 : (m : ℝ) ≤ 3 := by exact_mod_cast hc.le
  linarith

/-- The strip on the way in. -/
theorem IsCurlWalk.strip_left (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t : ℝ} (ht : t ≤ -(9 / 10))
    (s : ℝ) : strip c m H (t, s) = !₂[param m t / 2 - 1,
      StripSurgery.clamp s / 128 + (s - StripSurgery.clamp s) / 4 +
        pinch t * (31 / 128) * StripSurgery.clamp s, H (param m t) / 32] := by
  unfold strip
  rw [hc.chain_left (hc.param_le ht)]
  congr 1
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp

/-- The strip on the way out. -/
theorem IsCurlWalk.strip_right (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t : ℝ} (ht : 9 / 10 ≤ t)
    (s : ℝ) : strip c m H (t, s) = !₂[param m t / 2 - m - 1,
      StripSurgery.clamp s / 128 + (s - StripSurgery.clamp s) / 4 +
        pinch t * (31 / 128) * StripSurgery.clamp s, H (param m t) / 32] := by
  unfold strip
  rw [hc.chain_right (hc.le_param ht)]
  congr 1
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp

/-- The strip is the flat strip for `2 ≤ |t|`, provided that the height function vanishes on the
way in and on the way out. -/
theorem IsCurlWalk.strip_flat (hc : IsCurlWalk c m r) (hH0 : ∀ Λ, Λ ≤ 1 / 2 → H Λ = 0)
    (hH1 : ∀ Λ, 2 * (m : ℝ) + 7 / 2 ≤ Λ → H Λ = 0) (t s : ℝ) (ht : 2 ≤ |t|) :
    strip c m H (t, s) = !₂[t, s / 4, 0] := by
  rcases le_abs.1 ht with h | h
  · rw [hc.strip_right H (by linarith), pinch_of_le_abs ht, hH1 _ (hc.le_param (by linarith)),
      param_of_ge m (by linarith)]
    congr 1
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp
  · rw [hc.strip_left H (by linarith), pinch_of_le_abs ht, hH0 _ (hc.param_le (by linarith)),
      param_of_le m (by linarith)]
    congr 1
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp

/-- The first coordinate of the strip on the way in is `t`. -/
theorem IsCurlWalk.strip_zero_of_le (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t : ℝ} (ht : t ≤ -1)
    (s : ℝ) : strip c m H (t, s) 0 = t := by
  rw [hc.strip_left H (by linarith), param_of_le m ht]
  simp
  ring

/-- The first coordinate of the strip on the way out is `t`. -/
theorem IsCurlWalk.strip_zero_of_ge (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t)
    (s : ℝ) : strip c m H (t, s) 0 = t := by
  rw [hc.strip_right H (by linarith), param_of_ge m ht]
  simp
  ring

/-- The second coordinate of the strip on the way in and on the way out. -/
theorem IsCurlWalk.strip_one_of_one_le (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t : ℝ}
    (ht : 1 ≤ |t|) {s : ℝ} (hs : |s| ≤ 1) :
    strip c m H (t, s) 1 = (1 / 128 + pinch t * (31 / 128)) * s := by
  have hcl : StripSurgery.clamp s = s := StripSurgery.clamp_of_abs_le (by linarith)
  rcases le_abs.1 ht with h | h
  · rw [hc.strip_right H (by linarith), hcl]
    simp
    ring
  · rw [hc.strip_left H (by linarith), hcl]
    simp
    ring

/-- The values of the parameter along the walk for `|t| ≤ 5/4`. -/
theorem IsCurlWalk.param_mem (hc : IsCurlWalk c m r) {t : ℝ} (ht : |t| ≤ 5 / 4) :
    -(1 / 2) ≤ param m t ∧ param m t ≤ 2 * m + 9 / 2 := by
  rw [abs_le] at ht
  have h1 := (strictMono_param hc.nonneg).monotone ht.1
  have h2 := (strictMono_param hc.nonneg).monotone ht.2
  rw [param_of_le m (by norm_num : (-(5 / 4) : ℝ) ≤ -1)] at h1
  rw [param_of_ge m (by norm_num : (1 : ℝ) ≤ 5 / 4)] at h2
  constructor <;> linarith

/-- The strip for `|t| ≤ 5/4` is the band along the walk, scaled and lifted. -/
theorem strip_mid (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) {t s : ℝ} (ht : |t| ≤ 5 / 4)
    (hs : |s| ≤ 3 / 2) : strip c m H (t, s) = !₂[(chain c (param m t, s)).1 / 2,
      (chain c (param m t, s)).2 / 2, H (param m t) / 32] := by
  unfold strip
  rw [pinch_of_abs_le ht, StripSurgery.clamp_of_abs_le hs]
  congr 1
  ext i
  fin_cases i
  · simp
  · simp
  · simp

/-- The first coordinate of the strip for `|t| ≤ 5/4` is at most `5/4` in absolute value. -/
theorem IsCurlWalk.abs_strip_zero_le (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t s : ℝ}
    (ht : |t| ≤ 5 / 4) (hs : |s| ≤ 1) : |strip c m H (t, s) 0| ≤ 5 / 4 := by
  obtain ⟨h1, h2⟩ := hc.param_mem ht
  have hb := (hc.chain_bound h1 h2 hs).1
  rw [strip_apply_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The strip stays in the standard cube. -/
theorem IsCurlWalk.strip_mem (hc : IsCurlWalk c m r) (hHb : ∀ Λ, |H Λ| ≤ 1) {t s : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (hs : |s| ≤ 1) : strip c m H (t, s) ∈ standardBall := by
  have hz : |strip c m H (t, s) 2| ≤ 3 := by
    rw [strip_apply_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith [hHb (param m t)]
  have hs' := abs_le.1 hs
  have hx : |strip c m H (t, s) 0| ≤ 3 := by
    rcases le_or_gt t (-1) with h | h
    · rw [hc.strip_zero_of_le H h, abs_le]
      constructor <;> linarith [ht.1]
    · rcases le_or_gt 1 t with h' | h'
      · rw [hc.strip_zero_of_ge H h', abs_le]
        constructor <;> linarith [ht.2]
      · have : |t| ≤ 5 / 4 := by
          rw [abs_le]
          constructor <;> linarith
        linarith [hc.abs_strip_zero_le H this hs]
  have hy : |strip c m H (t, s) 1| ≤ 3 := by
    by_cases h : 1 ≤ |t|
    · rw [hc.strip_one_of_one_le H h hs, abs_le]
      have p0 := pinch_nonneg t
      have p1 := pinch_le_one t
      constructor <;> nlinarith
    · have h' : |t| ≤ 5 / 4 := by linarith
      obtain ⟨h1, h2⟩ := hc.param_mem h'
      have hb := (hc.chain_bound h1 h2 hs).2
      rw [strip_mid c m H h' (by linarith)]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  intro k
  fin_cases k
  · exact hx
  · exact hy
  · exact hz

/-! ### Injectivity of the strip -/

/-- Outside the nine squares the strip meets the vertical planes `x = t` in its
cross-sections. -/
theorem IsCurlWalk.strip_inj_of_lt (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t s t' s' : ℝ}
    (ht : 5 / 4 < |t|) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h0 : strip c m H (t, s) 0 = strip c m H (t', s') 0)
    (h1 : strip c m H (t, s) 1 = strip c m H (t', s') 1) : t = t' ∧ s = s' := by
  have ht1 : 1 ≤ |t| := by linarith
  have hx : strip c m H (t, s) 0 = t := by
    rcases le_abs.1 ht1 with h | h
    · exact hc.strip_zero_of_ge H h s
    · exact hc.strip_zero_of_le H (by linarith) s
  have htt : t = t' := by
    rcases le_or_gt t' (-1) with h | h
    · rw [hx, hc.strip_zero_of_le H h] at h0
      exact h0
    · rcases le_or_gt 1 t' with h' | h'
      · rw [hx, hc.strip_zero_of_ge H h'] at h0
        exact h0
      · exfalso
        have h5 : |t'| ≤ 5 / 4 := by
          rw [abs_le]
          constructor <;> linarith
        have := hc.abs_strip_zero_le H h5 hs'
        rw [← h0, hx] at this
        linarith
  refine ⟨htt, ?_⟩
  rw [← htt, hc.strip_one_of_one_le H ht1 hs, hc.strip_one_of_one_le H ht1 hs'] at h1
  have hp : (0 : ℝ) < 1 / 128 + pinch t * (31 / 128) := by
    have := pinch_nonneg t
    positivity
  exact mul_left_cancel₀ hp.ne' h1

/-- **Injectivity of the strip.**  Two parameters of the band `|s| ≤ 1` whose images have the
same first two coordinates are equal, or they belong to two different cells of the walk with
the same grid point. -/
theorem IsCurlWalk.strip_inj (hc : IsCurlWalk c m r) (H : ℝ → ℝ) {t s t' s' : ℝ}
    (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) (h0 : strip c m H (t, s) 0 = strip c m H (t', s') 0)
    (h1 : strip c m H (t, s) 1 = strip c m H (t', s') 1) :
    (t = t' ∧ s = s') ∨ (round (param m t) ≠ round (param m t') ∧
      (c (round (param m t))).gx = (c (round (param m t'))).gx ∧
      (c (round (param m t))).gy = (c (round (param m t'))).gy) := by
  by_cases ht : 5 / 4 < |t|
  · exact Or.inl (hc.strip_inj_of_lt H ht hs hs' h0 h1)
  · by_cases ht' : 5 / 4 < |t'|
    · have := hc.strip_inj_of_lt H ht' hs' hs h0.symm h1.symm
      exact Or.inl ⟨this.1.symm, this.2.symm⟩
    · rw [not_lt] at ht ht'
      rw [strip_mid c m H ht (by linarith), strip_mid c m H ht' (by linarith)] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hch : chain c (param m t, s) = chain c (param m t', s') :=
        Prod.ext (by linarith) (by linarith)
      rcases chain_inj hc.walk hc.edge hs hs' hch with h | h
      · exact Or.inl ⟨(strictMono_param hc.nonneg).injective h.1, h.2⟩
      · exact Or.inr h

/-! ### The differential of the strip -/

/-- A coordinate of the differential of a map into `ℝ³` is the differential of the coordinate
of the map. -/
theorem fderiv_apply_coord {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (v : ℝ × ℝ) (k : Fin 3) :
    fderiv ℝ f x v k = fderiv ℝ (fun q => f q k) x v := by
  have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
    hf.hasFDerivAt).fderiv
  have e : (fun q => f q k) = (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ f :=
    rfl
  rw [e, h]
  rfl

/-- The derivative along the walk of the band, in the variable `t` of the strip. -/
theorem IsCurlWalk.hasDerivAt_chain_param (hc : IsCurlWalk c m r) (t s : ℝ) :
    HasDerivAt (fun τ => chain c (param m τ, s))
      (deriv (param m) t • fderiv ℝ (chain c) (param m t, s) (1, 0)) t := by
  have h1 : HasDerivAt (fun τ => (param m τ, s)) (deriv (param m) t, (0 : ℝ)) t :=
    (((contDiff_param m).differentiable (by simp)).differentiableAt.hasDerivAt).prodMk
      (hasDerivAt_const t s)
  have h2 := (((contDiff_chain hc.walk).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := (param m t, s))).comp_hasDerivAt t h1
  have e : ((deriv (param m) t, (0 : ℝ)) : ℝ × ℝ) = deriv (param m) t • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [e, map_smul] at h2
  exact h2

/-- The derivative across the band, in the variable `s` of the strip. -/
theorem IsCurlWalk.hasDerivAt_chain_snd (hc : IsCurlWalk c m r) (Λ s : ℝ) :
    HasDerivAt (fun σ => chain c (Λ, σ)) (fderiv ℝ (chain c) (Λ, s) (0, 1)) s := by
  have h1 : HasDerivAt (fun σ : ℝ => (Λ, σ)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s Λ).prodMk (hasDerivAt_id s)
  exact (((contDiff_chain hc.walk).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := (Λ, s))).comp_hasDerivAt s h1

/-- The heading angle of the walk on the way in is `0`. -/
theorem IsCurlWalk.heading_left (hc : IsCurlWalk c m r) {Λ : ℝ} (hΛ : Λ ≤ 1 / 2) :
    heading c Λ = 0 := by
  have hr := sub_round_mem Λ
  have key : ∀ j : ℤ, j ≤ 0 → |Λ - j| < 3 / 4 → heading c Λ = 0 := by
    intro j hj hlt
    rw [heading_eq_cellAngle hc.walk j hlt]
    unfold cellAngle
    rw [hc.left j hj]
    simp [cellHeading]
  by_cases h0 : round Λ ≤ 0
  · exact key _ h0 ((abs_sub_round Λ).trans_lt (by norm_num))
  · have h1 : (1 : ℝ) ≤ round Λ := by exact_mod_cast (by omega : (1 : ℤ) ≤ round Λ)
    refine key 0 le_rfl ?_
    rw [abs_lt]
    push_cast
    constructor <;> linarith [hr.1]

/-- The heading angle of the walk on the way out is `r` full turns. -/
theorem IsCurlWalk.heading_right (hc : IsCurlWalk c m r) {Λ : ℝ}
    (hΛ : 2 * (m : ℝ) + 7 / 2 ≤ Λ) : heading c Λ = 2 * Real.pi * r := by
  have hr := sub_round_mem Λ
  have h0 : 2 * m + 4 ≤ round Λ := by
    by_contra hcon
    have h1 : round Λ ≤ 2 * m + 3 := by omega
    have h2 : (round Λ : ℝ) ≤ 2 * m + 3 := by exact_mod_cast h1
    linarith [hr.2]
  rw [heading_eq_cellAngle hc.walk (round Λ) ((abs_sub_round Λ).trans_lt (by norm_num))]
  unfold cellAngle
  rw [hc.right _ h0]
  simp only [cellHeading]
  push_cast
  ring

/-- The differential of the strip is injective on the band `|s| ≤ 1`. -/
theorem IsCurlWalk.injective_fderiv_strip (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H)
    {t s : ℝ} (hs : |s| ≤ 1) : Function.Injective (fderiv ℝ (strip c m H) (t, s)) := by
  set P : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v => (v 0, v 1) with hP
  have hPd : Differentiable ℝ P :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable).prodMk
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable)
  have hSd : DifferentiableAt ℝ (strip c m H) (t, s) :=
    ((hc.contDiff_strip hH).differentiable (by simp)).differentiableAt
  apply injective_fderiv_of_comp hPd.differentiableAt hSd
  have hs32 : |s| < 3 / 2 := by linarith
  have ho : IsOpen {q : ℝ × ℝ | |q.2| < 3 / 2} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hd1 : Differentiable ℝ (param m) := (contDiff_param m).differentiable (by simp)
  have hd2 : Differentiable ℝ pinch := contDiff_pinch.differentiable (by simp)
  have hΛ : 0 < deriv (param m) t := lt_of_lt_of_le (by norm_num) (two_le_deriv_param hc.nonneg t)
  have hw : (0 : ℝ) < 1 / 128 + pinch t * (31 / 128) := by
    have := pinch_nonneg t
    positivity
  -- the two straight parts
  have tail : ∀ a : ℝ, P ∘ strip c m H =ᶠ[𝓝 (t, s)]
      (fun q : ℝ × ℝ => (param m q.1 / 2 - a, (1 / 128 + pinch q.1 * (31 / 128)) * q.2)) →
      Function.Injective (fderiv ℝ (P ∘ strip c m H) (t, s)) := by
    intro a hev
    rw [hev.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
        (param m q.1 / 2 - a, (1 / 128 + pinch q.1 * (31 / 128)) * q.2)) (t, s) := by
      have e1 : Differentiable ℝ fun q : ℝ × ℝ => param m q.1 := hd1.comp differentiable_fst
      have e2 : Differentiable ℝ fun q : ℝ × ℝ => pinch q.1 := hd2.comp differentiable_fst
      have e3' : Differentiable ℝ fun q : ℝ × ℝ => param m q.1 / 2 := by
        simpa [div_eq_mul_inv] using e1.mul_const (2⁻¹ : ℝ)
      have e3 : Differentiable ℝ fun q : ℝ × ℝ => param m q.1 / 2 - a := e3'.sub_const a
      have e4 : Differentiable ℝ fun q : ℝ × ℝ => (1 / 128 + pinch q.1 * (31 / 128)) * q.2 :=
        ((e2.mul_const (31 / 128)).const_add (1 / 128)).mul differentiable_snd
      exact (e3.prodMk e4).differentiableAt
    have hA1 : HasDerivAt (fun τ : ℝ => param m τ / 2) (deriv (param m) t / 2) t :=
      (hd1 t).hasDerivAt.div_const 2
    have hA2 : HasDerivAt (fun τ : ℝ => param m τ / 2 - a) (deriv (param m) t / 2) t :=
      hA1.sub_const a
    have hA3 : HasDerivAt (fun τ : ℝ => (1 / 128 + pinch τ * (31 / 128)) * s)
        (deriv pinch t * (31 / 128) * s) t :=
      (((hd2 t).hasDerivAt.mul_const (31 / 128)).const_add (1 / 128)).mul_const s
    have hA : HasDerivAt (fun τ : ℝ => (param m τ / 2 - a,
        (1 / 128 + pinch τ * (31 / 128)) * s))
        (deriv (param m) t / 2, deriv pinch t * (31 / 128) * s) t := hA2.prodMk hA3
    have hB : HasDerivAt (fun σ : ℝ => (param m t / 2 - a,
        (1 / 128 + pinch t * (31 / 128)) * σ)) (0, 1 / 128 + pinch t * (31 / 128)) s := by
      have := (hasDerivAt_const s (param m t / 2 - a)).prodMk
        ((hasDerivAt_id s).const_mul (1 / 128 + pinch t * (31 / 128)))
      simpa using this
    refine injective_fderiv_of_partials hdiff hA hB ?_
    simp only [mul_zero, sub_zero]
    positivity
  rcases lt_or_ge t (-(9 / 10)) with h | h
  · apply tail 1
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h, ho.mem_nhds hs32]
      with q h1 h2
    have e : strip c m H q = _ := hc.strip_left H (le_of_lt h1) q.2
    simp only [Function.comp, hP, e, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [StripSurgery.clamp_of_abs_le (le_of_lt h2)]
    ext
    · rfl
    · simp only
      ring
  · rcases lt_or_ge (9 / 10) t with h' | h'
    · apply tail ((m : ℝ) + 1)
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h', ho.mem_nhds hs32]
        with q h1 h2
      have e : strip c m H q = _ := hc.strip_right H (le_of_lt h1) q.2
      simp only [Function.comp, hP, e, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [StripSurgery.clamp_of_abs_le (le_of_lt h2)]
      ext
      · simp only
        ring
      · simp only
        ring
    · have ht : |t| < 5 / 4 := by
        rw [abs_lt]
        constructor <;> linarith
      have ho' : IsOpen {q : ℝ × ℝ | |q.1| < 5 / 4} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hev : P ∘ strip c m H =ᶠ[𝓝 (t, s)]
          fun q : ℝ × ℝ => (1 / 2 : ℝ) • chain c (param m q.1, q.2) := by
        filter_upwards [ho'.mem_nhds ht, ho.mem_nhds hs32] with q h1 h2
        have e : strip c m H q = _ := strip_mid c m H (le_of_lt h1) (le_of_lt h2)
        simp only [Function.comp, hP, e, Matrix.cons_val_zero, Matrix.cons_val_one]
        ext
        · simp
          ring
        · simp
          ring
      rw [hev.fderiv_eq]
      have hdiff : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => (1 / 2 : ℝ) • chain c (param m q.1, q.2)) (t, s) :=
        ((((contDiff_chain hc.walk).differentiable (by simp)).comp
          ((hd1.comp differentiable_fst).prodMk differentiable_snd)).const_smul
            (1 / 2 : ℝ)).differentiableAt
      have hA := (hc.hasDerivAt_chain_param t s).const_smul (1 / 2 : ℝ)
      have hB := (hc.hasDerivAt_chain_snd (param m t) s).const_smul (1 / 2 : ℝ)
      refine injective_fderiv_of_partials hdiff hA hB ?_
      have hd := det_fderiv_chain_pos hc.walk (Λ := param m t) hs
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : 1 / 2 * (deriv (param m) t * (fderiv ℝ (chain c) (param m t, s) (1, 0)).1) *
          (1 / 2 * (fderiv ℝ (chain c) (param m t, s) (0, 1)).2) -
          1 / 2 * (deriv (param m) t * (fderiv ℝ (chain c) (param m t, s) (1, 0)).2) *
          (1 / 2 * (fderiv ℝ (chain c) (param m t, s) (0, 1)).1) =
          deriv (param m) t / 4 * ((fderiv ℝ (chain c) (param m t, s) (1, 0)).1 *
            (fderiv ℝ (chain c) (param m t, s) (0, 1)).2 -
            (fderiv ℝ (chain c) (param m t, s) (1, 0)).2 *
            (fderiv ℝ (chain c) (param m t, s) (0, 1)).1) := by ring
      rw [this]
      positivity

/-! ### The core of the strip and its transverse direction -/

/-- The first two coordinates of the velocity of the core of the strip. -/
theorem IsCurlWalk.deriv_strip_core (hc : IsCurlWalk c m r) (H : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ => strip c m H (τ, 0) 0) t =
        deriv (param m) t * (fderiv ℝ (chain c) (param m t, 0) (1, 0)).1 / 2 ∧
      deriv (fun τ => strip c m H (τ, 0) 1) t =
        deriv (param m) t * (fderiv ℝ (chain c) (param m t, 0) (1, 0)).2 / 2 := by
  have hG := hc.hasDerivAt_chain_param t 0
  have e0 : (fun τ => strip c m H (τ, 0) 0) = fun τ => (chain c (param m τ, 0)).1 / 2 :=
    funext fun τ => strip_apply_zero c m H (τ, 0)
  have e1 : (fun τ => strip c m H (τ, 0) 1) = fun τ => (chain c (param m τ, 0)).2 / 2 := by
    funext τ
    rw [strip_apply_one, StripSurgery.clamp_of_abs_le (by norm_num)]
    ring
  have h0 : HasDerivAt (fun τ => (chain c (param m τ, 0)).1) _ t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hG
  have h1 : HasDerivAt (fun τ => (chain c (param m τ, 0)).2) _ t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hG
  rw [e0, e1]
  constructor
  · rw [(h0.div_const 2).deriv]
    simp
  · rw [(h1.div_const 2).deriv]
    simp

/-- The planar velocity of the core of the strip is a positive multiple of the unit vector of
the heading angle of the walk. -/
theorem IsCurlWalk.strip_vel (hc : IsCurlWalk c m r) (H : ℝ → ℝ) (t : ℝ) :
    ∃ v : ℝ, 0 < v ∧
      deriv (fun τ => strip c m H (τ, 0) 0) t = v * Real.cos (heading c (param m t)) ∧
      deriv (fun τ => strip c m H (τ, 0) 1) t = v * Real.sin (heading c (param m t)) := by
  obtain ⟨v, hv, hcore⟩ := fderiv_chain_core hc.walk (param m t)
  have hΛ : 0 < deriv (param m) t := lt_of_lt_of_le (by norm_num) (two_le_deriv_param hc.nonneg t)
  obtain ⟨d0, d1⟩ := hc.deriv_strip_core H t
  refine ⟨deriv (param m) t * v / 2, by positivity, ?_, ?_⟩
  · rw [d0, hcore]
    ring
  · rw [d1, hcore]
    ring

/-- The clamp has derivative `1` at the origin. -/
theorem hasDerivAt_clamp_zero : HasDerivAt StripSurgery.clamp 1 0 := by
  have ho : IsOpen {x : ℝ | |x| < 3 / 2} := isOpen_lt continuous_abs continuous_const
  have hev : StripSurgery.clamp =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [ho.mem_nhds (show |(0 : ℝ)| < 3 / 2 by norm_num)] with x hx
    exact StripSurgery.clamp_of_abs_le (le_of_lt hx)
  exact (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev

/-- The transverse derivative of the strip along its core is horizontal and on the left of the
core. -/
theorem IsCurlWalk.strip_field (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    fderiv ℝ (strip c m H) (t, 0) (0, 1) 2 = 0 ∧
      0 < deriv (fun τ => strip c m H (τ, 0) 0) t * fderiv ℝ (strip c m H) (t, 0) (0, 1) 1 -
        deriv (fun τ => strip c m H (τ, 0) 1) t * fderiv ℝ (strip c m H) (t, 0) (0, 1) 0 := by
  have hS : ContDiff ℝ ∞ (strip c m H) := hc.contDiff_strip hH
  have hSd : DifferentiableAt ℝ (strip c m H) (t, 0) :=
    (hS.differentiable (by simp)).differentiableAt
  have hk : ∀ k : Fin 3, DifferentiableAt ℝ (fun q => strip c m H q k) (t, 0) := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp _ hSd
  have hGs := hc.hasDerivAt_chain_snd (param m t) 0
  -- the three coordinates of the transverse derivative
  have q2 : fderiv ℝ (strip c m H) (t, 0) (0, 1) 2 = 0 := by
    rw [fderiv_apply_coord hSd]
    refine fderiv_apply_zero_one (hk 2) ?_
    have e : (fun σ => strip c m H (t, σ) 2) = fun _ => H (param m t) / 32 :=
      funext fun σ => strip_apply_two c m H (t, σ)
    rw [e]
    exact hasDerivAt_const _ _
  have q0 : fderiv ℝ (strip c m H) (t, 0) (0, 1) 0 =
      (fderiv ℝ (chain c) (param m t, 0) (0, 1)).1 / 2 := by
    rw [fderiv_apply_coord hSd]
    refine fderiv_apply_zero_one (hk 0) ?_
    have e : (fun σ => strip c m H (t, σ) 0) = fun σ => (chain c (param m t, σ)).1 / 2 :=
      funext fun σ => strip_apply_zero c m H (t, σ)
    rw [e]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hGs).div_const 2
  have q1 : fderiv ℝ (strip c m H) (t, 0) (0, 1) 1 =
      (fderiv ℝ (chain c) (param m t, 0) (0, 1)).2 / 2 + pinch t * (31 / 128) := by
    rw [fderiv_apply_coord hSd]
    refine fderiv_apply_zero_one (hk 1) ?_
    have e : (fun σ => strip c m H (t, σ) 1) = fun σ => (chain c (param m t, σ)).2 / 2 +
        (σ - StripSurgery.clamp σ) / 4 + pinch t * (31 / 128) * StripSurgery.clamp σ :=
      funext fun σ => strip_apply_one c m H (t, σ)
    rw [e]
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hGs).div_const 2
    have h2 := ((hasDerivAt_id (0 : ℝ)).sub hasDerivAt_clamp_zero).div_const 4
    have h3 := hasDerivAt_clamp_zero.const_mul (pinch t * (31 / 128))
    have h4 : HasDerivAt (fun σ => (chain c (param m t, σ)).2 / 2 +
        (σ - StripSurgery.clamp σ) / 4 + pinch t * (31 / 128) * StripSurgery.clamp σ)
        ((fderiv ℝ (chain c) (param m t, 0) (0, 1)).2 / 2 + (1 - 1) / 4 +
          pinch t * (31 / 128) * 1) 0 := (h1.add h2).add h3
    exact h4.congr_deriv (by ring)
  refine ⟨q2, ?_⟩
  obtain ⟨d0, d1⟩ := hc.deriv_strip_core H t
  obtain ⟨v, hv, hcore⟩ := fderiv_chain_core hc.walk (param m t)
  have hΛ : 0 < deriv (param m) t := lt_of_lt_of_le (by norm_num) (two_le_deriv_param hc.nonneg t)
  have hd := det_fderiv_chain_pos hc.walk (Λ := param m t) (s := 0) (by norm_num)
  have hp : 0 ≤ pinch t * (fderiv ℝ (chain c) (param m t, 0) (1, 0)).1 := by
    by_cases ht : |t| ≤ 5 / 4
    · rw [pinch_of_abs_le ht, zero_mul]
    · rw [not_le] at ht
      have hcos : Real.cos (heading c (param m t)) = 1 := by
        rcases lt_abs.1 ht with h | h
        · rw [hc.heading_right (hc.le_param (by linarith)), mul_comm]
          exact Real.cos_int_mul_two_pi r
        · rw [hc.heading_left (hc.param_le (by linarith)), Real.cos_zero]
      rw [hcore, hcos]
      have := pinch_nonneg t
      simp only
      positivity
  rw [d0, d1, q0, q1]
  nlinarith [mul_pos hΛ hd, mul_nonneg hΛ.le hp]

/-! ### The subset swept out by the strip -/

/-- The part of the flat strip outside the nine squares, narrowing towards them: it is swept out
by every strip along a walk for `5/4 ≤ |t| ≤ 3`. -/
def tails : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ t s : ℝ, 5 / 4 ≤ |t| ∧ |t| ≤ 3 ∧ |s| ≤ 1 ∧
    p = !₂[t, (1 / 128 + pinch t * (31 / 128)) * s, 0]}

/-- The strip for `5/4 ≤ |t|`. -/
theorem IsCurlWalk.strip_tail (hc : IsCurlWalk c m r) (hH0 : ∀ Λ, Λ ≤ 1 / 2 → H Λ = 0)
    (hH1 : ∀ Λ, 2 * (m : ℝ) + 7 / 2 ≤ Λ → H Λ = 0) {t s : ℝ} (ht : 5 / 4 ≤ |t|)
    (hs : |s| ≤ 1) :
    strip c m H (t, s) = !₂[t, (1 / 128 + pinch t * (31 / 128)) * s, 0] := by
  have hcl : StripSurgery.clamp s = s := StripSurgery.clamp_of_abs_le (by linarith)
  rcases le_abs.1 ht with h | h
  · rw [hc.strip_right H (by linarith), hH1 _ (hc.le_param (by linarith)),
      param_of_ge m (by linarith), hcl]
    congr 1
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp
  · rw [hc.strip_left H (by linarith), hH0 _ (hc.param_le (by linarith)),
      param_of_le m (by linarith), hcl]
    congr 1
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp

/-- The strip sweeps out the narrowing ends of the flat strip and the band along the walk between
the parameters `-1/2` and `2 m + 9/2`, scaled by `1 / 2` and lifted by the height function. -/
theorem IsCurlWalk.image_strip (hc : IsCurlWalk c m r) (hH0 : ∀ Λ, Λ ≤ 1 / 2 → H Λ = 0)
    (hH1 : ∀ Λ, 2 * (m : ℝ) + 7 / 2 ≤ Λ → H Λ = 0) :
    strip c m H '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) = tails ∪
      {p | ∃ Λ s : ℝ, -(1 / 2) ≤ Λ ∧ Λ ≤ 2 * m + 9 / 2 ∧ |s| ≤ 1 ∧
        p = !₂[(chain c (Λ, s)).1 / 2, (chain c (Λ, s)).2 / 2, H Λ / 32]} := by
  ext p
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hs' : |s| ≤ 1 := abs_le.2 hs
    by_cases h : |t| ≤ 5 / 4
    · right
      obtain ⟨h1, h2⟩ := hc.param_mem h
      exact ⟨param m t, s, h1, h2, hs', strip_mid c m H h (by linarith)⟩
    · left
      rw [not_le] at h
      exact ⟨t, s, h.le, abs_le.2 ht, hs', hc.strip_tail hH0 hH1 h.le hs'⟩
  · rintro (⟨t, s, h1, h2, hs, rfl⟩ | ⟨Λ, s, h1, h2, hs, rfl⟩)
    · exact ⟨(t, s), ⟨abs_le.1 h2, abs_le.1 hs⟩, hc.strip_tail hH0 hH1 h1 hs⟩
    · obtain ⟨t, ht, rfl⟩ := exists_param_eq h1 h2
      refine ⟨(t, s), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, abs_le.1 hs⟩, ?_⟩
      exact strip_mid c m H (abs_le.2 ht) (by linarith)

/-! ### Strips as embedded bands -/

/-- The parameters of a strip whose cell lies strictly between the way in and the way out. -/
theorem abs_le_of_round {m : ℤ} {t : ℝ} (h0 : 0 < round (param m t))
    (h1 : round (param m t) < 2 * m + 4) : |t| ≤ 1 := by
  have hr := sub_round_mem (param m t)
  rw [abs_le]
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    have hp := param_of_le m hcon.le
    have h0' : (1 : ℝ) ≤ round (param m t) := by exact_mod_cast h0
    linarith [hr.1, hr.2]
  · by_contra hcon
    rw [not_le] at hcon
    have hp := param_of_ge m hcon.le
    have h1' : (round (param m t) : ℝ) ≤ 2 * m + 3 := by
      exact_mod_cast (show round (param m t) ≤ 2 * m + 3 by omega)
    linarith [hr.1, hr.2]

/-- Two points of a strip for `|t| ≤ 5/4` with the same first two coordinates come from the same
point of the band along the walk. -/
theorem strip_eq_imp_chain (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) {t s t' s' : ℝ}
    (ht : |t| ≤ 5 / 4) (ht' : |t'| ≤ 5 / 4) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h0 : strip c m H (t, s) 0 = strip c m H (t', s') 0)
    (h1 : strip c m H (t, s) 1 = strip c m H (t', s') 1) :
    chain c (param m t, s) = chain c (param m t', s') := by
  rw [strip_mid c m H ht (by linarith), strip_mid c m H ht' (by linarith)] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

/-- A strip along a walk is an embedded band of the standard cube, provided that its height
function is smooth, bounded by `1` and zero on the way in and on the way out, and that the strip
separates the passages of the walk through a common grid point. -/
theorem IsCurlWalk.isStripOn (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ Λ, Λ ≤ 1 / 2 → H Λ = 0) (hH1 : ∀ Λ, 2 * (m : ℝ) + 7 / 2 ≤ Λ → H Λ = 0)
    (hHb : ∀ Λ, |H Λ| ≤ 1)
    (hsep : ∀ t s t' s' : ℝ, |s| ≤ 1 → |s'| ≤ 1 → round (param m t) ≠ round (param m t') →
      (c (round (param m t))).gx = (c (round (param m t'))).gx →
      (c (round (param m t))).gy = (c (round (param m t'))).gy →
      strip c m H (t, s) ≠ strip c m H (t', s'))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.IsStripOn 1 (strip c m H) ℓ where
  contDiff := hc.contDiff_strip hH
  flat := hc.strip_flat hH0 hH1
  contDiff_loop j := j.elim0
  loop_add_one j := j.elim0
  mem t ht s hs := hc.strip_mem hHb ht hs
  inj t _ t' _ s s' hs hs' h := by
    rcases hc.strip_inj H hs hs' (by rw [h]) (by rw [h]) with h' | h'
    · exact h'
    · exact absurd h (hsep t s t' s' hs hs' h'.1 h'.2.1 h'.2.2)
  injective_fderiv t _ s hs := hc.injective_fderiv_strip hH hs
  loop_mem j := j.elim0
  loop_inj j := j.elim0
  loop_injective_fderiv j := j.elim0
  loop_ne j := j.elim0

end Skein.Curl
