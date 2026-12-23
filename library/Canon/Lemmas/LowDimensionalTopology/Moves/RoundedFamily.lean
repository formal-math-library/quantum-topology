/-
Rounded polygons as smooth curves, jointly in the parameter and the size of the rounding.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedPolygon
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smoothness of rounded polygons

With a rounding of size at most a quarter a rounded polygon is one corner arc within `3 / 4` of
each vertex.  So it is smooth, also in the size of the rounding, its velocity is a combination of
the two edge vectors at the nearest vertex, and it stays near the polygon.

## Main results

* `LowDimensionalTopology.roundedCurve_eq_cornerArc`: the arc near a vertex.
* `LowDimensionalTopology.contDiff_roundedCurve_family`: joint smoothness.
* `LowDimensionalTopology.hasDerivAt_roundedCurve_of_le`: away from the corners the velocity is the edge
  vector.
* `LowDimensionalTopology.norm_roundedCurve_sub_polyCurve_le`: the distance from the polygon.
-/

open Set Reidemeister HandleCalculus
open scoped ContDiff

noncomputable section

namespace LowDimensionalTopology

/-- Scaling carries one ramp to all others. -/
theorem cornerRamp_eq_mul {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    cornerRamp ε x = ε * cornerRamp 1 (x / ε) := by
  have hsign : ∀ u, softSign 1 (u / ε) = softSign ε u := fun u => by
    simp only [softSign]
    congr 2 <;> field_simp
  have hd : ∀ u, HasDerivAt (fun u => cornerRamp ε u - ε * cornerRamp 1 (u / ε)) 0 u := fun u => by
    refine ((hasDerivAt_cornerRamp ε u).sub (((hasDerivAt_cornerRamp 1 (u / ε)).comp u
      ((hasDerivAt_id u).div_const ε)).const_mul ε)).congr_deriv ?_
    rw [hsign]
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
    x (-ε)
  rw [cornerRamp_of_le hε le_rfl, neg_div, div_self hε.ne', cornerRamp_of_le one_pos le_rfl,
    mul_zero, sub_zero] at h
  linarith

/-- The ramp increases. -/
theorem monotone_cornerRamp (ε : ℝ) : Monotone (cornerRamp ε) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_cornerRamp ε x).differentiableAt) fun x => by
    rw [(hasDerivAt_cornerRamp ε x).deriv]
    exact (cornerRamp_slope_mem ε x).1

/-- Within the rounding the ramp is between zero and the size of the rounding. -/
theorem cornerRamp_mem {ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ ε) : cornerRamp ε x ∈ Icc 0 ε :=
  ⟨(cornerRamp_of_le hε le_rfl).ge.trans (monotone_cornerRamp ε (abs_le.1 hx).1),
    (monotone_cornerRamp ε (abs_le.1 hx).2).trans_eq (cornerRamp_of_ge hε le_rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A rounded corner is smooth also in the size of the rounding. -/
theorem contDiff_cornerArc_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r t : F → ℝ} (hr : ContDiff ℝ ∞ r) (ht : ContDiff ℝ ∞ t) (hpos : ∀ p, 0 < r p) (v e f : E) :
    ContDiff ℝ ∞ fun p => cornerArc (r p) v e f (t p) := by
  simp only [cornerArc, fun p => cornerRamp_eq_mul (hpos p) (t p)]
  exact (contDiff_const.add (ht.smul contDiff_const)).add
    ((hr.mul ((contDiff_cornerRamp 1).comp (ht.div hr fun p => (hpos p).ne'))).smul contDiff_const)

variable {κ : Type*} {m : ℕ} {ε x : ℝ} {K : ℤ} {v : κ × ZMod m → E} {i : κ}

/-- Within `3 / 4` of a vertex a rounded polygon is the arc at this vertex. -/
theorem roundedCurve_eq_cornerArc (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hx : |x - K| < 3 / 4) :
    roundedCurve ε v i x = cornerArc ε (v (i, (K : ZMod m)))
      (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
      (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m))) (x - K) := by
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 (abs_sub_round x)
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  rcases lt_trichotomy (round x) K with g | g | g
  · have g' : round x = K - 1 := by
      have : ((round x : ℤ) : ℝ) > ((K - 2 : ℤ) : ℝ) := by push_cast; linarith
      have : K - 2 < round x := by exact_mod_cast this
      omega
    rw [roundedCurve, g', cornerArc_of_ge hε (by rw [g'] at hr₂; push_cast at hr₂ ⊢; linarith),
      cornerArc_of_le hε (by rw [g'] at hr₂; push_cast at hr₂; linarith), sub_add_cancel]
    push_cast
    simp only [sub_smul, smul_sub, one_smul]
    abel
  · rw [roundedCurve, g]
  · have g' : round x = K + 1 := by
      have : ((round x : ℤ) : ℝ) < ((K + 2 : ℤ) : ℝ) := by push_cast; linarith
      have : round x < K + 2 := by exact_mod_cast this
      omega
    rw [roundedCurve, g', cornerArc_of_le hε (by rw [g'] at hr₁; push_cast at hr₁ ⊢; linarith),
      cornerArc_of_ge hε (by rw [g'] at hr₁; push_cast at hr₁; linarith), add_sub_cancel_right]
    push_cast
    simp only [sub_smul, smul_sub, add_smul, one_smul]
    abel

/-- A rounded polygon with `m` vertices has the period `m`. -/
theorem periodic_roundedCurve (ε : ℝ) (v : κ × ZMod m → E) (i : κ) :
    Function.Periodic (roundedCurve ε v i) (m : ℝ) := fun x => by
  simp only [roundedCurve, round_add_natCast, Int.cast_add, Int.cast_sub, Int.cast_one,
    Int.cast_natCast, ZMod.natCast_self, add_zero]
  congr 1
  ring

/-- Rounded polygons are smooth jointly in the parameter and the size of the rounding. -/
theorem contDiff_roundedCurve_family {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hpos : ∀ u, 0 < r u)
    (hr4 : ∀ u, r u ≤ 1 / 4) (v : κ × ZMod m → E) (i : κ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => roundedCurve (r p.1) v i p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set K := round p.2
  refine ((contDiff_cornerArc_family (hr.comp contDiff_fst)
    (contDiff_snd.sub (contDiff_const (c := (K : ℝ))))
    (fun q : ℝ × ℝ => hpos q.1) (v (i, (K : ZMod m)))
    (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
    (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m)))).contDiffAt).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ q : ℝ × ℝ in nhds p, |q.2 - K| < 3 / 4 :=
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const).mem_nhds
      (show |p.2 - K| < 3 / 4 by linarith [abs_sub_round p.2])
  filter_upwards [hnear] with q hq
  exact roundedCurve_eq_cornerArc (hpos _) (hr4 _) hq

/-- Rounded polygons are smooth. -/
theorem contDiff_roundedCurve (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (v : κ × ZMod m → E) (i : κ) :
    ContDiff ℝ ∞ (roundedCurve ε v i) :=
  (contDiff_roundedCurve_family contDiff_const (fun _ => hε) (fun _ => hε4) v i).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The velocity of a rounded polygon. -/
theorem hasDerivAt_roundedCurve (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (v : κ × ZMod m → E) (i : κ)
    (x : ℝ) : HasDerivAt (roundedCurve ε v i)
      ((1 - (1 + softSign ε (x - round x)) / 2) •
          (v (i, (round x : ℤ)) - v (i, ((round x - 1 : ℤ) : ZMod m))) +
        ((1 + softSign ε (x - round x)) / 2) •
          (v (i, ((round x + 1 : ℤ) : ZMod m)) - v (i, (round x : ℤ)))) x := by
  have hnear : ∀ᶠ y : ℝ in nhds x, |y - round x| < 3 / 4 :=
    (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds
      (show |x - round x| < 3 / 4 by linarith [abs_sub_round x])
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (hnear.mono fun y hy => roundedCurve_eq_cornerArc hε hε4 hy)
  exact (hasDerivAt_cornerArc ε _ _ _ (x - round x)).comp_sub_const x (round x : ℝ)

/-- Away from the corners the velocity is the vector of the edge. -/
theorem hasDerivAt_roundedCurve_of_le (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (v : κ × ZMod m → E) (i : κ)
    {x : ℝ} (hx : ε ≤ |x - round x|) : HasDerivAt (roundedCurve ε v i)
      (v (i, ((⌊x⌋ + 1 : ℤ) : ZMod m)) - v (i, (⌊x⌋ : ℤ))) x := by
  convert hasDerivAt_roundedCurve hε hε4 v i x using 1
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 (abs_sub_round x)
  rcases le_abs.1 hx with h | h
  · rw [softSign_eq_one hε h, show ⌊x⌋ = round x from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
    norm_num
  · rw [softSign_eq_neg_one hε (by linarith), show ⌊x⌋ = round x - 1 from
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, sub_add_cancel]
    norm_num

/-- A rounded polygon is near the nearest vertex while it rounds it. -/
theorem norm_roundedCurve_sub_le {M : ℝ} (hε : 0 < ε) (hx : |x - round x| ≤ ε)
    (hM : ∀ l : ℤ, ‖v (i, ((l + 1 : ℤ) : ZMod m)) - v (i, (l : ZMod m))‖ ≤ M) :
    ‖roundedCurve ε v i x - v (i, (round x : ℤ))‖ ≤ 3 * ε * M := by
  obtain ⟨h0, h1⟩ := cornerRamp_mem hε hx
  have he := hM (round x - 1)
  rw [sub_add_cancel] at he
  have hf := hM (round x)
  rw [roundedCurve, cornerArc, add_assoc, add_sub_cancel_left]
  refine ((norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))).trans ?_
  have hfe := (norm_sub_le _ _).trans (add_le_add hf he)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  have := mul_le_mul hx he (norm_nonneg _) hε.le
  have := mul_le_mul h1 hfe (norm_nonneg _) hε.le
  linarith

/-- A polygon is near its nearest vertex. -/
theorem norm_polyCurve_sub_le {M : ℝ}
    (hM : ∀ l : ℤ, ‖v (i, ((l + 1 : ℤ) : ZMod m)) - v (i, (l : ZMod m))‖ ≤ M) :
    ‖polyCurve v i x - v (i, (round x : ℤ))‖ ≤ |x - round x| * M := by
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 (abs_sub_round x)
  rcases le_total 0 (x - round x) with h | h
  · conv_lhs => rw [show x = ((round x : ℤ) : ℝ) + (x - round x) by ring]
    rw [polyCurve_intCast_add v i _ ⟨h, by linarith⟩, edgePoint_eq_add]
    simp only [cyclicNext]
    rw [show ((round x : ℤ) : ℝ) + (x - round x) = x by ring, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using hM (round x)) (abs_nonneg _)
  · conv_lhs => rw [show x = ((round x - 1 : ℤ) : ℝ) + (x - round x + 1) by push_cast; ring]
    rw [polyCurve_intCast_add v i _ ⟨by linarith, by linarith⟩, edgePoint_eq_add']
    simp only [cyclicNext, Int.cast_sub, Int.cast_one, sub_add_cancel]
    rw [show ((round x : ℤ) : ℝ) - 1 + (x - round x + 1) = x by ring, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, show 1 - (x - round x + 1) = -(x - round x) by ring,
      abs_neg]
    exact mul_le_mul_of_nonneg_left (by
      rw [norm_sub_rev]; simpa using hM (round x - 1)) (abs_nonneg _)

/-- A rounded polygon stays near the polygon. -/
theorem norm_roundedCurve_sub_polyCurve_le {M : ℝ} (hε : 0 < ε)
    (hM : ∀ l : ℤ, ‖v (i, ((l + 1 : ℤ) : ZMod m)) - v (i, (l : ZMod m))‖ ≤ M) :
    ‖roundedCurve ε v i x - polyCurve v i x‖ ≤ 4 * ε * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases le_or_gt ε |x - round x| with h | h
  · rw [roundedCurve_eq_polyCurve hε v i h, sub_self, norm_zero]
    positivity
  · calc ‖roundedCurve ε v i x - polyCurve v i x‖
        ≤ ‖roundedCurve ε v i x - v (i, (round x : ℤ))‖ +
            ‖v (i, (round x : ℤ)) - polyCurve v i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 * ε * M + ε * M := add_le_add (norm_roundedCurve_sub_le hε h.le hM) (by
          rw [norm_sub_rev]
          exact (norm_polyCurve_sub_le hM).trans (mul_le_mul_of_nonneg_right h.le hM0))
      _ = 4 * ε * M := by ring

end LowDimensionalTopology
