import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.LoopPoint
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The kink of a stabilisation

The strand at position `n` of a traced braid, with one crossing to a new position, turns once more
round the centre on the loop of that position. It is drawn here as one arc over the height: outside
a window it is the vertical line at the radius of position `n`, and in the window it runs through
the crossing, round the new loop and through the crossing again.

## Main definitions

* `Canon.SlabTangle.kinkPoint`: the kink by the angle.
* `Canon.SlabTangle.kinkArc`: the kink by the height.
* `Canon.SlabTangle.kinkPlane`: a convex region of the plane that holds the window.

## Main results

* `Canon.SlabTangle.kinkArc_mem_kinkPlane`, `Canon.SlabTangle.deriv_kinkArc_plane_ne_zero`,
  `Canon.SlabTangle.kinkArc_double`: the kink is immersed in the plane, inside the region, with
  double points of one sign.
-/

noncomputable section

open scoped ContDiff Topology Real
open Set Filter
open Real (smoothTransition cos sin tan arctan)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {p n : ℕ} {θ : ℝ} {o : Bool}

/-! ### The two passes through the crossing -/

/-- The share of the crossing that is done at the height `z`. -/
def crossShift (z : ℝ) : ℝ := smoothTransition (smoothTransition (5 - 9 * z))

/-- The depth of a strand of the crossing at the height `z`, up to its sign. -/
def crossDepth (z : ℝ) : ℝ := BraidWord.layerBump (smoothTransition (5 - 9 * z)) / 2

theorem crossShift_of_ge {z : ℝ} (h : 5 / 9 ≤ z) : crossShift z = 0 := by
  simp [crossShift, smoothTransition.zero_of_nonpos (by linarith : 5 - 9 * z ≤ 0)]

theorem crossShift_of_le {z : ℝ} (h : z ≤ 4 / 9) : crossShift z = 1 := by
  simp [crossShift, smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - 9 * z)]

theorem crossShift_mem (z : ℝ) : crossShift z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem crossDepth_of_notMem {z : ℝ} (h : z ∉ Ioo (4 / 9 : ℝ) (5 / 9)) : crossDepth z = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · simp [crossDepth, smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - 9 * z),
      BraidWord.layerBump_outside (u := 1) (Or.inr le_rfl)]
  · simp [crossDepth, smoothTransition.zero_of_nonpos (by linarith : 5 - 9 * z ≤ 0),
      BraidWord.layerBump_outside (u := 0) (Or.inl le_rfl)]

theorem crossDepth_mem (z : ℝ) : crossDepth z ∈ Icc (0 : ℝ) (1 / 2) := by
  have := BraidWord.layerBump_mem (smoothTransition (5 - 9 * z))
  simp only [crossDepth, mem_Icc]
  constructor <;> linarith [this.1, this.2]

/-- Where a crossing is half done its strands have positive depth. -/
theorem crossDepth_pos {z : ℝ} (h : crossShift z = 1 / 2) : 0 < crossDepth z := by
  set u := smoothTransition (5 - 9 * z) with hu
  have h0 : 0 < u := by
    by_contra hle
    simp [crossShift, ← hu, smoothTransition.zero_of_nonpos (not_lt.1 hle)] at h
  have h1 : u < 1 := by
    by_contra hle
    simp [crossShift, ← hu, smoothTransition.one_of_one_le (not_lt.1 hle)] at h
  exact div_pos (mul_pos (smoothTransition.pos_of_pos (by linarith))
    (smoothTransition.pos_of_pos (by linarith))) two_pos

/-- A bump about the vertical direction. -/
private def slopeWeight (x : ℝ) : ℝ :=
  smoothTransition ((π / 4 - x) / (π / 8)) * smoothTransition ((π / 4 + x) / (π / 8))

private theorem slopeWeight_mem (x : ℝ) : slopeWeight x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

private theorem slopeWeight_eq_one {x : ℝ} (h : |x| ≤ π / 8) : slopeWeight x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hp : (0 : ℝ) < π / 8 := by positivity
  rw [slopeWeight, smoothTransition.one_of_one_le ((one_le_div hp).2 (by linarith)),
    smoothTransition.one_of_one_le ((one_le_div hp).2 (by linarith)), one_mul]

private theorem slopeWeight_eq_zero {x : ℝ} (h : π / 4 ≤ |x|) : slopeWeight x = 0 := by
  have hp : (0 : ℝ) ≤ π / 8 := by positivity
  rcases le_abs.1 h with h | h
  · rw [slopeWeight, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hp), zero_mul]
  · rw [slopeWeight, mul_comm, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hp), zero_mul]

/-- A slope for every angle, the tangent near `0`. -/
private def slope (x : ℝ) : ℝ :=
  (slopeWeight x * sin x + (1 - slopeWeight x) * x) /
    (slopeWeight x * cos x + (1 - slopeWeight x))

private theorem slope_den_pos (x : ℝ) : 0 < slopeWeight x * cos x + (1 - slopeWeight x) := by
  rcases lt_or_ge |x| (π / 4) with h | h
  · have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.1 h).1, Real.pi_pos], by linarith [(abs_lt.1 h).2, Real.pi_pos]⟩
    nlinarith [(slopeWeight_mem x).1, (slopeWeight_mem x).2,
      mul_nonneg (slopeWeight_mem x).1 hc.le]
  · simp [slopeWeight_eq_zero h]

private theorem slope_eq_tan {x : ℝ} (h : |x| ≤ π / 8) : slope x = tan x := by
  simp [slope, slopeWeight_eq_one h, Real.tan_eq_sin_div_cos]

private theorem slope_neg (x : ℝ) : slope (-x) = -slope x := by
  have hg : slopeWeight (-x) = slopeWeight x := by
    rw [slopeWeight, slopeWeight, mul_comm]
    congr 2; ring
  rw [slope, slope, hg, Real.sin_neg, Real.cos_neg, ← neg_div]
  congr 1
  ring

private theorem le_slope {k x : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1 / 4) (h : arctan k ≤ x) :
    k ≤ slope x := by
  have h0 : 0 ≤ arctan k := Real.arctan_nonneg.2 hk
  have hp := Real.pi_gt_three
  rcases le_or_gt |x| (π / 8) with h1 | h1
  · rw [slope_eq_tan h1, ← Real.tan_arctan k]
    refine (Real.strictMonoOn_tan.le_iff_le ?_ ?_).2 h
    · exact ⟨Real.neg_pi_div_two_lt_arctan k, Real.arctan_lt_pi_div_two k⟩
    · constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hx : π / 8 < x := by rwa [abs_of_nonneg (h0.trans h)] at h1
  rcases le_or_gt (π / 4) x with h2 | h2
  · have : slopeWeight x = 0 := slopeWeight_eq_zero (h2.trans (le_abs_self x))
    rw [slope, this]
    simp
    linarith
  obtain ⟨g0, g1⟩ := slopeWeight_mem x
  have hs : 2 / π * x ≤ sin x := Real.mul_le_sin (by linarith) (by linarith)
  have h2x : 2 / π * x ≤ x := mul_le_of_le_one_left (by linarith)
    ((div_le_one Real.pi_pos).2 (by linarith))
  have h14 : 1 / 4 ≤ 2 / π * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    linarith
  have hd : slopeWeight x * cos x + (1 - slopeWeight x) ≤ 1 := by
    nlinarith [Real.cos_le_one x]
  rw [slope, le_div_iff₀ (slope_den_pos x)]
  calc k * (slopeWeight x * cos x + (1 - slopeWeight x)) ≤ k * 1 :=
        mul_le_mul_of_nonneg_left hd hk
    _ ≤ 2 / π * x := by linarith
    _ ≤ slopeWeight x * sin x + (1 - slopeWeight x) * x := by nlinarith

private theorem contDiff_slope : ContDiff ℝ ∞ slope := by
  have hg : ContDiff ℝ ∞ slopeWeight :=
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))
  exact ((hg.mul Real.contDiff_sin).add ((contDiff_const.sub hg).mul contDiff_id)).div
    ((hg.mul Real.contDiff_cos).add (contDiff_const.sub hg)) fun x => (slope_den_pos x).ne'

/-- The height of the sector at the angle `θ`, continued to every angle. -/
def passHeight (p : ℕ) (θ : ℝ) : ℝ := 1 / 2 - 6 * ((p : ℝ) + 1) * slope (θ - π)

/-- The half width of the window, as a slope. -/
def windowSlope (p : ℕ) : ℝ := 1 / (8 * (6 * ((p : ℝ) + 1)))

theorem windowSlope_pos (p : ℕ) : 0 < windowSlope p := by
  rw [windowSlope]
  positivity

theorem windowSlope_le (p : ℕ) : windowSlope p ≤ 1 / 48 := by
  rw [windowSlope]
  gcongr
  linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ _)]

private theorem windowSlope_mul (p : ℕ) : 6 * ((p : ℝ) + 1) * windowSlope p = 1 / 8 := by
  rw [windowSlope]
  field_simp

theorem passHeight_le (h : π + arctan (windowSlope p) ≤ θ) : passHeight p θ ≤ 3 / 8 := by
  have := mul_le_mul_of_nonneg_left
    (le_slope (windowSlope_pos p).le ((windowSlope_le p).trans (by norm_num))
      (show arctan (windowSlope p) ≤ θ - π by linarith))
    (show (0 : ℝ) ≤ 6 * ((p : ℝ) + 1) by positivity)
  rw [windowSlope_mul] at this
  rw [passHeight]
  linarith

theorem le_passHeight (h : θ ≤ π - arctan (windowSlope p)) : 5 / 8 ≤ passHeight p θ := by
  have := mul_le_mul_of_nonneg_left
    (le_slope (windowSlope_pos p).le ((windowSlope_le p).trans (by norm_num))
      (show arctan (windowSlope p) ≤ -(θ - π) by linarith))
    (show (0 : ℝ) ≤ 6 * ((p : ℝ) + 1) by positivity)
  rw [windowSlope_mul, slope_neg] at this
  rw [passHeight]
  linarith

private theorem abs_arctan_le (m : ℝ) : |arctan m| ≤ π / 2 * |m| := by
  have h : 2 / π * |arctan m| ≤ |sin (arctan m)| :=
    Real.mul_abs_le_abs_sin (abs_le.2
      ⟨(Real.neg_pi_div_two_lt_arctan m).le, (Real.arctan_lt_pi_div_two m).le⟩)
  have h' : |sin (arctan m)| ≤ |m| := by
    rw [Real.sin_arctan, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √(1 + m ^ 2))]
    exact div_le_self (abs_nonneg m) (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg m]))
  have := h.trans h'
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at this
  linarith

theorem arctan_windowSlope_lt (p : ℕ) : arctan (windowSlope p) < 1 / 2 := by
  have h := (le_abs_self _).trans (abs_arctan_le (windowSlope p))
  rw [abs_of_pos (windowSlope_pos p)] at h
  nlinarith [Real.pi_lt_four, Real.pi_pos, windowSlope_le p, windowSlope_pos p]

theorem passHeight_sectorAngle {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    passHeight p (sectorAngle p z) = z := by
  set m := (z - 1 / 2) / (6 * ((p : ℝ) + 1)) with hm
  have hd : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
  have hm' : |m| ≤ 1 / 12 := by
    rw [hm, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> linarith [hz.1, hz.2, (Nat.cast_nonneg p : (0 : ℝ) ≤ _)]
  have hx : |-arctan m| ≤ π / 8 := by
    rw [abs_neg]
    nlinarith [abs_arctan_le m, Real.pi_pos, abs_nonneg m]
  rw [passHeight, sectorAngle, ← hm, show π - arctan m - π = -arctan m by ring,
    slope_eq_tan hx, Real.tan_neg, Real.tan_arctan, hm]
  field_simp
  ring

theorem contDiff_passHeight (p : ℕ) : ContDiff ℝ ∞ (passHeight p) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_slope.comp (contDiff_id.sub contDiff_const)))

/-! ### The kink by the angle -/

/-- The position along the kink, less that of the old loop. -/
def kinkShift (p : ℕ) (θ : ℝ) : ℝ :=
  crossShift (passHeight p θ) - crossShift (passHeight p (θ - 2 * π))

/-- The depth along the kink. -/
def kinkDepth (p : ℕ) (o : Bool) (θ : ℝ) : ℝ :=
  (if o then 1 else -1) * (crossDepth (passHeight p θ) - crossDepth (passHeight p (θ - 2 * π)))

/-- The kink by the angle. -/
def kinkPoint (p n : ℕ) (o : Bool) (θ : ℝ) : V :=
  sectorPoint p (tracedRadius p ((n : ℝ) + kinkShift p θ)) (kinkDepth p o θ) θ

theorem kinkPoint_first (h : θ ≤ 3 * π - arctan (windowSlope p)) :
    kinkShift p θ = crossShift (passHeight p θ) ∧
      kinkDepth p o θ = (if o then 1 else -1) * crossDepth (passHeight p θ) := by
  have h2 := le_passHeight (p := p) (θ := θ - 2 * π) (by linarith)
  simp [kinkShift, kinkDepth,
    crossShift_of_ge (show (5 : ℝ) / 9 ≤ passHeight p (θ - 2 * π) by linarith),
    crossDepth_of_notMem (z := passHeight p (θ - 2 * π)) fun hm => by linarith [hm.2]]

theorem kinkPoint_second (h : π + arctan (windowSlope p) ≤ θ) :
    kinkShift p θ = 1 - crossShift (passHeight p (θ - 2 * π)) ∧
      kinkDepth p o θ = -((if o then 1 else -1) * crossDepth (passHeight p (θ - 2 * π))) := by
  have h2 := passHeight_le (p := p) h
  simp [kinkShift, kinkDepth, crossShift_of_le (show passHeight p θ ≤ 4 / 9 by linarith),
    crossDepth_of_notMem (z := passHeight p θ) fun hm => by linarith [hm.1]]

theorem kinkPoint_middle (h : π + arctan (windowSlope p) ≤ θ)
    (h' : θ ≤ 3 * π - arctan (windowSlope p)) :
    kinkShift p θ = 1 ∧ kinkDepth p o θ = 0 := by
  obtain ⟨h1, h2⟩ := kinkPoint_first (o := o) h'
  have hz := passHeight_le (p := p) h
  exact ⟨by rw [h1, crossShift_of_le (by linarith)],
    by rw [h2, crossDepth_of_notMem fun hm => by linarith [hm.1]]; simp⟩

theorem kinkPoint_outer
    (h : θ ≤ π - arctan (windowSlope p) ∨ 3 * π + arctan (windowSlope p) ≤ θ) :
    kinkShift p θ = 0 ∧ kinkDepth p o θ = 0 := by
  have ha := Real.arctan_pos.2 (windowSlope_pos p)
  have ha' := arctan_windowSlope_lt p
  have hp := Real.pi_gt_three
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := kinkPoint_first (o := o) (p := p) (θ := θ) (by linarith)
    have hz := le_passHeight (p := p) h
    exact ⟨by rw [h1, crossShift_of_ge (by linarith)],
      by rw [h2, crossDepth_of_notMem fun hm => by linarith [hm.2]]; simp⟩
  · obtain ⟨h1, h2⟩ := kinkPoint_second (o := o) (p := p) (θ := θ) (by linarith)
    have hz := passHeight_le (p := p) (θ := θ - 2 * π) (by linarith)
    exact ⟨by rw [h1, crossShift_of_le (by linarith)]; ring,
      by rw [h2, crossDepth_of_notMem fun hm => by linarith [hm.1]]; simp⟩

theorem kinkShift_mem (p : ℕ) (θ : ℝ) : kinkShift p θ ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt θ (3 * π - arctan (windowSlope p)) with h | h
  · rw [(kinkPoint_first (o := true) h).1]
    exact crossShift_mem _
  · have := arctan_windowSlope_lt p
    rw [(kinkPoint_second (o := true) (p := p) (θ := θ) (by linarith [Real.pi_gt_three])).1]
    constructor <;> linarith [(crossShift_mem (passHeight p (θ - 2 * π))).1,
      (crossShift_mem (passHeight p (θ - 2 * π))).2]

theorem abs_kinkDepth_le (p : ℕ) (o : Bool) (θ : ℝ) : |kinkDepth p o θ| ≤ 1 / 2 := by
  have h1 := crossDepth_mem (passHeight p θ)
  have h2 := crossDepth_mem (passHeight p (θ - 2 * π))
  have he : |(if o then (1 : ℝ) else -1)| = 1 := by cases o <;> simp
  rw [kinkDepth, abs_mul, he, one_mul, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem contDiff_kinkShift (p : ℕ) : ContDiff ℝ ∞ (kinkShift p) := by
  have h : ContDiff ℝ ∞ crossShift := smoothTransition.contDiff.comp
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  exact (h.comp (contDiff_passHeight p)).sub
    (h.comp ((contDiff_passHeight p).comp (contDiff_id.sub contDiff_const)))

theorem contDiff_kinkDepth (p : ℕ) (o : Bool) : ContDiff ℝ ∞ (kinkDepth p o) := by
  have hb : ContDiff ℝ ∞ BraidWord.layerBump :=
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have h : ContDiff ℝ ∞ crossDepth := (hb.comp
    (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))).div_const _
  exact contDiff_const.mul ((h.comp (contDiff_passHeight p)).sub
    (h.comp ((contDiff_passHeight p).comp (contDiff_id.sub contDiff_const))))

/-! ### The kink by the height -/

/-- The abscissa of the straight line through the kink. -/
def kinkLine (p n : ℕ) : ℝ := (p : ℝ) + 1 / 2 - tracedRadius p n

/-- The angle of the kink at a slope, one turn more below the window than above it. -/
def kinkAngle (p : ℕ) (m : ℝ) : ℝ :=
  π - arctan m + 2 * π * smoothTransition ((windowSlope p - m) / (2 * windowSlope p))

theorem deriv_kinkAngle_neg (p : ℕ) (m : ℝ) : deriv (kinkAngle p) m < 0 := by
  have hA := windowSlope_pos p
  set u := (windowSlope p - m) / (2 * windowSlope p) with hu
  have hu' : HasDerivAt (fun t => (windowSlope p - t) / (2 * windowSlope p))
      (-1 / (2 * windowSlope p)) m := ((hasDerivAt_id m).const_sub _).div_const _
  have hs := ((smoothTransition.contDiff.differentiable (n := ∞) (by simp) u).hasDerivAt.comp
    (h := fun t => (windowSlope p - t) / (2 * windowSlope p)) m hu').const_mul (2 * π)
  have h : HasDerivAt (kinkAngle p) (-(1 / (1 + m ^ 2)) +
      2 * π * (deriv smoothTransition u * (-1 / (2 * windowSlope p)))) m :=
    ((Real.hasDerivAt_arctan m).const_sub π).add hs
  rw [h.deriv]
  have h1 : 0 < 1 / (1 + m ^ 2) := by positivity
  have h2 : deriv smoothTransition u * (-1 / (2 * windowSlope p)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  nlinarith [Real.pi_pos]

theorem contDiff_kinkAngle (p : ℕ) : ContDiff ℝ ∞ (kinkAngle p) :=
  (contDiff_const.sub Real.contDiff_arctan).add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))

theorem kinkAngle_of_ge {m : ℝ} (h : windowSlope p ≤ m) : kinkAngle p m = π - arctan m := by
  have := windowSlope_pos p
  rw [kinkAngle, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem kinkAngle_of_le {m : ℝ} (h : m ≤ -windowSlope p) :
    kinkAngle p m = π - arctan m + 2 * π := by
  have := windowSlope_pos p
  rw [kinkAngle, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    mul_one]

/-- The kink as an arc over the height. -/
def kinkArc (p n : ℕ) (o : Bool) (t : ℝ) : V :=
  if |t - 1 / 2| < 2 * windowSlope p * tracedRadius p n then
    kinkPoint p n o (kinkAngle p ((t - 1 / 2) / tracedRadius p n))
  else !₂[kinkLine p n, 0, t]

private theorem kinkPoint_eq_line {t : ℝ} (h : windowSlope p * tracedRadius p n ≤ |t - 1 / 2|)
    (h' : |t - 1 / 2| ≤ 2 * windowSlope p * tracedRadius p n) :
    kinkPoint p n o (kinkAngle p ((t - 1 / 2) / tracedRadius p n)) = !₂[kinkLine p n, 0, t] := by
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  set m := (t - 1 / 2) / tracedRadius p n with hm
  have hA : windowSlope p ≤ |m| := by rwa [hm, abs_div, abs_of_pos hr, le_div_iff₀ hr]
  have hA' : |m| ≤ 2 / 5 := by
    rw [hm, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    nlinarith [windowSlope_le p]
  have hmt : 1 / 2 + tracedRadius p n * m = t := by
    rw [hm, mul_div_cancel₀ _ hr.ne']
    ring
  rcases le_abs.1 hA with hA | hA
  · have he := kinkAngle_of_ge hA
    obtain ⟨h1, h2⟩ := kinkPoint_outer (o := o) (p := p) (θ := kinkAngle p m)
      (.inl (by rw [he]; linarith [Real.arctan_mono hA]))
    rw [kinkPoint, h1, h2, he, add_zero, sectorPoint_vertical hA', hmt]
    rfl
  · have he := kinkAngle_of_le (le_neg.1 hA)
    obtain ⟨h1, h2⟩ := kinkPoint_outer (o := o) (p := p) (θ := kinkAngle p m)
      (.inr (by
        rw [he]
        linarith [(Real.arctan_mono (le_neg.1 hA)).trans_eq (Real.arctan_neg _)]))
    rw [kinkPoint, h1, h2, he, add_zero,
      show π - arctan m + 2 * π = π - arctan m + (1 : ℤ) * (2 * π) by simp,
      sectorPoint_add_turns, sectorPoint_vertical hA', hmt]
    rfl

theorem kinkArc_of_le {t : ℝ} (h : windowSlope p * tracedRadius p n ≤ |t - 1 / 2|) :
    kinkArc p n o t = !₂[kinkLine p n, 0, t] := by
  rw [kinkArc]
  split_ifs with h'
  · exact kinkPoint_eq_line h h'.le
  · rfl

theorem kinkArc_of_ge {t : ℝ} (h : |t - 1 / 2| ≤ windowSlope p * tracedRadius p n) :
    kinkArc p n o t = kinkPoint p n o (kinkAngle p ((t - 1 / 2) / tracedRadius p n)) := by
  rw [kinkArc, if_pos]
  nlinarith [windowSlope_pos p, tracedRadius_pos (p := p) (n : ℝ)]

private theorem kinkArc_eventuallyEq {t : ℝ}
    (h : |t - 1 / 2| < 2 * windowSlope p * tracedRadius p n) :
    kinkArc p n o =ᶠ[𝓝 t]
      fun t => kinkPoint p n o (kinkAngle p ((t - 1 / 2) / tracedRadius p n)) := by
  filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually_lt
    continuousAt_const h] with s hs
  exact if_pos hs

private theorem contDiff_sectorCurve {r y θ : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hy : ContDiff ℝ ∞ y)
    (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ fun t => sectorPoint p (r t) (y t) (θ t) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [sectorPoint] using
      contDiff_const.add ((hr.mul (contDiff_loopShape.comp hθ)).mul (Real.contDiff_cos.comp hθ))
  · simpa [sectorPoint] using hy
  · simpa [sectorPoint] using
      contDiff_const.add ((hr.mul (contDiff_loopShape.comp hθ)).mul (Real.contDiff_sin.comp hθ))

theorem contDiff_kinkPoint (p n : ℕ) (o : Bool) : ContDiff ℝ ∞ (kinkPoint p n o) :=
  contDiff_sectorCurve ((contDiff_tracedRadius p).comp (contDiff_const.add (contDiff_kinkShift p)))
    (contDiff_kinkDepth p o) contDiff_id

theorem contDiff_kinkArc (p n : ℕ) (o : Bool) : ContDiff ℝ ∞ (kinkArc p n o) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have hA := mul_pos (windowSlope_pos p) (tracedRadius_pos (p := p) (n : ℝ))
  rcases lt_or_ge |t - 1 / 2| (2 * windowSlope p * tracedRadius p n) with h | h
  · exact (((contDiff_kinkPoint p n o).comp ((contDiff_kinkAngle p).comp
      ((contDiff_id.sub contDiff_const).div_const _))).contDiffAt).congr_of_eventuallyEq
      (kinkArc_eventuallyEq h)
  · have hl : ContDiff ℝ ∞ fun t : ℝ => (!₂[kinkLine p n, 0, t] : V) :=
      contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp
        exacts [contDiff_const, contDiff_const, contDiff_id]
    refine hl.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt
      (continuous_id.sub continuous_const).abs.continuousAt
      (show windowSlope p * tracedRadius p n < |t - 1 / 2| by linarith)] with s hs
    exact kinkArc_of_le hs.le

theorem abs_kinkArc_depth_le (p n : ℕ) (o : Bool) (t : ℝ) : |kinkArc p n o t 1| ≤ 1 / 2 := by
  rw [kinkArc]
  split_ifs
  · simpa [kinkPoint, sectorPoint] using abs_kinkDepth_le p o _
  · simp

/-- The image of a widened window is the kink by the angle over one turn more than the window. -/
theorem image_kinkArc (p n : ℕ) (o : Bool) {B : ℝ} (hB : windowSlope p ≤ B)
    (hB' : B < 2 * windowSlope p) :
    kinkArc p n o '' Icc (1 / 2 - B * tracedRadius p n) (1 / 2 + B * tracedRadius p n) =
      kinkPoint p n o '' Icc (π - arctan B) (3 * π + arctan B) := by
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hA := windowSlope_pos p
  set f : ℝ → ℝ := fun t => kinkAngle p ((t - 1 / 2) / tracedRadius p n) with hf
  have hfa : StrictAnti f := (strictAnti_of_deriv_neg (deriv_kinkAngle_neg p)).comp_strictMono
    fun a b h => div_lt_div_of_pos_right (sub_lt_sub_right h _) hr
  have hfc : Continuous f := (contDiff_kinkAngle p).continuous.comp (by fun_prop)
  set l := 1 / 2 - B * tracedRadius p n with hl
  set u := 1 / 2 + B * tracedRadius p n with hu
  have hlu : l ≤ u := by simp only [l, u]; nlinarith
  have hfl : f l = 3 * π + arctan B := by
    rw [hf, hl]
    dsimp only
    rw [show (1 / 2 - B * tracedRadius p n - 1 / 2) / tracedRadius p n = -B by field_simp; ring,
      kinkAngle_of_le (neg_le_neg hB), Real.arctan_neg]
    ring
  have hfu : f u = π - arctan B := by
    rw [hf, hu]
    dsimp only
    rw [show (1 / 2 + B * tracedRadius p n - 1 / 2) / tracedRadius p n = B by field_simp; ring,
      kinkAngle_of_ge hB]
  rw [← hfl, ← hfu, ← hfc.continuousOn.image_Icc_of_antitoneOn hlu (hfa.antitone.antitoneOn _),
    image_image]
  refine image_congr fun t ht => ?_
  have hd : |t - 1 / 2| ≤ B * tracedRadius p n := abs_le.2
    ⟨by simp only [l, u, mem_Icc] at ht; linarith [ht.1],
      by simp only [l, u, mem_Icc] at ht; linarith [ht.2]⟩
  rw [kinkArc, if_pos (hd.trans_lt (mul_lt_mul_of_pos_right hB' hr))]

/-! ### The plane of the kink -/

/-- A convex region of the plane inside the loop of position `n`, with the window. -/
def kinkPlane (p n : ℕ) : Set (ℝ × ℝ) :=
  {q | -tracedRadius p n ≤ q.1 - ((p : ℝ) + 1 / 2) ∧
    q.1 - ((p : ℝ) + 1 / 2) ≤ 2 / 5 * tracedRadius p n ∧
    |q.2 - 1 / 2| ≤ tracedRadius p n / 2 ∧
    |q.2 - 1 / 2| ≤ tracedRadius p n / 10 + (q.1 - kinkLine p n) ∧
    (q.1 = kinkLine p n → |q.2 - 1 / 2| < windowSlope p * tracedRadius p n)}

theorem convex_kinkPlane (p n : ℕ) : Convex ℝ (kinkPlane p n) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨u1, u2, u3, u4, u5⟩ := hu
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv
  have hX : (a • u + b • v).1 - ((p : ℝ) + 1 / 2) =
      a * (u.1 - ((p : ℝ) + 1 / 2)) + b * (v.1 - ((p : ℝ) + 1 / 2)) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination ((p : ℝ) + 1 / 2) * hab
  have hXl : (a • u + b • v).1 - kinkLine p n =
      a * (u.1 - kinkLine p n) + b * (v.1 - kinkLine p n) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination kinkLine p n * hab
  have hZ : |(a • u + b • v).2 - 1 / 2| ≤ a * |u.2 - 1 / 2| + b * |v.2 - 1 / 2| := by
    rw [show (a • u + b • v).2 - 1 / 2 = a * (u.2 - 1 / 2) + b * (v.2 - 1 / 2) by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (1 / 2 : ℝ) * hab]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨?_, ?_, ?_, ?_, fun he => hZ.trans_lt ?_⟩
  · rw [hX]
    linear_combination mul_le_mul_of_nonneg_left u1 ha + mul_le_mul_of_nonneg_left v1 hb +
      tracedRadius p n * hab
  · rw [hX]
    linear_combination mul_le_mul_of_nonneg_left u2 ha + mul_le_mul_of_nonneg_left v2 hb +
      2 / 5 * tracedRadius p n * hab
  · linear_combination hZ + mul_le_mul_of_nonneg_left u3 ha + mul_le_mul_of_nonneg_left v3 hb +
      tracedRadius p n / 2 * hab
  · rw [hXl]
    linear_combination hZ + mul_le_mul_of_nonneg_left u4 ha + mul_le_mul_of_nonneg_left v4 hb +
      tracedRadius p n / 10 * hab
  · have u0 : 0 ≤ u.1 - kinkLine p n := by simp only [kinkLine]; linarith
    have v0 : 0 ≤ v.1 - kinkLine p n := by simp only [kinkLine]; linarith
    have hsum : a * (u.1 - kinkLine p n) + b * (v.1 - kinkLine p n) = 0 := by
      rw [← hXl, he, sub_self]
    have hu0 := ((add_eq_zero_iff_of_nonneg (mul_nonneg ha u0) (mul_nonneg hb v0)).1 hsum)
    rcases eq_or_lt_of_le ha with rfl | ha
    · obtain rfl : b = 1 := by simpa using hab
      simpa using v5 (sub_eq_zero.1 (by simpa using hu0.2))
    rcases eq_or_lt_of_le hb with rfl | hb
    · obtain rfl : a = 1 := by simpa using hab
      simpa using u5 (sub_eq_zero.1 (by simpa using hu0.1))
    have hu' := u5 (sub_eq_zero.1 ((mul_eq_zero.1 hu0.1).resolve_left ha.ne'))
    have hv' := v5 (sub_eq_zero.1 ((mul_eq_zero.1 hu0.2).resolve_left hb.ne'))
    calc a * |u.2 - 1 / 2| + b * |v.2 - 1 / 2|
        < a * (windowSlope p * tracedRadius p n) + b * (windowSlope p * tracedRadius p n) := by
          gcongr
      _ = windowSlope p * tracedRadius p n := by rw [← add_mul, hab, one_mul]

theorem line_mem_kinkPlane {t : ℝ} (ht : |t - 1 / 2| < windowSlope p * tracedRadius p n) :
    (kinkLine p n, t) ∈ kinkPlane p n := by
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hA := windowSlope_le p
  refine ⟨?_, ?_, ?_, ?_, fun _ => ht⟩ <;> simp only [kinkLine] <;> nlinarith

theorem line_notMem_kinkPlane {t : ℝ} (ht : windowSlope p * tracedRadius p n ≤ |t - 1 / 2|) :
    (kinkLine p n, t) ∉ kinkPlane p n :=
  fun h => (h.2.2.2.2 rfl).not_ge ht

/-- The loop of the new position is small beside that of position `n`. -/
theorem tracedRadius_succ_le (hp : p ≤ n) :
    tracedRadius p ((n : ℝ) + 1) ≤ 37 / 100 * tracedRadius p n := by
  have he : Real.exp (-1) ≤ 37 / 100 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have h1 : (p : ℝ) + 1 / 8 ≤ (n : ℝ) + 1 := by
    linarith [(Nat.cast_le (α := ℝ)).2 hp]
  rw [tracedRadius_of_ge h1, show (p : ℝ) - ((n : ℝ) + 1) = ((p : ℝ) - n) + -1 by ring,
    Real.exp_add]
  rcases eq_or_lt_of_le hp with rfl | h
  · rw [tracedRadius_of_le le_rfl, sub_self, Real.exp_zero]
    linarith
  · have h0 : (p : ℝ) + 1 / 8 ≤ n := by
      have : ((p + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h
      push_cast at this
      linarith
    rw [tracedRadius_of_ge h0]
    nlinarith [Real.exp_pos ((p : ℝ) - n)]

theorem kinkArc_mem_kinkPlane (hp : p ≤ n) (o : Bool) {t : ℝ}
    (ht : |t - 1 / 2| < windowSlope p * tracedRadius p n) :
    (kinkArc p n o t 0, kinkArc p n o t 2) ∈ kinkPlane p n := by
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hA := windowSlope_pos p
  have hA' := windowSlope_le p
  have ha' := arctan_windowSlope_lt p
  have ha := Real.arctan_pos.2 hA
  have hpi := Real.pi_gt_three
  set m := (t - 1 / 2) / tracedRadius p n with hm
  have hm1 : |m| < windowSlope p := by rwa [hm, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
  set θ := kinkAngle p m with hθ
  have hanti := strictAnti_of_deriv_neg (deriv_kinkAngle_neg p)
  have hθl : π - arctan (windowSlope p) < θ := by
    rw [← kinkAngle_of_ge (le_refl (windowSlope p))]
    exact hanti (abs_lt.1 hm1).2
  have hθu : θ < 3 * π + arctan (windowSlope p) := by
    have := hanti (abs_lt.1 hm1).1
    rw [kinkAngle_of_le le_rfl, Real.arctan_neg] at this
    linarith
  rw [kinkArc_of_ge ht.le]
  change (kinkPoint p n o θ 0, kinkPoint p n o θ 2) ∈ kinkPlane p n
  set r := tracedRadius p ((n : ℝ) + kinkShift p θ) with hr'
  have hr0 : 0 < r := tracedRadius_pos _
  obtain ⟨hs0, hs1⟩ := kinkShift_mem p θ
  have hrle : r ≤ tracedRadius p n := (strictAnti_tracedRadius p).antitone (by linarith)
  have key : ∀ φ : ℝ, |φ| < arctan (windowSlope p) →
      ∀ y, (sectorPoint p r y (π - φ) 0, sectorPoint p r y (π - φ) 2) ∈ kinkPlane p n := by
    intro φ hφ y
    set k := tan φ with hk
    have hφ' : arctan k = φ := Real.arctan_tan (by linarith [(abs_lt.1 hφ).1])
      (by linarith [(abs_lt.1 hφ).2])
    have hka : |k| < windowSlope p := by
      rw [← hφ'] at hφ
      rw [abs_lt] at hφ ⊢
      rw [← Real.arctan_neg] at hφ
      exact ⟨Real.arctan_lt_arctan_iff.1 hφ.1, Real.arctan_lt_arctan_iff.1 hφ.2⟩
    rw [← hφ', sectorPoint_vertical (by linarith)]
    have hrk : |r * k| ≤ tracedRadius p n * windowSlope p := by
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_mul hrle hka.le (abs_nonneg _) hr.le
    refine ⟨?_, ?_, ?_, ?_, fun he => ?_⟩
    · simp; linarith
    · simp; linarith
    · simpa using hrk.trans (by nlinarith)
    · simp [kinkLine, -abs_mul]; nlinarith [hrk]
    · simp [kinkLine] at he ⊢
      rw [he, abs_of_pos hr]
      nlinarith [hka]
  rcases lt_or_ge θ (π + arctan (windowSlope p)) with h1 | h1
  · have := key (π - θ) (abs_lt.2 ⟨by linarith, by linarith⟩) (kinkDepth p o θ)
    rwa [sub_sub_cancel] at this
  rcases lt_or_ge (3 * π - arctan (windowSlope p)) θ with h2 | h2
  · have := key (3 * π - θ) (abs_lt.2 ⟨by linarith, by linarith⟩) (kinkDepth p o θ)
    rw [show π - (3 * π - θ) = θ + (-1 : ℤ) * (2 * π) by push_cast; ring,
      sectorPoint_add_turns] at this
    exact this
  -- on the new loop
  obtain ⟨hk1, -⟩ := kinkPoint_middle (o := o) h1 h2
  have hsmall : r ≤ 37 / 100 * tracedRadius p n := by
    rw [hr', hk1]
    exact tracedRadius_succ_le hp
  have hc1 := mul_le_mul_of_nonneg_left (neg_one_le_loopShape_mul_cos θ) hr0.le
  have hc2 := mul_le_mul_of_nonneg_left (loopShape_mul_cos_le θ) hr0.le
  have hs := mul_le_mul_of_nonneg_left (abs_loopShape_mul_sin_le θ) hr0.le
  have hsz : |r * (loopShape θ * sin θ)| ≤ tracedRadius p n / 2 := by
    rw [abs_mul, abs_of_pos hr0]
    linarith
  refine ⟨?_, ?_, ?_, ?_, fun he => ?_⟩ <;> simp only [kinkPoint, kinkLine, sectorPoint, ← hr'] at *
  · simp [mul_assoc]; linarith
  · simp [mul_assoc]; linarith
  · simpa [mul_assoc] using hsz
  · simp [mul_assoc, -abs_mul]; linarith
  · simp [mul_assoc] at he
    linarith

theorem deriv_kinkArc_plane_ne_zero (p n : ℕ) (o : Bool) (t : ℝ) :
    deriv (fun t => (kinkArc p n o t 0, kinkArc p n o t 2)) t ≠ 0 := by
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hA := mul_pos (windowSlope_pos p) hr
  rcases lt_or_ge |t - 1 / 2| (2 * windowSlope p * tracedRadius p n) with h | h
  · set θf := fun s => kinkAngle p ((s - 1 / 2) / tracedRadius p n) with hθf
    have hθ' : HasDerivAt θf
        (deriv (kinkAngle p) ((t - 1 / 2) / tracedRadius p n) * (1 / tracedRadius p n)) t :=
      ((contDiff_kinkAngle p).differentiable (by simp) _).hasDerivAt.comp
        (h := fun s => (s - 1 / 2) / tracedRadius p n) t
        (((hasDerivAt_id t).sub_const _).div_const _)
    set w := deriv (kinkAngle p) ((t - 1 / 2) / tracedRadius p n) * (1 / tracedRadius p n) with hw
    have hw0 : w ≠ 0 := (mul_neg_of_neg_of_pos (deriv_kinkAngle_neg p _) (by positivity)).ne
    set g := fun θ => tracedRadius p ((n : ℝ) + kinkShift p θ) * loopShape θ with hg
    have hgd : HasDerivAt g (deriv g (θf t)) (θf t) :=
      ((((contDiff_tracedRadius p).comp (contDiff_const.add (contDiff_kinkShift p))).mul
        contDiff_loopShape).differentiable (by simp) _).hasDerivAt
    have hd := ((((hgd.mul (Real.hasDerivAt_cos _)).const_add ((p : ℝ) + 1 / 2)).comp t hθ').prodMk
      (((hgd.mul (Real.hasDerivAt_sin _)).const_add (1 / 2 : ℝ)).comp t hθ'))
    rw [Filter.EventuallyEq.deriv_eq ((kinkArc_eventuallyEq h).mono fun s hs => by
      show (kinkArc p n o s 0, kinkArc p n o s 2) =
        ((p : ℝ) + 1 / 2 + g (θf s) * cos (θf s), 1 / 2 + g (θf s) * sin (θf s))
      rw [hs]
      simp [kinkPoint, sectorPoint, g, θf]), HasDerivAt.deriv (by simpa using hd)]
    intro h0
    simp only [Prod.mk_eq_zero] at h0
    have h1 := (mul_eq_zero.1 h0.1).resolve_right hw0
    have h2 := (mul_eq_zero.1 h0.2).resolve_right hw0
    have h12 : g (θf t) * (sin (θf t) ^ 2 + cos (θf t) ^ 2) = 0 := by
      linear_combination -sin (θf t) * h1 + cos (θf t) * h2
    rw [Real.sin_sq_add_cos_sq, mul_one] at h12
    exact (mul_pos (tracedRadius_pos _) (loopShape_pos _)).ne' h12
  · have he : (fun s => (kinkArc p n o s 0, kinkArc p n o s 2)) =ᶠ[𝓝 t]
        fun s => (kinkLine p n, s) := by
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.sub continuous_const).abs.continuousAt
        (show windowSlope p * tracedRadius p n < |t - 1 / 2| by linarith)] with s hs
      rw [kinkArc_of_le (le_of_lt (by simpa using hs))]
      simp
    rw [he.deriv_eq, ((hasDerivAt_const t (kinkLine p n)).prodMk (hasDerivAt_id' t)).deriv]
    simp

/-- At a double point of the projection the later of the two points has the depth of the sign. -/
theorem kinkArc_double (hp : p ≤ n) (o : Bool) {s t : ℝ} (hst : s < t)
    (h₀ : kinkArc p n o s 0 = kinkArc p n o t 0) (h₂ : kinkArc p n o s 2 = kinkArc p n o t 2) :
    0 < (if o then 1 else -1 : ℝ) * (kinkArc p n o t 1 - kinkArc p n o s 1) := by
  set W := windowSlope p * tracedRadius p n with hW
  have hr := tracedRadius_pos (p := p) (n : ℝ)
  have hin : ∀ u v, u ≠ v → kinkArc p n o u 0 = kinkArc p n o v 0 →
      kinkArc p n o u 2 = kinkArc p n o v 2 → |u - 1 / 2| < W := fun u v huv e0 e2 => by
    by_contra hu
    rw [not_lt] at hu
    rw [kinkArc_of_le hu] at e0 e2
    rcases lt_or_ge |v - 1 / 2| W with hv | hv
    · have := kinkArc_mem_kinkPlane hp o hv
      rw [← e0, ← e2] at this
      exact line_notMem_kinkPlane hu (by simpa using this)
    · rw [kinkArc_of_le hv] at e2
      exact huv (by simpa using e2)
  have hs := hin s t hst.ne h₀ h₂
  have ht := hin t s hst.ne' h₀.symm h₂.symm
  rw [kinkArc_of_ge hs.le, kinkArc_of_ge ht.le] at *
  set f := fun u => kinkAngle p ((u - 1 / 2) / tracedRadius p n) with hf
  have hanti := strictAnti_of_deriv_neg (deriv_kinkAngle_neg p)
  have hlt : f t < f s := hanti (div_lt_div_of_pos_right (sub_lt_sub_right hst _) hr)
  have hrange : ∀ u, |u - 1 / 2| < W →
      π - arctan (windowSlope p) < f u ∧ f u < 3 * π + arctan (windowSlope p) := fun u hu => by
    have hm : |(u - 1 / 2) / tracedRadius p n| < windowSlope p := by
      rwa [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    constructor
    · rw [← kinkAngle_of_ge (le_refl (windowSlope p))]
      exact hanti (abs_lt.1 hm).2
    · have := hanti (abs_lt.1 hm).1
      rw [kinkAngle_of_le le_rfl, Real.arctan_neg] at this
      simp only [f]
      linarith
  obtain ⟨hR, k, hk⟩ := sectorPoint_inj (tracedRadius_pos _) (tracedRadius_pos _) h₀.symm h₂.symm
  have ha := Real.arctan_pos.2 (windowSlope_pos p)
  have ha' := arctan_windowSlope_lt p
  have hpi := Real.pi_gt_three
  obtain ⟨hs1, hs2⟩ := hrange s hs
  obtain ⟨ht1, ht2⟩ := hrange t ht
  change f s = f t + k * (2 * π) at hk
  have hk1 : k = 1 := by
    have h1 : (0 : ℝ) < k := by nlinarith
    have h2 : (k : ℝ) < 2 := by nlinarith
    norm_cast at h1 h2
    omega
  rw [hk1, Int.cast_one, one_mul] at hk
  have hsh : kinkShift p (f t) = kinkShift p (f s) :=
    add_left_cancel ((strictAnti_tracedRadius p).injective hR)
  obtain ⟨at1, at2⟩ := kinkPoint_first (o := o) (p := p) (θ := f t) (by linarith)
  obtain ⟨as1, as2⟩ := kinkPoint_second (o := o) (p := p) (θ := f s) (by linarith)
  rw [hk, add_sub_cancel_right] at as1 as2
  rw [at1, hk, as1] at hsh
  have hB := crossDepth_pos (show crossShift (passHeight p (f t)) = 1 / 2 by linarith)
  show 0 < (if o then 1 else -1 : ℝ) *
    (kinkPoint p n o (f t) 1 - kinkPoint p n o (f s) 1)
  simp [kinkPoint, sectorPoint, at2, hk, as2]
  cases o <;> simp <;> linarith

end Canon.SlabTangle

end
