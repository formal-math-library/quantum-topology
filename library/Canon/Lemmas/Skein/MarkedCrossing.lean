/-
A crossing of two arcs of the half-plane with four marked points, and its two smoothings.
-/
import Canon.Skein.MarkedLinkMonoid
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.MarkedLinkStack
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.TangleStack
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A crossing of two arcs of a marked half-plane

The closed half-plane without the origin is the image of the strip `|Q| ≤ 4 π` of the plane
under the map `(P, Q) ↦ exp ((P + i Q) / 8)`, the two edges of the strip going to the two halves
of the boundary line.  Through the coordinates `P = x + y`, `Q = y - x` the standard crossing
of `ℝ³` and its two smoothings, cut off by the strip `|y - x| ≤ 4 π`, become three links of the
half-plane with the four marked points `(0, ± exp (π / 2))`, `(0, ± exp (-π / 2))`: each is made
of two bands with ends, and the two bands of the first cross once.  This file proves that they
are links of the marked half-plane and that they form a skein triple.

## Main definitions and results

* `Skein.MarkedCrossing.stripPt`, `Skein.MarkedCrossing.chartMap`,
  `Skein.MarkedCrossing.slantStrip`: the strip coordinates of the thickened half-plane.
* `Skein.MarkedCrossing.markedCross`: the four marked points.
* `Skein.MarkedCrossing.IsStripBand`, `Skein.MarkedCrossing.IsStripBand.isMarkedLinkParam`: a
  flat band given in strip coordinates is a link of the marked half-plane.
* `Skein.MarkedCrossing.crossBall`, `Skein.MarkedCrossing.isOrientedBall_crossBall`: an oriented
  coordinate ball which agrees with the strip coordinates on the standard ball.
* `Skein.MarkedCrossing.isMarkedLink_crossingTangle` and its two companions: the three links.
* `Skein.MarkedCrossing.isSkeinTriple_crossing`: they form a skein triple.
* `Skein.MarkedCrossing.mem_image_chartMap_of_mem_markedCross`: each of them has a point over
  every marked point.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.MarkedCrossing

open HalfPlaneBand

/-! ### The exponential strip -/

/-- The first coordinate of the point `exp ((P + i Q) / 8)` of the plane. -/
def stripX (P Q : ℝ) : ℝ := Real.exp (P / 8) * Real.cos (Q / 8)

/-- The second coordinate of the point `exp ((P + i Q) / 8)` of the plane. -/
def stripY (P Q : ℝ) : ℝ := Real.exp (P / 8) * Real.sin (Q / 8)

/-- For `|Q| ≤ 4 π` the point `exp ((P + i Q) / 8)` lies in the closed half-plane: its first
coordinate is nonnegative. -/
theorem stripX_nonneg {P Q : ℝ} (hQ : |Q| ≤ 4 * Real.pi) : 0 ≤ stripX P Q := by
  have h := abs_le.1 hQ
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))

/-- The cosine of `Q / 8` vanishes when `|Q| = 4 π`. -/
theorem cos_eq_zero_of_abs_eq {Q : ℝ} (h : |Q| = 4 * Real.pi) : Real.cos (Q / 8) = 0 := by
  rcases (abs_eq (by positivity)).1 h with h | h
  · rw [h, show 4 * Real.pi / 8 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [h, show -(4 * Real.pi) / 8 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

/-- The sine of `Q / 8` is `1` or `-1` when `|Q| = 4 π`. -/
theorem abs_sin_eq_one_of_abs_eq {Q : ℝ} (h : |Q| = 4 * Real.pi) : |Real.sin (Q / 8)| = 1 := by
  rcases (abs_eq (by positivity)).1 h with h | h
  · rw [h, show 4 * Real.pi / 8 = Real.pi / 2 by ring, Real.sin_pi_div_two, abs_one]
  · rw [h, show -(4 * Real.pi) / 8 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      abs_neg, abs_one]

/-- For `|Q| ≤ 4 π` the point `exp ((P + i Q) / 8)` lies on the boundary line exactly when `|Q| = 4
π`. -/
theorem stripX_le_zero_iff {P Q : ℝ} (hQ : |Q| ≤ 4 * Real.pi) :
    stripX P Q ≤ 0 ↔ |Q| = 4 * Real.pi := by
  constructor
  · intro h
    by_contra hne
    have h' := abs_lt.1 (lt_of_le_of_ne hQ hne)
    have : 0 < stripX P Q :=
      mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    linarith
  · intro h
    rw [stripX, cos_eq_zero_of_abs_eq h, mul_zero]

/-- The map `(P, Q) ↦ exp ((P + i Q) / 8)` is injective on the strip `|Q| ≤ 4 π`. -/
theorem strip_injective {P Q P' Q' : ℝ} (hQ : |Q| ≤ 4 * Real.pi) (hQ' : |Q'| ≤ 4 * Real.pi)
    (hx : stripX P Q = stripX P' Q') (hy : stripY P Q = stripY P' Q') : P = P' ∧ Q = Q' := by
  have e1 := Real.sin_sq_add_cos_sq (Q / 8)
  have e2 := Real.sin_sq_add_cos_sq (Q' / 8)
  have hpos := Real.exp_pos (P / 8)
  have hpos' := Real.exp_pos (P' / 8)
  have hsq : Real.exp (P / 8) ^ 2 = Real.exp (P' / 8) ^ 2 := by
    have : stripX P Q ^ 2 + stripY P Q ^ 2 = stripX P' Q' ^ 2 + stripY P' Q' ^ 2 := by
      rw [hx, hy]
    simp only [stripX, stripY] at this
    nlinarith [this, e1, e2]
  have hexp : Real.exp (P / 8) = Real.exp (P' / 8) := by nlinarith
  have hP : P = P' := by
    have := Real.exp_injective hexp
    linarith
  refine ⟨hP, ?_⟩
  have hsin : Real.sin (Q / 8) = Real.sin (Q' / 8) := by
    simp only [stripY] at hy
    rw [hexp] at hy
    exact mul_left_cancel₀ hpos'.ne' hy
  have h := abs_le.1 hQ
  have h' := abs_le.1 hQ'
  have := Real.injOn_sin (x₁ := Q / 8) ⟨by linarith, by linarith⟩ (x₂ := Q' / 8)
    ⟨by linarith, by linarith⟩ hsin
  linarith

/-- The derivative in `(P, Q)` of the first coordinate of the point `exp ((P + i Q) / 8)`. -/
theorem hasFDerivAt_stripX (w : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => stripX w.1 w.2)
      ((Real.exp (w.1 / 8) / 8 * Real.cos (w.2 / 8)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp (w.1 / 8) * (-Real.sin (w.2 / 8) / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
  have ha : HasDerivAt (fun u : ℝ => Real.exp (u / 8)) (Real.exp (w.1 / 8) / 8) w.1 := by
    exact (((hasDerivAt_id' w.1).div_const 8).exp).congr_deriv (by ring)
  have hb : HasDerivAt (fun u : ℝ => Real.cos (u / 8)) (-Real.sin (w.2 / 8) / 8) w.2 := by
    exact (((hasDerivAt_id' w.2).div_const 8).cos).congr_deriv (by ring)
  exact hasFDerivAt_mul_fst_snd ha hb

/-- The derivative in `(P, Q)` of the second coordinate of the point `exp ((P + i Q) / 8)`. -/
theorem hasFDerivAt_stripY (w : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => stripY w.1 w.2)
      ((Real.exp (w.1 / 8) / 8 * Real.sin (w.2 / 8)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp (w.1 / 8) * (Real.cos (w.2 / 8) / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
  have ha : HasDerivAt (fun u : ℝ => Real.exp (u / 8)) (Real.exp (w.1 / 8) / 8) w.1 := by
    exact (((hasDerivAt_id' w.1).div_const 8).exp).congr_deriv (by ring)
  have hb : HasDerivAt (fun u : ℝ => Real.sin (u / 8)) (Real.cos (w.2 / 8) / 8) w.2 := by
    exact (((hasDerivAt_id' w.2).div_const 8).sin).congr_deriv (by ring)
  exact hasFDerivAt_mul_fst_snd ha hb

/-- The point of the thickened closed half-plane at height `z` over the point
`exp ((P + i Q) / 8)` of the plane; it lies in the closed half-plane when `|Q| ≤ 4 π`. -/
def stripPt (P Q z : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (pt (stripX P Q) (stripY P Q), z)

/-- On the strip `|Q| ≤ 4 π` the point `stripPt P Q z` determines `P`, `Q` and `z`. -/
theorem stripPt_eq_iff {P Q z P' Q' z' : ℝ} (hQ : |Q| ≤ 4 * Real.pi)
    (hQ' : |Q'| ≤ 4 * Real.pi) :
    stripPt P Q z = stripPt P' Q' z' ↔ P = P' ∧ Q = Q' ∧ z = z' := by
  constructor
  · intro h
    have h1 : pt (stripX P Q) (stripY P Q) = pt (stripX P' Q') (stripY P' Q') :=
      congrArg Prod.fst h
    have h2 : z = z' := congrArg Prod.snd h
    rw [pt_eq_iff, max_eq_left (stripX_nonneg hQ), max_eq_left (stripX_nonneg hQ')] at h1
    obtain ⟨e1, e2⟩ := strip_injective hQ hQ' h1.1 h1.2
    exact ⟨e1, e2, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- For `|Q| ≤ 4 π` the point `stripPt P Q z` lies on the boundary of the thickened half-plane
exactly when `|Q| = 4 π`. -/
theorem stripPt_mem_boundary_iff {P Q z : ℝ} (hQ : |Q| ≤ 4 * Real.pi) :
    stripPt P Q z ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
      |Q| = 4 * Real.pi := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, ← stripX_le_zero_iff (P := P) hQ]
  exact ⟨fun h => pt_mem_boundary_iff.1 h.1, fun h => ⟨pt_mem_boundary_iff.2 h, mem_univ _⟩⟩

/-- The four marked points `(0, ± exp (π / 2))` and `(0, ± exp (-π / 2))` on the boundary line
of the closed half-plane. -/
def markedCross : Set (EuclideanHalfSpace 2) :=
  {b | b.val 0 = 0 ∧
    (|b.val 1| = Real.exp (Real.pi / 2) ∨ |b.val 1| = Real.exp (-(Real.pi / 2)))}

/-- A point over an edge `|Q| = 4 π` of the strip lies over a marked point exactly when `|P| = 4 π`.
-/
theorem stripPt_fst_mem_markedCross_iff {P Q z : ℝ} (hQ : |Q| = 4 * Real.pi) :
    (stripPt P Q z).1 ∈ markedCross ↔ |P| = 4 * Real.pi := by
  have h0 : stripX P Q = 0 := by rw [stripX, cos_eq_zero_of_abs_eq hQ, mul_zero]
  have h1 : |stripY P Q| = Real.exp (P / 8) := by
    rw [stripY, abs_mul, abs_sin_eq_one_of_abs_eq hQ, mul_one, abs_of_pos (Real.exp_pos _)]
  show (pt (stripX P Q) (stripY P Q)).val 0 = 0 ∧
    (|(pt (stripX P Q) (stripY P Q)).val 1| = _ ∨ |(pt (stripX P Q) (stripY P Q)).val 1| = _) ↔ _
  rw [pt_val_zero, pt_val_one, h0, h1, max_self, Real.exp_eq_exp, Real.exp_eq_exp]
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨-, h | h⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  · intro h
    refine ⟨rfl, ?_⟩
    rcases abs_cases P with ⟨h', -⟩ | ⟨h', -⟩
    · left
      linarith
    · right
      linarith

/-! ### Flat bands in strip coordinates -/

/-- The band of the thickened half-plane with strip coordinates `P`, `Q` and height `h`: the
point of parameter `p` lies at height `h p` over the point `exp ((P p + i Q p) / 8)`. -/
def sband (P Q h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  stripPt (P p) (Q p) (h p)

/-- The functions `P`, `Q`, `h` are the strip coordinates and the height of a flat band which
joins two of the four marked points: they are smooth; on the rectangle the map `(P, Q)` is an
injective immersion with `|Q| ≤ 4 π`, and `|Q| = 4 π` exactly at the two ends; the two ends lie
at height `0`; and a point of an end has `|P| = 4 π` exactly when it is the middle of the
end. -/
structure IsStripBand (P Q h : ℝ × ℝ → ℝ) : Prop where
  contDiff_fst : ContDiff ℝ ∞ P
  contDiff_snd : ContDiff ℝ ∞ Q
  contDiff_height : ContDiff ℝ ∞ h
  fderiv_inj : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, fderiv ℝ P p v = 0 → fderiv ℝ Q p v = 0 → v = 0
  inj : ∀ p ∈ bandRect, ∀ q ∈ bandRect, P p = P q → Q p = Q q → p = q
  abs_le : ∀ p ∈ bandRect, |Q p| ≤ 4 * Real.pi
  abs_eq_iff : ∀ p ∈ bandRect, (|Q p| = 4 * Real.pi ↔ p.1 = 0 ∨ p.1 = 1)
  height_eq : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → h p = 0
  marked_iff : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (|P p| = 4 * Real.pi ↔ p.2 = 0)

namespace IsStripBand

variable {P Q h : ℝ × ℝ → ℝ}

/-- The first coordinate of the points of a strip band is a smooth function of the parameter. -/
theorem contDiff_stripX (hb : IsStripBand P Q h) :
    ContDiff ℝ ∞ fun p => stripX (P p) (Q p) := by
  have h1 := hb.contDiff_fst
  have h2 := hb.contDiff_snd
  unfold stripX
  fun_prop

/-- The second coordinate of the points of a strip band is a smooth function of the parameter. -/
theorem contDiff_stripY (hb : IsStripBand P Q h) :
    ContDiff ℝ ∞ fun p => stripY (P p) (Q p) := by
  have h1 := hb.contDiff_fst
  have h2 := hb.contDiff_snd
  unfold stripY
  fun_prop

/-- The points of a strip band with parameter in the rectangle lie over the closed half-plane. -/
theorem stripX_nonneg (hb : IsStripBand P Q h) : ∀ q ∈ bandRect, 0 ≤ stripX (P q) (Q q) :=
  fun q hq => MarkedCrossing.stripX_nonneg (hb.abs_le q hq)

/-- A strip band is smooth on the rectangle, as a map to the thickened half-plane. -/
theorem contMDiffOn (hb : IsStripBand P Q h) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (sband P Q h) bandRect :=
  contMDiffOn_band hb.contDiff_stripX.contDiffOn hb.contDiff_stripY.contDiffOn
    hb.contDiff_height.contDiffOn hb.stripX_nonneg

/-- The differential of the projection of the band to the half-plane is injective. -/
theorem exists_hasFDerivAt (hb : IsStripBand P Q h) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    ∃ x' y' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p => stripX (P p) (Q p)) x' p ∧
      HasFDerivAt (fun p => stripY (P p) (Q p)) y' p ∧ ∀ v, x' v = 0 → y' v = 0 → v = 0 := by
  have hP : HasFDerivAt P (fderiv ℝ P p) p :=
    ((hb.contDiff_fst.differentiable (by simp)) p).hasFDerivAt
  have hQ : HasFDerivAt Q (fderiv ℝ Q p) p :=
    ((hb.contDiff_snd.differentiable (by simp)) p).hasFDerivAt
  have hx := (hasFDerivAt_stripX (P p, Q p)).comp p (hP.prodMk hQ)
  have hy := (hasFDerivAt_stripY (P p, Q p)).comp p (hP.prodMk hQ)
  refine ⟨_, _, hx, hy, fun v h1 h2 => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  have hcs := Real.sin_sq_add_cos_sq (Q p / 8)
  have he := (Real.exp_pos (P p / 8)).ne'
  have ha : Real.exp (P p / 8) / 8 * fderiv ℝ P p v = 0 := by
    linear_combination Real.cos (Q p / 8) * h1 + Real.sin (Q p / 8) * h2 -
      Real.exp (P p / 8) / 8 * fderiv ℝ P p v * hcs
  have hb' : Real.exp (P p / 8) / 8 * fderiv ℝ Q p v = 0 := by
    linear_combination -Real.sin (Q p / 8) * h1 + Real.cos (Q p / 8) * h2 -
      Real.exp (P p / 8) / 8 * fderiv ℝ Q p v * hcs
  have hne : Real.exp (P p / 8) / 8 ≠ 0 := div_ne_zero he (by norm_num)
  exact hb.fderiv_inj p hp v ((mul_eq_zero.1 ha).resolve_left hne)
    ((mul_eq_zero.1 hb').resolve_left hne)

/-- A strip band is a system of bands of the thickened half-plane with no closed band and one band
with ends. -/
theorem isBandSystem (hb : IsStripBand P Q h) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => sband P Q h) := by
  refine isBandSystem_single hb.contMDiffOn (fun p hp => ?_) (fun p hp q hq e => ?_)
    (fun p hp => ?_)
  · obtain ⟨x', y', hx, hy, hinj⟩ := hb.exists_hasFDerivAt hp
    exact injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp) hx.hasFDerivWithinAt
      hy.hasFDerivWithinAt
      (((hb.contDiff_height.differentiable (by simp)) p).hasFDerivAt.hasFDerivWithinAt)
      hb.stripX_nonneg (fun v h1 h2 _ => hinj v h1 h2)
  · obtain ⟨e1, e2, -⟩ := (stripPt_eq_iff (hb.abs_le p hp) (hb.abs_le q hq)).1 e
    exact hb.inj p hp q hq e1 e2
  · exact (stripPt_mem_boundary_iff (hb.abs_le p hp)).trans (hb.abs_eq_iff p hp)

/-- A flat band in strip coordinates is a link of the half-plane with the four marked
points. -/
theorem isMarkedLinkParam (hb : IsStripBand P Q h) :
    IsMarkedLinkParam (𝓡∂ 2) markedCross
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => sband P Q h) := by
  refine ⟨hb.isBandSystem, fun _ p hp q hq e hpe => ?_, fun _ t ht => ?_, fun _ => ?_⟩
  · show h p = h q
    rw [hb.height_eq p hp hpe, hb.height_eq q hq (e ▸ hpe)]
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> norm_num
    have ht'' : t = 0 ∨ t = 1 := ht
    have hmem : (t, (0 : ℝ)) ∈ bandRect := ⟨ht', by norm_num, by norm_num⟩
    have key : ∀ q ∈ bandRect, q.1 = t → ((sband P Q h q).1 ∈ markedCross ↔ q.2 = 0) := by
      intro q hq hqt
      have hqe : q.1 = 0 ∨ q.1 = 1 := hqt ▸ ht''
      exact (stripPt_fst_mem_markedCross_iff ((hb.abs_eq_iff q hq).2 hqe)).trans
        (hb.marked_iff q hq hqe)
    refine ⟨(t, 0), ⟨hmem, rfl, (key _ hmem rfl).2 rfl⟩, ?_⟩
    rintro ⟨t', s⟩ ⟨hq, rfl, hqB⟩
    have : s = 0 := (key _ hq rfl).1 hqB
    rw [this]
  · refine ⟨fun _ _ => sband P Q h,
      isSmoothBandDeformation_const (fun i => i.elim0) (fun _ => hb.contMDiffOn),
      fun _ _ => hb.isBandSystem, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun p hp => ?_⟩
    obtain ⟨x', y', hx, hy, hinj⟩ := hb.exists_hasFDerivAt hp
    exact injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp) hx.hasFDerivWithinAt
      hy.hasFDerivWithinAt hb.stripX_nonneg hinj

/-- Changing the sign of the second strip coordinate and of the height of a flat band gives a
flat band: its mirror image in the first coordinate axis of the half-plane, turned upside
down. -/
theorem neg (hb : IsStripBand P Q h) : IsStripBand P (fun p => -Q p) (fun p => -h p) where
  contDiff_fst := hb.contDiff_fst
  contDiff_snd := hb.contDiff_snd.neg
  contDiff_height := hb.contDiff_height.neg
  fderiv_inj p hp v h1 h2 := by
    refine hb.fderiv_inj p hp v h1 ?_
    rw [fderiv_fun_neg] at h2
    simpa using h2
  inj p hp q hq h1 h2 := hb.inj p hp q hq h1 (neg_injective h2)
  abs_le p hp := by rw [abs_neg]; exact hb.abs_le p hp
  abs_eq_iff p hp := by rw [abs_neg]; exact hb.abs_eq_iff p hp
  height_eq p hp hpe := by rw [hb.height_eq p hp hpe, neg_zero]
  marked_iff := hb.marked_iff

end IsStripBand

/-! ### The strip as a chart of the thickened half-plane -/

/-- The strip chart of the thickened closed half-plane: the point `(x, y, z)` of `ℝ³` goes to
the point at height `z` over `exp ((x + y + i (y - x)) / 8)`. -/
def chartMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  stripPt (p 0 + p 1) (p 1 - p 0) (p 2)

/-- The strip `|y - x| ≤ 4 π` of `ℝ³`, which the strip chart maps onto the thickened closed
half-plane without the line over the origin. -/
def slantStrip : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1 - p 0| ≤ 4 * Real.pi}

/-- The strip chart is injective on the strip `|y - x| ≤ 4 π`. -/
theorem injOn_chartMap : InjOn chartMap slantStrip := by
  intro p hp q hq e
  obtain ⟨h1, h2, h3⟩ := (stripPt_eq_iff hp hq).1 e
  ext k
  fin_cases k
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h3

/-- The image of a band in strip coordinates, when the band sweeps out the part of a subset `T`
of `ℝ³` in the strip. -/
theorem image_sband {P Q h : ℝ × ℝ → ℝ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ T ∩ slantStrip ↔
      ∃ q ∈ bandRect, P q = p 0 + p 1 ∧ Q q = p 1 - p 0 ∧ h q = p 2) :
    sband P Q h '' bandRect = chartMap '' (T ∩ slantStrip) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨!₂[(P q - Q q) / 2, (P q + Q q) / 2, h q], (hT _).2 ⟨q, hq, ?_, ?_, ?_⟩, ?_⟩
    · simp
      ring
    · simp
      ring
    · simp
    · simp only [chartMap, sband]
      congr 1 <;> simp <;> ring
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, h1, h2, h3⟩ := (hT p).1 hp
    exact ⟨q, hq, by rw [sband, h1, h2, h3, chartMap]⟩

/-! ### The oriented coordinate ball -/

/-- A lower bound for the first coordinate of the points `exp ((P + i Q) / 8)` with `-6 ≤ P`
and `|Q| ≤ 6`. -/
def floorX : ℝ := Real.exp (-(3 / 4)) * Real.cos (3 / 4)

/-- The cosine of `3 / 4` is positive. -/
theorem cos_three_quarters_pos : 0 < Real.cos (3 / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- The bound `floorX` is positive. -/
theorem floorX_pos : 0 < floorX :=
  mul_pos (Real.exp_pos _) cos_three_quarters_pos

/-- For `-6 ≤ P` and `|Q| ≤ 6` the first coordinate of the point `exp ((P + i Q) / 8)` is at least
`floorX`. -/
theorem floorX_le_stripX {P Q : ℝ} (hP : -6 ≤ P) (hQ : |Q| ≤ 6) : floorX ≤ stripX P Q := by
  have h1 : Real.exp (-(3 / 4)) ≤ Real.exp (P / 8) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.cos (3 / 4) ≤ Real.cos (Q / 8) := by
    rw [← Real.cos_abs (Q / 8)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  exact mul_le_mul h1 h2 cos_three_quarters_pos.le (Real.exp_pos _).le

/-- The derivative of the smooth transition function vanishes at negative arguments. -/
theorem deriv_smoothTransition_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the smooth transition function vanishes at arguments greater than `1`. -/
theorem deriv_smoothTransition_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

/-- A smooth function with positive values and positive derivative which is the identity on
`[floorX, ∞)`: it keeps the points of the plane used by the coordinate ball and pushes the rest
of the plane into the open half-plane. -/
def clamp (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u / floorX - 1) * u +
    (1 - Real.smoothTransition (2 * u / floorX - 1)) * (floorX / 2 * Real.exp (u - floorX))

/-- The function `clamp` is the identity on `[floorX, ∞)`. -/
theorem clamp_of_le {u : ℝ} (hu : floorX ≤ u) : clamp u = u := by
  have h : 1 ≤ 2 * u / floorX - 1 := by
    have : 2 ≤ 2 * u / floorX := by
      rw [le_div_iff₀ floorX_pos]
      linarith
    linarith
  rw [clamp, Real.smoothTransition.one_of_one_le h]
  ring

/-- The function `clamp` has positive values. -/
theorem clamp_pos (u : ℝ) : 0 < clamp u := by
  have hE : 0 < floorX / 2 * Real.exp (u - floorX) :=
    mul_pos (half_pos floorX_pos) (Real.exp_pos _)
  have h0 := Real.smoothTransition.nonneg (2 * u / floorX - 1)
  have h1 := Real.smoothTransition.le_one (2 * u / floorX - 1)
  rcases le_or_gt u 0 with hu | hu
  · have h : 2 * u / floorX - 1 ≤ 0 := by
      have : 2 * u / floorX ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) floorX_pos.le
      linarith
    rw [clamp, Real.smoothTransition.zero_of_nonpos h]
    linarith
  · rw [clamp]
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_pos h hu
      have := mul_nonneg (sub_nonneg.2 h1) hE.le
      linarith

/-- The function `clamp` is smooth. -/
theorem contDiff_clamp : ContDiff ℝ ∞ clamp := by
  unfold clamp
  fun_prop

/-- The derivative of `clamp`. -/
def clamp' (u : ℝ) : ℝ :=
  deriv Real.smoothTransition (2 * u / floorX - 1) * (2 / floorX) * u +
      Real.smoothTransition (2 * u / floorX - 1) * 1 +
    (-(deriv Real.smoothTransition (2 * u / floorX - 1) * (2 / floorX)) *
        (floorX / 2 * Real.exp (u - floorX)) +
      (1 - Real.smoothTransition (2 * u / floorX - 1)) * (floorX / 2 * Real.exp (u - floorX)))

/-- The function `clamp'` is the derivative of `clamp`. -/
theorem hasDerivAt_clamp (u : ℝ) : HasDerivAt clamp (clamp' u) u := by
  have hS : HasDerivAt (fun u : ℝ => Real.smoothTransition (2 * u / floorX - 1))
      (deriv Real.smoothTransition (2 * u / floorX - 1) * (2 / floorX)) u := by
    have h1 : HasDerivAt (fun u : ℝ => 2 * u / floorX - 1) (2 / floorX) u := by
      exact ((((hasDerivAt_id' u).const_mul 2).div_const floorX).sub_const 1).congr_deriv
        (by ring)
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt.comp u h1
  have hE : HasDerivAt (fun u : ℝ => floorX / 2 * Real.exp (u - floorX))
      (floorX / 2 * Real.exp (u - floorX)) u := by
    exact ((((hasDerivAt_id' u).sub_const floorX).exp).const_mul (floorX / 2)).congr_deriv
      (by ring)
  exact (hS.mul (hasDerivAt_id' u)).add (((hasDerivAt_const u (1 : ℝ)).sub hS |>.congr_deriv
    (zero_sub _)).mul hE)

/-- The derivative of `clamp` is positive. -/
theorem clamp'_pos (u : ℝ) : 0 < clamp' u := by
  have hE : 0 < floorX / 2 * Real.exp (u - floorX) :=
    mul_pos (half_pos floorX_pos) (Real.exp_pos _)
  have h0 := Real.smoothTransition.nonneg (2 * u / floorX - 1)
  have h1 := Real.smoothTransition.le_one (2 * u / floorX - 1)
  have hd : 0 ≤ deriv Real.smoothTransition (2 * u / floorX - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hf := floorX_pos
  -- the transition term is nonnegative
  have key : 0 ≤ deriv Real.smoothTransition (2 * u / floorX - 1) * (2 / floorX) *
      (u - floorX / 2 * Real.exp (u - floorX)) := by
    rcases lt_or_ge u (floorX / 2) with hu | hu
    · have : 2 * u / floorX - 1 < 0 := by
        have : 2 * u / floorX < 1 := by
          rw [div_lt_one floorX_pos]
          linarith
        linarith
      rw [deriv_smoothTransition_of_neg this]
      simp
    · rcases le_or_gt u floorX with hu' | hu'
      · have hexp : Real.exp (u - floorX) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have : floorX / 2 * Real.exp (u - floorX) ≤ floorX / 2 := by
          have := mul_le_mul_of_nonneg_left hexp (half_pos floorX_pos).le
          linarith
        exact mul_nonneg (mul_nonneg hd (div_pos two_pos floorX_pos).le) (by linarith)
      · have : 1 < 2 * u / floorX - 1 := by
          have : 2 < 2 * u / floorX := by
            rw [lt_div_iff₀ floorX_pos]
            linarith
          linarith
        rw [deriv_smoothTransition_of_one_lt this]
        simp
  have hmain : 0 < Real.smoothTransition (2 * u / floorX - 1) +
      (1 - Real.smoothTransition (2 * u / floorX - 1)) *
        (floorX / 2 * Real.exp (u - floorX)) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_nonneg (sub_nonneg.2 h1) hE.le
      linarith
  rw [clamp']
  linarith

/-- A chart of the open half-plane by the plane which agrees with the strip chart on the square
of the points with both coordinates in `[-3, 3]`. -/
def crossChart (q : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  pt (clamp (stripX (q 0 + q 1) (q 1 - q 0))) (stripY (q 0 + q 1) (q 1 - q 0))

/-- The chart `crossChart` is a smooth map from the plane to the closed half-plane. -/
theorem contMDiff_crossChart : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ crossChart := by
  have hX : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      clamp (stripX (q 0 + q 1) (q 1 - q 0))) := by
    refine contDiff_clamp.comp ?_
    unfold stripX
    fun_prop
  have hY : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      stripY (q 0 + q 1) (q 1 - q 0)) := by
    unfold stripY
    fun_prop
  have h := contMDiffOn_pt (E' := EuclideanSpace ℝ (Fin 2)) (n := ∞) (T := univ)
    hX.contDiffOn hY.contDiffOn (fun q _ => (clamp_pos _).le)
  exact contMDiffOn_univ.1 h

/-- The linear map `(q₀, q₁) ↦ (q₀ + q₁, q₁ - q₀)` from the plane to the strip coordinates. -/
def toStrip : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

/-- The differential of the chart. -/
theorem mfderiv_crossChart (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) crossChart x =
      planeMap
        (clamp' (stripX (x 0 + x 1) (x 1 - x 0)) •
          ((Real.exp ((x 0 + x 1) / 8) / 8 * Real.cos ((x 1 - x 0) / 8)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.exp ((x 0 + x 1) / 8) * (-Real.sin ((x 1 - x 0) / 8) / 8)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ).comp toStrip)
        (((Real.exp ((x 0 + x 1) / 8) / 8 * Real.sin ((x 1 - x 0) / 8)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.exp ((x 0 + x 1) / 8) * (Real.cos ((x 1 - x 0) / 8) / 8)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ).comp toStrip) := by
  have hL : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => (q 0 + q 1, q 1 - q 0)) toStrip x :=
    toStrip.hasFDerivAt
  have hX := (hasFDerivAt_stripX (x 0 + x 1, x 1 - x 0)).comp x hL
  have hY := (hasFDerivAt_stripY (x 0 + x 1, x 1 - x 0)).comp x hL
  have hcX := (hasDerivAt_clamp (stripX (x 0 + x 1) (x 1 - x 0))).comp_hasFDerivAt x hX
  have h := hasMFDerivWithinAt_pt (mem_univ x) hcX.hasFDerivWithinAt hY.hasFDerivWithinAt
    (fun q _ => (clamp_pos _).le)
  exact (hasMFDerivWithinAt_univ.1 h).mfderiv

/-- The determinant of a linear map of the plane given by its two coordinates. -/
theorem det_planeMap (x' y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    LinearMap.det ((planeMap x' y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      x' (EuclideanSpace.single 0 1) * y' (EuclideanSpace.single 1 1) -
        x' (EuclideanSpace.single 1 1) * y' (EuclideanSpace.single 0 1) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeMap_apply_zero, planeMap_apply_one]

/-- The chart preserves orientation. -/
theorem preserves_crossChart :
    (Manifold.Orientation.euclidean 2).Preserves halfPlaneOrientation crossChart := fun x => by
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (mfderiv_crossChart x) ?_
  rw [det_planeMap]
  have hc := clamp'_pos (stripX (x 0 + x 1) (x 1 - x 0))
  have he := Real.exp_pos ((x 0 + x 1) / 8)
  have hcs := Real.sin_sq_add_cos_sq ((x 1 - x 0) / 8)
  have e : ∀ i j : Fin 2, toStrip (EuclideanSpace.single i (1 : ℝ)) =
      ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 +
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1,
       (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 -
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0) := fun i _ => rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, e 0 0, e 1 0]
  simp only [PiLp.single_apply, if_true, Fin.isValue, one_ne_zero, zero_ne_one, if_false]
  have : 0 < clamp' (stripX (x 0 + x 1) (x 1 - x 0)) * (Real.exp ((x 0 + x 1) / 8) ^ 2 / 32) := by
    positivity
  nlinarith [this, hcs]

/-- On the square of the points with both coordinates in `[-3, 3]` the chart `crossChart` is the
strip chart. -/
theorem crossChart_eq {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ k, |q k| ≤ 3) :
    crossChart q = pt (stripX (q 0 + q 1) (q 1 - q 0)) (stripY (q 0 + q 1) (q 1 - q 0)) := by
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  rw [crossChart,
    clamp_of_le (floorX_le_stripX (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))]

/-- The chart `crossChart` is injective on the square of the points with both coordinates in `[-3,
3]`. -/
theorem injOn_crossChart : InjOn crossChart {q | ∀ k, |q k| ≤ 3} := by
  intro q hq q' hq' e
  have hpi := Real.pi_gt_three
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  have h0' := abs_le.1 (hq' 0)
  have h1' := abs_le.1 (hq' 1)
  have hQ : |q 1 - q 0| ≤ 4 * Real.pi := abs_le.2 ⟨by linarith, by linarith⟩
  have hQ' : |q' 1 - q' 0| ≤ 4 * Real.pi := abs_le.2 ⟨by linarith, by linarith⟩
  rw [crossChart_eq hq, crossChart_eq hq', pt_eq_iff, max_eq_left (stripX_nonneg hQ),
    max_eq_left (stripX_nonneg hQ')] at e
  obtain ⟨e1, e2⟩ := strip_injective hQ hQ' e.1 e.2
  ext k
  fin_cases k
  · show q 0 = q' 0
    linarith
  · show q 1 = q' 1
    linarith

/-- An oriented coordinate ball of the thickened closed half-plane which agrees with the strip
chart on the standard ball. -/
def crossBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (crossChart !₂[p 0, p 1], p 2)

/-- The map `crossBall` is an oriented coordinate ball of the thickened half-plane. -/
theorem isOrientedBall_crossBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) crossBall :=
  isOrientedBall_surfaceChart contMDiff_crossChart preserves_crossChart injOn_crossChart

/-- On the standard ball the coordinate ball `crossBall` is the strip chart. -/
theorem crossBall_eq_chartMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossBall p = chartMap p := by
  rw [mem_standardBall_iff] at hp
  have h : ∀ k, |(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) k| ≤ 3 := by
    intro k
    fin_cases k
    · exact hp.1
    · exact hp.2.1
  rw [crossBall, crossChart_eq h]
  rfl

/-- The standard ball lies in the strip `|y - x| ≤ 4 π`. -/
theorem standardBall_subset_slantStrip : standardBall ⊆ slantStrip := by
  intro p hp
  rw [mem_standardBall_iff] at hp
  have hpi := Real.pi_gt_three
  have h0 := abs_le.1 hp.1
  have h1 := abs_le.1 hp.2.1
  show |p 1 - p 0| ≤ 4 * Real.pi
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The coordinate ball `crossBall` and the strip chart have the same image of every subset of the
standard ball. -/
theorem image_crossBall {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ standardBall) :
    crossBall '' S = chartMap '' S :=
  image_congr fun _ hp => crossBall_eq_chartMap (hS hp)

/-- Inside the coordinate ball, the image under the strip chart of the part of a picture in the
strip is the image of the picture under the coordinate ball. -/
theorem image_inter_image_crossBall (T : Set (EuclideanSpace ℝ (Fin 3))) :
    chartMap '' (T ∩ slantStrip) ∩ crossBall '' standardBall = crossBall '' (T ∩ standardBall) := by
  rw [image_crossBall subset_rfl, image_crossBall inter_subset_right]
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, q, hq, e⟩
    have hqp : q = p := injOn_chartMap (standardBall_subset_slantStrip hq) hp.2 e
    subst hqp
    exact ⟨q, ⟨hp.1, hq⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, ⟨hp.1, standardBall_subset_slantStrip hp.2⟩, rfl⟩, p, hp.2, rfl⟩

/-- Outside the coordinate ball, the image under the strip chart of the part of a picture in
the strip is the image of the part of the picture outside the standard ball. -/
theorem image_diff_image_crossBall (T : Set (EuclideanSpace ℝ (Fin 3))) :
    chartMap '' (T ∩ slantStrip) \ crossBall '' standardBall =
      chartMap '' ((T \ standardBall) ∩ slantStrip) := by
  rw [image_crossBall subset_rfl]
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, ⟨⟨hp.1, fun hb => hx ⟨p, hb, rfl⟩⟩, hp.2⟩, rfl⟩
  · rintro ⟨p, ⟨⟨hT, hnb⟩, hs⟩, rfl⟩
    refine ⟨⟨p, ⟨hT, hs⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq, e⟩
    have hqp : q = p := injOn_chartMap (standardBall_subset_slantStrip hq) hs e
    exact hnb (hqp ▸ hq)

/-! ### The three pictures outside the standard ball -/

/-- The four straight pieces common to the standard crossing and its two smoothings outside the
standard ball: the bands of half-width `1/4` around the coordinate axes of the plane `z = 0`,
where `3 < |x|` or `3 < |y|`. -/
def outerStubs : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ ((3 < |p 0| ∧ |p 1| ≤ 1 / 4) ∨ (3 < |p 1| ∧ |p 0| ≤ 1 / 4))}

/-- Outside the standard ball the standard crossing consists of the four straight pieces
`outerStubs`. -/
theorem crossingTangle_diff_standardBall : crossingTangle \ standardBall = outerStubs := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hB⟩
    · have hz : |p 2| ≤ 3 := by
        rw [h2, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 0)]
      rcases ColumnBand.lt_abs_of_notMem_standardBall hB hz with h3 | h3
      · refine ⟨?_, Or.inl ⟨h3, h1⟩⟩
        rw [h2, hill_of_one_le (by linarith)]
      · linarith
    · have hz : |p 2| ≤ 3 := by
        rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 1)]
      rcases ColumnBand.lt_abs_of_notMem_standardBall hB hz with h3 | h3
      · linarith
      · refine ⟨?_, Or.inr ⟨h3, h1⟩⟩
        rw [h2, hill_of_one_le (by linarith), neg_zero]
  · rintro ⟨h2, ⟨h3, h1⟩ | ⟨h3, h1⟩⟩
    · refine ⟨Or.inl ⟨h1, ?_⟩, fun hB => ?_⟩
      · rw [h2, hill_of_one_le (by linarith)]
      · rw [mem_standardBall_iff] at hB
        linarith [hB.1]
    · refine ⟨Or.inr ⟨h1, ?_⟩, fun hB => ?_⟩
      · rw [h2, hill_of_one_le (by linarith), neg_zero]
      · rw [mem_standardBall_iff] at hB
        linarith [hB.2.1]

/-- Outside the standard ball the `0`-smoothing consists of the four straight pieces `outerStubs`.
-/
theorem zeroSmoothing_diff_standardBall : zeroSmoothing \ standardBall = outerStubs := by
  ext p
  constructor
  · rintro ⟨⟨h2, h⟩, hB⟩
    have h3 := ColumnBand.lt_abs_of_notMem_standardBall hB (by rw [h2]; simp)
    exact ⟨h2, (ColumnBand.zeroSmoothing_cond_iff h3).1 h⟩
  · rintro ⟨h2, h⟩
    have h3 : 3 < |p 0| ∨ 3 < |p 1| := h.imp And.left And.left
    refine ⟨⟨h2, (ColumnBand.zeroSmoothing_cond_iff h3).2 h⟩, fun hB => ?_⟩
    rw [mem_standardBall_iff] at hB
    rcases h3 with h3 | h3
    · linarith [hB.1]
    · linarith [hB.2.1]

/-- Outside the standard ball the `∞`-smoothing consists of the four straight pieces `outerStubs`.
-/
theorem inftySmoothing_diff_standardBall : inftySmoothing \ standardBall = outerStubs := by
  ext p
  constructor
  · rintro ⟨⟨h2, h⟩, hB⟩
    have h3 := ColumnBand.lt_abs_of_notMem_standardBall hB (by rw [h2]; simp)
    exact ⟨h2, (ColumnBand.inftySmoothing_cond_iff h3).1 h⟩
  · rintro ⟨h2, h⟩
    have h3 : 3 < |p 0| ∨ 3 < |p 1| := h.imp And.left And.left
    refine ⟨⟨h2, (ColumnBand.inftySmoothing_cond_iff h3).2 h⟩, fun hB => ?_⟩
    rw [mem_standardBall_iff] at hB
    rcases h3 with h3 | h3
    · linarith [hB.1]
    · linarith [hB.2.1]

/-! ### The two bands of the crossing -/

/-- The speed of the bands of the crossing along their cores. -/
def alongLen : ℝ := 8 * Real.pi - 1 / 2

/-- The speed `alongLen` is positive. -/
theorem alongLen_pos : 0 < alongLen := by
  have := Real.pi_gt_three
  unfold alongLen
  linarith

/-- The coordinate along the core of the middle line of a band of the crossing. -/
def alongA (τ : ℝ) : ℝ :=
  alongLen * τ - 4 * Real.pi +
    (Real.smoothTransition (3 * τ) + Real.smoothTransition (3 * τ - 2)) / 4

/-- The slant of the cross-sections of a band of the crossing: `1/4` at its two ends, which
lie on the edges of the strip, and `0` in its middle third. -/
def alongB (τ : ℝ) : ℝ :=
  (1 - Real.smoothTransition (3 * τ) + Real.smoothTransition (3 * τ - 2)) / 4

/-- The coordinate along the core of the point of parameter `(τ, s)` of a band of the crossing:
it runs from `s / 4 - 4 π` at `τ = 0` to `s / 4 + 4 π` at `τ = 1`, and does not depend on `s`
for `1/3 ≤ τ ≤ 2/3`. -/
def along (q : ℝ × ℝ) : ℝ := alongA q.1 + alongB q.1 * q.2

/-- At the end `τ = 0` the coordinate along the core is `s / 4 - 4 π`. -/
theorem along_zero (s : ℝ) : along (0, s) = s / 4 - 4 * Real.pi := by
  have h2 : Real.smoothTransition (0 - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp only [along, alongA, alongB, mul_zero, Real.smoothTransition.zero, h2]
  ring

/-- At the end `τ = 1` the coordinate along the core is `s / 4 + 4 π`. -/
theorem along_one (s : ℝ) : along (1, s) = s / 4 + 4 * Real.pi := by
  have h3 : Real.smoothTransition (3 * 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h1 : Real.smoothTransition (3 * 1 - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [along, alongA, alongB, h3, h1, alongLen]
  ring

/-- For `1 / 3 ≤ τ ≤ 2 / 3` the coordinate along the core does not depend on `s`. -/
theorem along_mid {τ : ℝ} (h1 : 1 / 3 ≤ τ) (h2 : τ ≤ 2 / 3) (s : ℝ) :
    along (τ, s) = alongLen * τ - 4 * Real.pi + 1 / 4 := by
  have hk : Real.smoothTransition (3 * τ) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hm : Real.smoothTransition (3 * τ - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [along, alongA, alongB, hk, hm]
  ring

/-- In `τ` the coordinate along the core grows at least at the speed `alongLen`. -/
theorem along_le_along {τ τ' s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (h : τ ≤ τ') :
    alongLen * (τ' - τ) ≤ along (τ', s) - along (τ, s) := by
  have hk : Real.smoothTransition (3 * τ) ≤ Real.smoothTransition (3 * τ') :=
    Real.smoothTransition.monotone (by linarith)
  have hm : Real.smoothTransition (3 * τ - 2) ≤ Real.smoothTransition (3 * τ' - 2) :=
    Real.smoothTransition.monotone (by linarith)
  have h1 := mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hs.2)
  have h2 := mul_nonneg (sub_nonneg.2 hm) (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s)
  simp only [along, alongA, alongB]
  linarith

/-- The coordinate along the core increases strictly in `τ`. -/
theorem along_lt_along {τ τ' s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (h : τ < τ') :
    along (τ, s) < along (τ', s) := by
  have h1 := along_le_along hs h.le
  have h2 := mul_pos alongLen_pos (sub_pos.2 h)
  linarith

/-- For a fixed `s` the coordinate along the core determines `τ`. -/
theorem along_injective {τ τ' s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (h : along (τ, s) = along (τ', s)) : τ = τ' := by
  rcases lt_trichotomy τ τ' with h' | h' | h'
  · exact absurd h (along_lt_along hs h').ne
  · exact h'
  · exact absurd h.symm (along_lt_along hs h').ne

/-- The function `alongA` is smooth. -/
theorem contDiff_alongA : ContDiff ℝ ∞ alongA := by
  unfold alongA
  fun_prop

/-- The function `alongB` is smooth. -/
theorem contDiff_alongB : ContDiff ℝ ∞ alongB := by
  unfold alongB
  fun_prop

/-- The coordinate along the core is a smooth function of the parameter. -/
theorem contDiff_along : ContDiff ℝ ∞ along := by
  unfold along alongA alongB
  fun_prop

/-- The differential of the coordinate along the core, with positive derivative along the
band. -/
theorem exists_hasFDerivAt_along {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ HasFDerivAt along
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hA : HasDerivAt alongA (deriv alongA p.1) p.1 :=
    ((contDiff_alongA.differentiable (by simp)) p.1).hasDerivAt
  have hB : HasDerivAt alongB (deriv alongB p.1) p.1 :=
    ((contDiff_alongB.differentiable (by simp)) p.1).hasDerivAt
  have h := hasFDerivAt_add_mul_fst_snd (a₀ := alongA) (a := alongB) (b := fun s => s) (p := p)
    hA hB (hasDerivAt_id' p.2)
  refine ⟨deriv alongA p.1 + deriv alongB p.1 * p.2, alongB p.1 * 1, ?_, h⟩
  have hmono : Monotone (fun τ => alongA τ + alongB τ * p.2 - alongLen * τ) := by
    intro τ τ' hττ
    have := along_le_along hp hττ
    simp only [along] at this
    show alongA τ + alongB τ * p.2 - alongLen * τ ≤ alongA τ' + alongB τ' * p.2 - alongLen * τ'
    linarith
  have hd : HasDerivAt (fun τ => alongA τ + alongB τ * p.2 - alongLen * τ)
      (deriv alongA p.1 + deriv alongB p.1 * p.2 - alongLen) p.1 :=
    ((hA.add (hB.mul_const p.2)).sub ((hasDerivAt_id' p.1).const_mul alongLen)).congr_deriv
      (by ring)
  have := hmono.deriv_nonneg (x := p.1)
  rw [hd.deriv] at this
  linarith [alongLen_pos]

/-- Every point of the parallelogram cut out of a band of the crossing by the strip is
reached. -/
theorem exists_along_eq {s x : ℝ} (hx : |s / 4 - x| ≤ 4 * Real.pi) :
    ∃ τ ∈ Icc (0 : ℝ) 1, along (τ, s) = x := by
  have hc : ContinuousOn (fun τ => along (τ, s)) (Icc 0 1) :=
    (contDiff_along.continuous.comp (by fun_prop)).continuousOn
  have hx' := abs_le.1 hx
  have hmem : x ∈ Icc (along (0, s)) (along (1, s)) := by
    rw [along_zero, along_one]
    constructor <;> linarith
  exact intermediate_value_Icc (zero_le_one' ℝ) hc hmem

/-- On the rectangle the coordinate along the core lies between its values at the two ends. -/
theorem along_mem_Icc {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    q.2 / 4 - 4 * Real.pi ≤ along q ∧ along q ≤ q.2 / 4 + 4 * Real.pi := by
  obtain ⟨τ, s⟩ := q
  have hs : s ∈ Icc (-1 : ℝ) 1 := hq.2
  have hτ : τ ∈ Icc (0 : ℝ) 1 := hq.1
  have h0 := along_le_along hs hτ.1
  have h1 := along_le_along hs hτ.2
  rw [along_zero] at h0
  rw [along_one] at h1
  have := mul_nonneg alongLen_pos.le hτ.1
  have := mul_nonneg alongLen_pos.le (sub_nonneg.2 hτ.2)
  constructor <;> linarith

/-- The first strip coordinate of the upper band of the crossing. -/
def overP (q : ℝ × ℝ) : ℝ := along q + q.2 / 4

/-- The second strip coordinate of the upper band of the crossing. -/
def overQ (q : ℝ × ℝ) : ℝ := q.2 / 4 - along q

/-- The height of the upper band of the crossing. -/
def overH (q : ℝ × ℝ) : ℝ := hill (along q)

/-- The derivative of the function `q ↦ q.2 / c` on the plane. -/
theorem hasFDerivAt_snd_div (c : ℝ) (p : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => q.2 / c)
    ((1 / c : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul_const (c⁻¹ : ℝ)
  exact h.congr_fderiv (by ext <;> simp)

/-- The strip coordinates and the height of the upper band of the crossing satisfy the conditions on
a strip band. -/
theorem isStripBand_over : IsStripBand overP overQ overH where
  contDiff_fst := contDiff_along.add (contDiff_snd.div_const 4)
  contDiff_snd := (contDiff_snd.div_const 4).sub contDiff_along
  contDiff_height := contDiff_hill.comp contDiff_along
  fderiv_inj p hp v h1 h2 := by
    obtain ⟨a, b, ha, halong⟩ := exists_hasFDerivAt_along (p := p) hp.2
    have hP : HasFDerivAt overP _ p := halong.add (hasFDerivAt_snd_div 4 p)
    have hQ : HasFDerivAt overQ _ p := (hasFDerivAt_snd_div 4 p).sub halong
    rw [hP.fderiv] at h1
    rw [hQ.fderiv] at h2
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    have hv2 : v.2 = 0 := by linarith
    rw [hv2] at h1
    have hv1 : v.1 = 0 := by
      have : a * v.1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left ha.ne'
    exact Prod.ext hv1 hv2
  inj p hp q hq h1 h2 := by
    obtain ⟨τ, s⟩ := p
    obtain ⟨τ', s'⟩ := q
    simp only [overP, overQ] at h1 h2
    have hs : s = s' := by linarith
    subst hs
    have hr : along (τ, s) = along (τ', s) := by linarith
    rw [along_injective hp.2 hr]
  abs_le p hp := by
    have := along_mem_Icc hp
    exact abs_le.2 ⟨by unfold overQ; linarith, by unfold overQ; linarith⟩
  abs_eq_iff p hp := by
    obtain ⟨τ, s⟩ := p
    have hs : s ∈ Icc (-1 : ℝ) 1 := hp.2
    have hτ : τ ∈ Icc (0 : ℝ) 1 := hp.1
    have hpi := Real.pi_pos
    constructor
    · intro h
      by_contra hne
      rw [not_or] at hne
      have h0 := along_lt_along hs (lt_of_le_of_ne hτ.1 (Ne.symm hne.1))
      have h1 := along_lt_along hs (lt_of_le_of_ne hτ.2 hne.2)
      rw [along_zero] at h0
      rw [along_one] at h1
      have : |overQ (τ, s)| < 4 * Real.pi := by
        rw [abs_lt]
        constructor <;> simp only [overQ] <;> linarith
      linarith
    · rintro (h | h)
      · have h' : τ = 0 := h
        subst h'
        simp only [overQ, along_zero]
        rw [abs_of_nonneg (by linarith)]
        ring
      · have h' : τ = 1 := h
        subst h'
        simp only [overQ, along_one]
        rw [abs_of_nonpos (by linarith)]
        ring
  height_eq p hp hpe := by
    obtain ⟨τ, s⟩ := p
    have hs : s ∈ Icc (-1 : ℝ) 1 := hp.2
    have hpi := Real.pi_gt_three
    rcases hpe with h | h
    · have h' : τ = 0 := h
      subst h'
      refine hill_of_one_le ?_
      rw [along_zero, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.2]
    · have h' : τ = 1 := h
      subst h'
      refine hill_of_one_le ?_
      rw [along_one, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.1]
  marked_iff p hp hpe := by
    obtain ⟨τ, s⟩ := p
    have hs : s ∈ Icc (-1 : ℝ) 1 := hp.2
    have hpi := Real.pi_gt_three
    rcases hpe with h | h
    · have h' : τ = 0 := h
      subst h'
      simp only [overP, along_zero]
      rw [abs_of_nonpos (by linarith [hs.2])]
      constructor <;> intro h <;> linarith
    · have h' : τ = 1 := h
      subst h'
      simp only [overP, along_one]
      rw [abs_of_nonneg (by linarith [hs.1])]
      constructor <;> intro h <;> linarith

/-- The upper band of the standard crossing, as a set. -/
def overSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1| ≤ 1 / 4 ∧ p 2 = hill (p 0)}

/-- The lower band of the standard crossing, as a set. -/
def underSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 1 / 4 ∧ p 2 = -hill (p 1)}

/-- The upper band and the lower band of the standard crossing are disjoint. -/
theorem disjoint_overSet_underSet : Disjoint overSet underSet := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, h2⟩ ⟨h3, h4⟩
  have ha : 0 < hill (p 0) := hill_pos_iff.2 (by linarith)
  have hb : 0 < hill (p 1) := hill_pos_iff.2 (by linarith)
  linarith

/-- The points of the upper band in the strip are the points with strip coordinates `overP`, `overQ`
and height `overH` at a parameter of the rectangle. -/
theorem mem_overSet_inter_strip_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ overSet ∩ slantStrip ↔
      ∃ q ∈ bandRect, overP q = p 0 + p 1 ∧ overQ q = p 1 - p 0 ∧ overH q = p 2 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h1' := abs_le.1 h1
    have hx : |4 * p 1 / 4 - p 0| ≤ 4 * Real.pi := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      exact h3
    obtain ⟨τ, hτ, e⟩ := exists_along_eq hx
    refine ⟨(τ, 4 * p 1), ⟨hτ, by constructor <;> linarith⟩, ?_, ?_, ?_⟩
    · simp only [overP, e]
      ring
    · simp only [overQ, e]
      ring
    · simp only [overH, e, h2]
  · rintro ⟨q, hq, e1, e2, e3⟩
    simp only [overP, overQ, overH] at e1 e2 e3
    have hr : along q = p 0 := by linarith
    have hs : q.2 / 4 = p 1 := by linarith
    have hq2 := bandRect_snd hq
    refine ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, by rw [← e3, hr]⟩, ?_⟩
    show |p 1 - p 0| ≤ 4 * Real.pi
    rw [← e2]
    exact isStripBand_over.abs_le q hq

/-- The points of the lower band in the strip are the points with strip coordinates `overP`,
`-overQ` and height `-overH` at a parameter of the rectangle. -/
theorem mem_underSet_inter_strip_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ underSet ∩ slantStrip ↔
      ∃ q ∈ bandRect, overP q = p 0 + p 1 ∧ -overQ q = p 1 - p 0 ∧ -overH q = p 2 := by
  have key := mem_overSet_inter_strip_iff !₂[p 1, p 0, -p 2]
  have e0 : (!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 0 = p 1 := rfl
  have e1 : (!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 1 = p 0 := rfl
  have e2 : (!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 2 = -p 2 := rfl
  rw [e0, e1, e2] at key
  have hmem : p ∈ underSet ∩ slantStrip ↔ (!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) ∈
      overSet ∩ slantStrip := by
    show (|p 0| ≤ 1 / 4 ∧ p 2 = -hill (p 1)) ∧ |p 1 - p 0| ≤ 4 * Real.pi ↔
      (|(!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 1| ≤ 1 / 4 ∧
        (!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 2 =
          hill ((!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 0)) ∧
      |(!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 1 -
        (!₂[p 1, p 0, -p 2] : EuclideanSpace ℝ (Fin 3)) 0| ≤ 4 * Real.pi
    rw [e0, e1, e2, abs_sub_comm (p 0) (p 1), neg_eq_iff_eq_neg]
  rw [hmem, key]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The bands of the two smoothings -/

/-- The rounded absolute value `smoothAbs u` is at most `c` when `|u| ≤ c` and `5 / 2 ≤ c`. -/
theorem smoothAbs_le_of_abs_le {u c : ℝ} (hc : 5 / 2 ≤ c) (hu : |u| ≤ c) : smoothAbs u ≤ c := by
  rcases le_or_gt (3 / 2) |u| with h | h
  · rw [smoothAbs_eq_abs_of_le h]
    exact hu
  · linarith [smoothAbs_le u]

/-- For `5 / 2 < c` the rounded absolute value `smoothAbs u` is `c` exactly when `|u| = c`. -/
theorem smoothAbs_eq_iff {u c : ℝ} (hc : 5 / 2 < c) : smoothAbs u = c ↔ |u| = c := by
  rcases le_or_gt (3 / 2) |u| with h | h
  · rw [smoothAbs_eq_abs_of_le h]
  · have := smoothAbs_le u
    constructor <;> intro h' <;> linarith

/-- The square of a sign `ε` with `|ε| = 1` is `1`. -/
theorem sign_mul_self {ε : ℝ} (hε : |ε| = 1) : ε * ε = 1 := by
  rw [← abs_mul_abs_self, hε, mul_one]

/-- A sign `ε` with `|ε| = 1` is not zero. -/
theorem sign_ne_zero {ε : ℝ} (hε : |ε| = 1) : ε ≠ 0 := by
  rintro rfl
  simp at hε

/-- A point with `|2 τ - 1| = 1` and `0 ≤ τ ≤ 1` is an end. -/
theorem abs_two_mul_sub_one_eq_iff {τ : ℝ} : |2 * τ - 1| = 1 ↔ τ = 0 ∨ τ = 1 := by
  rw [abs_eq (zero_le_one' ℝ)]
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      rw [h]
      norm_num
    · left
      rw [h]
      norm_num

/-- For `τ` in `[0, 1]` the number `2 τ - 1` lies in `[-1, 1]`. -/
theorem abs_two_mul_sub_one_le {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : |2 * τ - 1| ≤ 1 :=
  abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- The differential of a band of a smoothing across its core. -/
theorem hasFDerivAt_smoothing {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f f' p) (ε : ℝ) :
    HasFDerivAt (fun q => ε * (smoothAbs (f q) + q.2 / 2))
      (ε • (deriv smoothAbs (f p) • f' + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hS : HasDerivAt smoothAbs (deriv smoothAbs (f p)) (f p) :=
    ((contDiff_smoothAbs.differentiable (by simp)) _).hasDerivAt
  exact ((hS.comp_hasFDerivAt p hf).add (hasFDerivAt_snd_div 2 p)).const_mul ε

/-- The coordinates `f` along the core and `ε (smoothAbs f + s / 2)` across it immerse a band
of a smoothing. -/
theorem smoothing_fderiv_inj {f : ℝ × ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (ha : a ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (v : ℝ × ℝ) (h1 : fderiv ℝ f p v = 0)
    (h2 : fderiv ℝ (fun q => ε * (smoothAbs (f q) + q.2 / 2)) p v = 0) : v = 0 := by
  rw [hf.fderiv] at h1
  rw [(hasFDerivAt_smoothing hf ε).fderiv] at h2
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  have h3 := (mul_eq_zero.1 h2).resolve_left hε
  have hv2 : v.2 = 0 := by linear_combination 2 * h3 - 2 * deriv smoothAbs (f p) * h1
  rw [hv2, mul_zero, add_zero] at h1
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left ha) hv2

/-- The second strip coordinate of the bands of the `∞`-smoothing. -/
def inftyQ (q : ℝ × ℝ) : ℝ := (2 * q.1 - 1) * (4 * Real.pi)

/-- The first strip coordinate of the band of the `∞`-smoothing on the side `ε`. -/
def inftyP (ε : ℝ) (q : ℝ × ℝ) : ℝ := ε * (smoothAbs (inftyQ q) + q.2 / 2)

/-- The derivative of the function `t ↦ 2 t - 1` is `2`. -/
theorem hasDerivAt_two_mul_sub_one (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t :=
  (((hasDerivAt_id' t).const_mul 2).sub_const 1).congr_deriv (mul_one 2)

/-- The derivative of the strip coordinate `inftyQ`. -/
theorem hasFDerivAt_inftyQ (p : ℝ × ℝ) :
    HasFDerivAt inftyQ ((2 * (4 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((2 * p.1 - 1) * 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_mul_fst_snd (a := fun t => 2 * t - 1) (b := fun _ => 4 * Real.pi)
    (hasDerivAt_two_mul_sub_one p.1) (hasDerivAt_const p.2 _)

/-- The strip coordinate `inftyQ` is smooth. -/
theorem contDiff_inftyQ : ContDiff ℝ ∞ inftyQ := by
  unfold inftyQ
  fun_prop

/-- The absolute value of the strip coordinate `inftyQ`. -/
theorem abs_inftyQ (q : ℝ × ℝ) : |inftyQ q| = |2 * q.1 - 1| * (4 * Real.pi) := by
  rw [inftyQ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]

/-- The strip coordinate `inftyQ` reaches the edges `|Q| = 4 π` of the strip exactly at the two ends
`τ = 0` and `τ = 1`. -/
theorem abs_inftyQ_eq_iff (q : ℝ × ℝ) : |inftyQ q| = 4 * Real.pi ↔ q.1 = 0 ∨ q.1 = 1 := by
  rw [abs_inftyQ, ← abs_two_mul_sub_one_eq_iff]
  have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    exact mul_right_cancel₀ hpi (by rw [h, one_mul])
  · intro h
    rw [h, one_mul]

/-- The strip coordinates of the band of the `∞`-smoothing on the side `ε`, at the height `0`,
satisfy the conditions on a strip band. -/
theorem isStripBand_infty {ε : ℝ} (hε : |ε| = 1) :
    IsStripBand (inftyP ε) inftyQ (fun _ => 0) where
  contDiff_fst :=
    contDiff_const.mul ((contDiff_smoothAbs.comp contDiff_inftyQ).add (contDiff_snd.div_const 2))
  contDiff_snd := contDiff_inftyQ
  contDiff_height := contDiff_const
  fderiv_inj p _ v h1 h2 :=
    smoothing_fderiv_inj (hasFDerivAt_inftyQ p) (by positivity) (sign_ne_zero hε) v h2 h1
  inj p _ q _ h1 h2 := by
    have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    have e1 : p.1 = q.1 := by
      have := mul_right_cancel₀ hpi h2
      linarith
    simp only [inftyP] at h1
    rw [h2] at h1
    have e2 : p.2 = q.2 := by
      have := mul_left_cancel₀ (sign_ne_zero hε) h1
      linarith
    exact Prod.ext e1 e2
  abs_le p hp := by
    rw [abs_inftyQ]
    have := abs_two_mul_sub_one_le hp.1
    have hpi := Real.pi_pos
    nlinarith
  abs_eq_iff p _ := abs_inftyQ_eq_iff p
  height_eq _ _ _ := rfl
  marked_iff p hp hpe := by
    have hQ : |inftyQ p| = 4 * Real.pi := (abs_inftyQ_eq_iff p).2 hpe
    have hpi := Real.pi_gt_three
    have hS : smoothAbs (inftyQ p) = 4 * Real.pi := by
      rw [smoothAbs_eq_abs_of_le (by rw [hQ]; linarith), hQ]
    have hs := bandRect_snd hp
    rw [inftyP, abs_mul, hε, one_mul, hS, abs_of_nonneg (by linarith)]
    constructor <;> intro h <;> linarith

/-- The first strip coordinate of the bands of the `0`-smoothing. -/
def zeroP (q : ℝ × ℝ) : ℝ := (2 * q.1 - 1) * (4 * Real.pi - q.2 / 2)

/-- The second strip coordinate of the band of the `0`-smoothing on the side `ε`. -/
def zeroQ (ε : ℝ) (q : ℝ × ℝ) : ℝ := ε * (smoothAbs (zeroP q) + q.2 / 2)

/-- The derivative of the strip coordinate `zeroP`. -/
theorem hasFDerivAt_zeroP (p : ℝ × ℝ) :
    HasFDerivAt zeroP ((2 * (4 * Real.pi - p.2 / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((2 * p.1 - 1) * -(1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_mul_fst_snd (a := fun t => 2 * t - 1) (b := fun s => 4 * Real.pi - s / 2)
    (hasDerivAt_two_mul_sub_one p.1) (((hasDerivAt_id' p.2).div_const 2).const_sub _)

/-- The strip coordinate `zeroP` is smooth. -/
theorem contDiff_zeroP : ContDiff ℝ ∞ zeroP := by
  unfold zeroP
  fun_prop

/-- On the rectangle the number `4 π - s / 2`, half the length of the band of the `0`-smoothing in
the coordinate `P`, exceeds `5 / 2`. -/
theorem width_pos {q : ℝ × ℝ} (hq : q ∈ bandRect) : 5 / 2 < 4 * Real.pi - q.2 / 2 := by
  have hpi := Real.pi_gt_three
  have hs := bandRect_snd hq
  linarith

/-- The absolute value of the strip coordinate `zeroP` on the rectangle. -/
theorem abs_zeroP {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    |zeroP q| = |2 * q.1 - 1| * (4 * Real.pi - q.2 / 2) := by
  rw [zeroP, abs_mul, abs_of_pos (a := 4 * Real.pi - q.2 / 2) (by linarith [width_pos hq])]

/-- The absolute value of the strip coordinate `zeroQ ε` on the rectangle. -/
theorem abs_zeroQ {ε : ℝ} (hε : |ε| = 1) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    |zeroQ ε q| = smoothAbs (zeroP q) + q.2 / 2 := by
  have hs := bandRect_snd hq
  rw [zeroQ, abs_mul, hε, one_mul, abs_of_nonneg (by linarith [one_le_smoothAbs (zeroP q)])]

/-- The strip coordinate `zeroQ ε` reaches the edges `|Q| = 4 π` of the strip exactly at the two
ends `τ = 0` and `τ = 1`. -/
theorem abs_zeroQ_eq_iff {ε : ℝ} (hε : |ε| = 1) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    |zeroQ ε q| = 4 * Real.pi ↔ q.1 = 0 ∨ q.1 = 1 := by
  have hw := width_pos hq
  rw [abs_zeroQ hε hq, ← abs_two_mul_sub_one_eq_iff]
  have e : smoothAbs (zeroP q) + q.2 / 2 = 4 * Real.pi ↔
      smoothAbs (zeroP q) = 4 * Real.pi - q.2 / 2 := by
    constructor <;> intro h <;> linarith
  rw [e, smoothAbs_eq_iff hw, abs_zeroP hq]
  constructor
  · intro h
    exact mul_right_cancel₀ (by linarith : 4 * Real.pi - q.2 / 2 ≠ 0) (by rw [h, one_mul])
  · intro h
    rw [h, one_mul]

/-- The strip coordinates of the band of the `0`-smoothing on the side `ε`, at the height `0`,
satisfy the conditions on a strip band. -/
theorem isStripBand_zero {ε : ℝ} (hε : |ε| = 1) :
    IsStripBand zeroP (zeroQ ε) (fun _ => 0) where
  contDiff_fst := contDiff_zeroP
  contDiff_snd :=
    contDiff_const.mul ((contDiff_smoothAbs.comp contDiff_zeroP).add (contDiff_snd.div_const 2))
  contDiff_height := contDiff_const
  fderiv_inj p hp v h1 h2 :=
    smoothing_fderiv_inj (hasFDerivAt_zeroP p) (by linarith [width_pos hp]) (sign_ne_zero hε) v
      h1 h2
  inj p hp q _ h1 h2 := by
    simp only [zeroQ] at h2
    rw [h1] at h2
    have e2 : p.2 = q.2 := by
      have := mul_left_cancel₀ (sign_ne_zero hε) h2
      linarith
    have hw := width_pos hp
    simp only [zeroP] at h1
    rw [← e2] at h1
    have e1 : p.1 = q.1 := by
      have := mul_right_cancel₀ (by linarith : 4 * Real.pi - p.2 / 2 ≠ 0) h1
      linarith
    exact Prod.ext e1 e2
  abs_le p hp := by
    have hw := width_pos hp
    rw [abs_zeroQ hε hp]
    have hP : |zeroP p| ≤ 4 * Real.pi - p.2 / 2 := by
      rw [abs_zeroP hp]
      have := abs_two_mul_sub_one_le hp.1
      nlinarith
    linarith [smoothAbs_le_of_abs_le hw.le hP]
  abs_eq_iff p hp := abs_zeroQ_eq_iff hε hp
  height_eq _ _ _ := rfl
  marked_iff p hp hpe := by
    have hw := width_pos hp
    rw [abs_zeroP hp, abs_two_mul_sub_one_eq_iff.2 hpe, one_mul]
    constructor <;> intro h <;> linarith

/-- The band of the `0`-smoothing on the side `ε`, as a set. -/
def zeroPiece (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |ε * (p 1 - p 0) - smoothAbs (p 0 + p 1)| ≤ 1 / 2}

/-- The band of the `∞`-smoothing on the side `ε`, as a set. -/
def inftyPiece (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |ε * (p 0 + p 1) - smoothAbs (p 1 - p 0)| ≤ 1 / 2}

/-- For `1 ≤ S` the number `|a|` lies within `1 / 2` of `S` exactly when `a` or `-a` does. -/
theorem abs_abs_sub_le_iff {a S : ℝ} (hS : 1 ≤ S) :
    |(|a|) - S| ≤ 1 / 2 ↔ |1 * a - S| ≤ 1 / 2 ∨ |-1 * a - S| ≤ 1 / 2 := by
  rw [one_mul, neg_one_mul]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := (abs_le.1 h).1
        linarith
  · rw [abs_of_nonpos ha]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · have := (abs_le.1 h).1
        linarith
      · exact h

/-- For `1 ≤ S` the numbers `a` and `-a` do not both lie within `1 / 2` of `S`. -/
theorem not_abs_sub_le_and {a S : ℝ} (hS : 1 ≤ S) :
    ¬ (|1 * a - S| ≤ 1 / 2 ∧ |-1 * a - S| ≤ 1 / 2) := by
  rintro ⟨h1, h2⟩
  have := (abs_le.1 h1).1
  have := (abs_le.1 h2).1
  linarith

/-- The `0`-smoothing is the union of its two bands. -/
theorem zeroSmoothing_eq : zeroSmoothing = zeroPiece 1 ∪ zeroPiece (-1) := by
  ext p
  show p 2 = 0 ∧ |(|p 1 - p 0|) - smoothAbs (p 0 + p 1)| ≤ 1 / 2 ↔
    (p 2 = 0 ∧ _) ∨ (p 2 = 0 ∧ _)
  rw [abs_abs_sub_le_iff (one_le_smoothAbs _), and_or_left]

/-- The `∞`-smoothing is the union of its two bands. -/
theorem inftySmoothing_eq : inftySmoothing = inftyPiece 1 ∪ inftyPiece (-1) := by
  ext p
  show p 2 = 0 ∧ |(|p 0 + p 1|) - smoothAbs (p 1 - p 0)| ≤ 1 / 2 ↔
    (p 2 = 0 ∧ _) ∨ (p 2 = 0 ∧ _)
  rw [abs_abs_sub_le_iff (one_le_smoothAbs _), and_or_left]

/-- The two bands of the `0`-smoothing are disjoint. -/
theorem disjoint_zeroPiece : Disjoint (zeroPiece 1) (zeroPiece (-1)) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, h1⟩ ⟨-, h2⟩
  exact not_abs_sub_le_and (one_le_smoothAbs _) ⟨h1, h2⟩

/-- The two bands of the `∞`-smoothing are disjoint. -/
theorem disjoint_inftyPiece : Disjoint (inftyPiece 1) (inftyPiece (-1)) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, h1⟩ ⟨-, h2⟩
  exact not_abs_sub_le_and (one_le_smoothAbs _) ⟨h1, h2⟩

/-- The points of the band of the `∞`-smoothing on the side `ε` in the strip are the points at the
height `0` with strip coordinates `inftyP ε`, `inftyQ` at a parameter of the rectangle. -/
theorem mem_inftyPiece_inter_strip_iff {ε : ℝ} (hε : |ε| = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ inftyPiece ε ∩ slantStrip ↔
      ∃ q ∈ bandRect, inftyP ε q = p 0 + p 1 ∧ inftyQ q = p 1 - p 0 ∧ (0 : ℝ) = p 2 := by
  have hε2 := sign_mul_self hε
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨⟨h2, h⟩, h3⟩
    have h3' : |p 1 - p 0| ≤ 4 * Real.pi := h3
    have h' := abs_le.1 h
    have h3'' := abs_le.1 h3'
    have hQ : inftyQ (((p 1 - p 0) / (4 * Real.pi) + 1) / 2,
        2 * (ε * (p 0 + p 1) - smoothAbs (p 1 - p 0))) = p 1 - p 0 := by
      simp only [inftyQ]
      rw [show 2 * (((p 1 - p 0) / (4 * Real.pi) + 1) / 2) - 1 = (p 1 - p 0) / (4 * Real.pi) by
        ring, div_mul_cancel₀ _ (by positivity : (4 : ℝ) * Real.pi ≠ 0)]
    refine ⟨(((p 1 - p 0) / (4 * Real.pi) + 1) / 2,
      2 * (ε * (p 0 + p 1) - smoothAbs (p 1 - p 0))), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, hQ, h2.symm⟩
    · have : -1 ≤ (p 1 - p 0) / (4 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      show 0 ≤ ((p 1 - p 0) / (4 * Real.pi) + 1) / 2
      linarith
    · have : (p 1 - p 0) / (4 * Real.pi) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      show ((p 1 - p 0) / (4 * Real.pi) + 1) / 2 ≤ 1
      linarith
    · show -1 ≤ 2 * (ε * (p 0 + p 1) - smoothAbs (p 1 - p 0))
      linarith
    · show 2 * (ε * (p 0 + p 1) - smoothAbs (p 1 - p 0)) ≤ 1
      linarith
    · rw [inftyP, hQ]
      linear_combination (p 0 + p 1) * hε2
  · rintro ⟨q, hq, e1, e2, e3⟩
    have hs := bandRect_snd hq
    refine ⟨⟨e3.symm, ?_⟩, ?_⟩
    · have e : ε * (p 0 + p 1) - smoothAbs (p 1 - p 0) = q.2 / 2 := by
        rw [← e1, ← e2, inftyP]
        linear_combination (smoothAbs (inftyQ q) + q.2 / 2) * hε2
      rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · show |p 1 - p 0| ≤ 4 * Real.pi
      rw [← e2]
      exact (isStripBand_infty hε).abs_le q hq

/-- The points of the band of the `0`-smoothing on the side `ε` in the strip are the points at the
height `0` with strip coordinates `zeroP`, `zeroQ ε` at a parameter of the rectangle. -/
theorem mem_zeroPiece_inter_strip_iff {ε : ℝ} (hε : |ε| = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ zeroPiece ε ∩ slantStrip ↔
      ∃ q ∈ bandRect, zeroP q = p 0 + p 1 ∧ zeroQ ε q = p 1 - p 0 ∧ (0 : ℝ) = p 2 := by
  have hε2 := sign_mul_self hε
  have hpi := Real.pi_gt_three
  constructor
  · rintro ⟨⟨h2, h⟩, h3⟩
    have h3' : |p 1 - p 0| ≤ 4 * Real.pi := h3
    have h' := abs_le.1 h
    set s := 2 * (ε * (p 1 - p 0) - smoothAbs (p 0 + p 1)) with hs
    have hc : 0 < 4 * Real.pi - s / 2 := by linarith
    have hεle : ε * (p 1 - p 0) ≤ 4 * Real.pi := by
      have : |ε * (p 1 - p 0)| ≤ 4 * Real.pi := by rwa [abs_mul, hε, one_mul]
      exact (abs_le.1 this).2
    have ha : |p 0 + p 1| ≤ 4 * Real.pi - s / 2 := by
      have := abs_le_smoothAbs (p 0 + p 1)
      linarith
    have ha' := abs_le.1 ha
    have hP : zeroP (((p 0 + p 1) / (4 * Real.pi - s / 2) + 1) / 2, s) = p 0 + p 1 := by
      simp only [zeroP]
      rw [show 2 * (((p 0 + p 1) / (4 * Real.pi - s / 2) + 1) / 2) - 1 =
        (p 0 + p 1) / (4 * Real.pi - s / 2) by ring, div_mul_cancel₀ _ hc.ne']
    refine ⟨(((p 0 + p 1) / (4 * Real.pi - s / 2) + 1) / 2, s), ⟨⟨?_, ?_⟩, ?_, ?_⟩, hP, ?_,
      h2.symm⟩
    · have : -1 ≤ (p 0 + p 1) / (4 * Real.pi - s / 2) := by
        rw [le_div_iff₀ hc]
        linarith
      show 0 ≤ ((p 0 + p 1) / (4 * Real.pi - s / 2) + 1) / 2
      linarith
    · have : (p 0 + p 1) / (4 * Real.pi - s / 2) ≤ 1 := by
        rw [div_le_iff₀ hc]
        linarith
      show ((p 0 + p 1) / (4 * Real.pi - s / 2) + 1) / 2 ≤ 1
      linarith
    · show -1 ≤ s
      linarith
    · show s ≤ 1
      linarith
    · rw [zeroQ, hP]
      show ε * (smoothAbs (p 0 + p 1) + s / 2) = p 1 - p 0
      rw [hs]
      linear_combination (p 1 - p 0) * hε2
  · rintro ⟨q, hq, e1, e2, e3⟩
    have hs := bandRect_snd hq
    refine ⟨⟨e3.symm, ?_⟩, ?_⟩
    · have e : ε * (p 1 - p 0) - smoothAbs (p 0 + p 1) = q.2 / 2 := by
        rw [← e1, ← e2, zeroQ]
        linear_combination (smoothAbs (zeroP q) + q.2 / 2) * hε2
      rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · show |p 1 - p 0| ≤ 4 * Real.pi
      rw [← e2]
      exact (isStripBand_zero hε).abs_le q hq

/-! ### The three links and the skein triple -/

/-- The strip chart maps the parts in the strip of two disjoint sets to disjoint sets. -/
theorem disjoint_image_chartMap {T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3))} (hd : Disjoint T₁ T₂) :
    Disjoint (chartMap '' (T₁ ∩ slantStrip)) (chartMap '' (T₂ ∩ slantStrip)) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have hqp : q = p := injOn_chartMap hq.2 hp.2 e
  exact Set.disjoint_left.1 hd hp.1 (hqp ▸ hq.1)

/-- Two flat bands in strip coordinates which sweep out the parts in the strip of two disjoint
subsets of `ℝ³` parametrise a link of the half-plane with the four marked points, whose set of
points is the image of the part of the union in the strip. -/
theorem isMarkedLinkParam_pair {P₁ Q₁ h₁ P₂ Q₂ h₂ : ℝ × ℝ → ℝ} (hb₁ : IsStripBand P₁ Q₁ h₁)
    (hb₂ : IsStripBand P₂ Q₂ h₂) {T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (e₁ : sband P₁ Q₁ h₁ '' bandRect = chartMap '' (T₁ ∩ slantStrip))
    (e₂ : sband P₂ Q₂ h₂ '' bandRect = chartMap '' (T₂ ∩ slantStrip)) (hd : Disjoint T₁ T₂) :
    IsMarkedLinkParam (𝓡∂ 2) markedCross
        (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) Fin.elim0)
        (Fin.append (fun _ : Fin 1 => sband P₁ Q₁ h₁) (fun _ : Fin 1 => sband P₂ Q₂ h₂)) ∧
      bandSystemSet
          (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) Fin.elim0)
          (Fin.append (fun _ : Fin 1 => sband P₁ Q₁ h₁) (fun _ : Fin 1 => sband P₂ Q₂ h₂)) =
        chartMap '' ((T₁ ∪ T₂) ∩ slantStrip) := by
  constructor
  · refine hb₁.isMarkedLinkParam.append hb₂.isMarkedLinkParam ?_
    rw [bandSystemSet_single, bandSystemSet_single, e₁, e₂]
    exact disjoint_image_chartMap hd
  · rw [TangleStack.bandSystemSet_append, bandSystemSet_single, bandSystemSet_single, e₁, e₂,
      union_inter_distrib_right, image_union]

/-- The two bands of the crossing parametrise a link whose set of points is the image of the
part of the standard crossing in the strip. -/
theorem isMarkedLinkParam_crossing :
    IsMarkedLinkParam (𝓡∂ 2) markedCross
        (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) Fin.elim0)
        (Fin.append (fun _ : Fin 1 => sband overP overQ overH)
          (fun _ : Fin 1 => sband overP (fun p => -overQ p) fun p => -overH p)) ∧
      bandSystemSet
          (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) Fin.elim0)
          (Fin.append (fun _ : Fin 1 => sband overP overQ overH)
            (fun _ : Fin 1 => sband overP (fun p => -overQ p) fun p => -overH p)) =
        chartMap '' (crossingTangle ∩ slantStrip) :=
  isMarkedLinkParam_pair isStripBand_over isStripBand_over.neg
    (image_sband mem_overSet_inter_strip_iff) (image_sband mem_underSet_inter_strip_iff)
    disjoint_overSet_underSet

/-- The image of the part of the standard crossing in the strip is a link of the half-plane
with the four marked points: two bands with ends which cross once. -/
theorem isMarkedLink_crossingTangle :
    IsMarkedLink (𝓡∂ 2) markedCross (chartMap '' (crossingTangle ∩ slantStrip)) :=
  ⟨_, _, _, _, isMarkedLinkParam_crossing.1, isMarkedLinkParam_crossing.2.symm⟩

/-- The image of the part of the `0`-smoothing in the strip is a link of the half-plane with the
four marked points. -/
theorem isMarkedLink_zeroSmoothing :
    IsMarkedLink (𝓡∂ 2) markedCross (chartMap '' (zeroSmoothing ∩ slantStrip)) := by
  have h := isMarkedLinkParam_pair (isStripBand_zero abs_one)
    (isStripBand_zero (by rw [abs_neg, abs_one] : |(-1 : ℝ)| = 1))
    (image_sband (mem_zeroPiece_inter_strip_iff abs_one))
    (image_sband (mem_zeroPiece_inter_strip_iff (by rw [abs_neg, abs_one] : |(-1 : ℝ)| = 1)))
    disjoint_zeroPiece
  rw [← zeroSmoothing_eq] at h
  exact ⟨_, _, _, _, h.1, h.2.symm⟩

/-- The image of the part of the `∞`-smoothing in the strip is a link of the half-plane with the
four marked points. -/
theorem isMarkedLink_inftySmoothing :
    IsMarkedLink (𝓡∂ 2) markedCross (chartMap '' (inftySmoothing ∩ slantStrip)) := by
  have h := isMarkedLinkParam_pair (isStripBand_infty abs_one)
    (isStripBand_infty (by rw [abs_neg, abs_one] : |(-1 : ℝ)| = 1))
    (image_sband (mem_inftyPiece_inter_strip_iff abs_one))
    (image_sband (mem_inftyPiece_inter_strip_iff (by rw [abs_neg, abs_one] : |(-1 : ℝ)| = 1)))
    disjoint_inftyPiece
  rw [← inftySmoothing_eq] at h
  exact ⟨_, _, _, _, h.1, h.2.symm⟩

/-- The parameter along a band of the crossing at which it passes the point `t` of the
coordinate ball. -/
theorem along_crossParam {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    0 ≤ (4 * Real.pi - 1 / 4) / alongLen + 1 / alongLen * t ∧
      (4 * Real.pi - 1 / 4) / alongLen + 1 / alongLen * t ≤ 1 ∧
      ∀ s, along ((4 * Real.pi - 1 / 4) / alongLen + 1 / alongLen * t, s) = t := by
  have hpi := Real.pi_gt_three
  have hL := alongLen_pos
  have e : (4 * Real.pi - 1 / 4) / alongLen + 1 / alongLen * t =
      (4 * Real.pi - 1 / 4 + t) / alongLen := by
    ring
  have h1 : 1 / 3 ≤ (4 * Real.pi - 1 / 4 + t) / alongLen := by
    rw [le_div_iff₀ hL]
    unfold alongLen
    linarith [ht.1]
  have h2 : (4 * Real.pi - 1 / 4 + t) / alongLen ≤ 2 / 3 := by
    rw [div_le_iff₀ hL]
    unfold alongLen
    linarith [ht.2]
  rw [e]
  refine ⟨by linarith, by linarith, fun s => ?_⟩
  rw [along_mid h1 h2, mul_div_cancel₀ _ hL.ne']
  ring

/-- The crossing of two arcs of the half-plane with the four marked points and its two
smoothings form a skein triple: the two bands which cross inside the coordinate ball are bands
with ends. -/
theorem isSkeinTriple_crossing {Lp L0 Li : MarkedLink (𝓡∂ 2) markedCross}
    (hp : Lp.1 = chartMap '' (crossingTangle ∩ slantStrip))
    (h0 : L0.1 = chartMap '' (zeroSmoothing ∩ slantStrip))
    (hi : Li.1 = chartMap '' (inftySmoothing ∩ slantStrip)) :
    MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li := by
  refine ⟨crossBall, isOrientedBall_crossBall,
    ⟨_, _, _, _, isMarkedLinkParam_crossing.1, hp.trans isMarkedLinkParam_crossing.2.symm,
      Or.inr ?_, Or.inr ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Fin.castAdd 1 0, (4 * Real.pi - 1 / 4) / alongLen, 1 / alongLen, 1,
      (one_div_pos.2 alongLen_pos).ne', abs_one, fun t ht s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := along_crossParam ht
    refine ⟨h1, h2, ?_⟩
    rw [Fin.append_left, crossBall_eq_chartMap (overStrip_mem_standardBall ⟨ht, hs⟩)]
    simp only [sband, overP, overQ, overH, h3, chartMap, overStrip_apply_zero,
      overStrip_apply_one, overStrip_apply_two, one_mul]
  · refine ⟨Fin.natAdd 1 0, (4 * Real.pi - 1 / 4) / alongLen, 1 / alongLen, 1,
      (one_div_pos.2 alongLen_pos).ne', abs_one, fun t ht s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := along_crossParam ht
    refine ⟨h1, h2, ?_⟩
    rw [Fin.append_right, crossBall_eq_chartMap (underStrip_mem_standardBall ⟨ht, hs⟩)]
    simp only [sband, overP, overQ, overH, h3, chartMap, underStrip_apply_zero,
      underStrip_apply_one, underStrip_apply_two, one_mul]
    rw [neg_sub, add_comm]
  · rw [hp]
    exact image_inter_image_crossBall _
  · rw [h0]
    exact image_inter_image_crossBall _
  · rw [hi]
    exact image_inter_image_crossBall _
  · rw [hp, h0, image_diff_image_crossBall, image_diff_image_crossBall,
      crossingTangle_diff_standardBall, zeroSmoothing_diff_standardBall]
  · rw [hp, hi, image_diff_image_crossBall, image_diff_image_crossBall,
      crossingTangle_diff_standardBall, inftySmoothing_diff_standardBall]

/-! ### The points of the links in coordinates -/

/-- The image under the strip chart of the part of a subset of `ℝ³` in the strip, in the
coordinates of the half-plane. -/
theorem mem_image_chartMap_iff {T : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanHalfSpace 2 × ℝ} :
    q ∈ chartMap '' (T ∩ slantStrip) ↔ ∃ p ∈ T, |p 1 - p 0| ≤ 4 * Real.pi ∧ q.2 = p 2 ∧
      q.1.val 0 = Real.exp ((p 0 + p 1) / 8) * Real.cos ((p 1 - p 0) / 8) ∧
      q.1.val 1 = Real.exp ((p 0 + p 1) / 8) * Real.sin ((p 1 - p 0) / 8) := by
  constructor
  · rintro ⟨p, ⟨hT, hs⟩, rfl⟩
    refine ⟨p, hT, hs, rfl, ?_, ?_⟩
    · show (pt (stripX (p 0 + p 1) (p 1 - p 0)) (stripY (p 0 + p 1) (p 1 - p 0))).val 0 = _
      rw [pt_val_zero, max_eq_left (stripX_nonneg hs)]
      rfl
    · show (pt (stripX (p 0 + p 1) (p 1 - p 0)) (stripY (p 0 + p 1) (p 1 - p 0))).val 1 = _
      rw [pt_val_one]
      rfl
  · rintro ⟨p, hT, hs, h2, h0, h1⟩
    refine ⟨p, ⟨hT, hs⟩, Prod.ext ?_ h2.symm⟩
    apply EuclideanHalfSpace.ext
    show (pt (stripX (p 0 + p 1) (p 1 - p 0)) (stripY (p 0 + p 1) (p 1 - p 0))).val = q.1.val
    rw [pt_val, max_eq_left (stripX_nonneg hs)]
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm

/-- For a sign `σ` the point `stripPt (δ * (4 π)) (σ * (4 π)) z` lies at the height `z` over the
point `(0, σ * exp (δ * π / 2))` of the boundary line. -/
theorem stripPt_corner {δ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : ℝ) :
    stripPt (δ * (4 * Real.pi)) (σ * (4 * Real.pi)) z =
      (pt 0 (σ * Real.exp (δ * (Real.pi / 2))), z) := by
  have hx : stripX (δ * (4 * Real.pi)) (σ * (4 * Real.pi)) = 0 := by
    rw [stripX, cos_eq_zero_of_abs_eq, mul_zero]
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos (by positivity)]
    · rw [neg_one_mul, abs_neg, abs_of_pos (by positivity)]
  have hy : stripY (δ * (4 * Real.pi)) (σ * (4 * Real.pi)) =
      σ * Real.exp (δ * (Real.pi / 2)) := by
    rw [stripY, show δ * (4 * Real.pi) / 8 = δ * (Real.pi / 2) by ring]
    rcases hσ with rfl | rfl
    · rw [show 1 * (4 * Real.pi) / 8 = Real.pi / 2 by ring, Real.sin_pi_div_two]
      ring
    · rw [show -1 * (4 * Real.pi) / 8 = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two]
      ring
  rw [stripPt, hx, hy]

/-- Every picture which contains the four straight pieces outside the standard ball has a
point, at height `0`, over each of the four marked points. -/
theorem mem_image_chartMap_of_mem_markedCross {b : EuclideanHalfSpace 2} (hb : b ∈ markedCross)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : outerStubs ⊆ T) :
    (b, (0 : ℝ)) ∈ chartMap '' (T ∩ slantStrip) := by
  have hpi := Real.pi_gt_three
  have key : ∀ δ σ : ℝ, (δ = 1 ∨ δ = -1) → (σ = 1 ∨ σ = -1) →
      (pt 0 (σ * Real.exp (δ * (Real.pi / 2))), (0 : ℝ)) ∈ chartMap '' (T ∩ slantStrip) := by
    intro δ σ hδ hσ
    refine ⟨!₂[(δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2,
      (δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2, 0], ⟨hT ⟨rfl, ?_⟩, ?_⟩, ?_⟩
    · show (3 < |(δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2| ∧
          |(δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2| ≤ 1 / 4) ∨
        (3 < |(δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2| ∧
          |(δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2| ≤ 1 / 4)
      rcases hδ with rfl | rfl <;> rcases hσ with rfl | rfl
      · right
        rw [show (1 * (4 * Real.pi) + 1 * (4 * Real.pi)) / 2 = 4 * Real.pi by ring,
          show (1 * (4 * Real.pi) - 1 * (4 * Real.pi)) / 2 = 0 by ring, abs_zero,
          abs_of_pos (by positivity)]
        exact ⟨by linarith, by norm_num⟩
      · left
        rw [show (1 * (4 * Real.pi) - -1 * (4 * Real.pi)) / 2 = 4 * Real.pi by ring,
          show (1 * (4 * Real.pi) + -1 * (4 * Real.pi)) / 2 = 0 by ring, abs_zero,
          abs_of_pos (by positivity)]
        exact ⟨by linarith, by norm_num⟩
      · left
        rw [show (-1 * (4 * Real.pi) - 1 * (4 * Real.pi)) / 2 = -(4 * Real.pi) by ring,
          show (-1 * (4 * Real.pi) + 1 * (4 * Real.pi)) / 2 = 0 by ring, abs_zero, abs_neg,
          abs_of_pos (by positivity)]
        exact ⟨by linarith, by norm_num⟩
      · right
        rw [show (-1 * (4 * Real.pi) + -1 * (4 * Real.pi)) / 2 = -(4 * Real.pi) by ring,
          show (-1 * (4 * Real.pi) - -1 * (4 * Real.pi)) / 2 = 0 by ring, abs_zero, abs_neg,
          abs_of_pos (by positivity)]
        exact ⟨by linarith, by norm_num⟩
    · show |(δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2 -
        (δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2| ≤ 4 * Real.pi
      rw [show (δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2 -
        (δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2 = σ * (4 * Real.pi) by ring]
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos (by positivity)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by positivity)]
    · rw [← stripPt_corner hσ]
      show stripPt ((δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2 +
        (δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2)
        ((δ * (4 * Real.pi) + σ * (4 * Real.pi)) / 2 -
          (δ * (4 * Real.pi) - σ * (4 * Real.pi)) / 2) 0 = _
      congr 1 <;> ring
  obtain ⟨h0, h1⟩ := hb
  have hbe : b = pt 0 (b.val 1) := by
    apply EuclideanHalfSpace.ext
    rw [pt_val, max_self]
    ext i
    fin_cases i
    · exact h0
    · rfl
  rw [hbe]
  rcases h1 with h1 | h1
  · rcases abs_cases (b.val 1) with ⟨h, -⟩ | ⟨h, -⟩
    · have e : b.val 1 = 1 * Real.exp (1 * (Real.pi / 2)) := by rw [one_mul, one_mul, ← h1, h]
      rw [e]
      exact key 1 1 (Or.inl rfl) (Or.inl rfl)
    · have e : b.val 1 = -1 * Real.exp (1 * (Real.pi / 2)) := by
        rw [one_mul, neg_one_mul, ← h1, h, neg_neg]
      rw [e]
      exact key 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · rcases abs_cases (b.val 1) with ⟨h, -⟩ | ⟨h, -⟩
    · have e : b.val 1 = 1 * Real.exp (-1 * (Real.pi / 2)) := by
        rw [one_mul, neg_one_mul, ← h1, h]
      rw [e]
      exact key (-1) 1 (Or.inr rfl) (Or.inl rfl)
    · have e : b.val 1 = -1 * Real.exp (-1 * (Real.pi / 2)) := by
        rw [neg_one_mul, neg_one_mul, ← h1, h, neg_neg]
      rw [e]
      exact key (-1) (-1) (Or.inr rfl) (Or.inr rfl)

/-- The four straight pieces `outerStubs` lie in the standard crossing. -/
theorem outerStubs_subset_crossingTangle : outerStubs ⊆ crossingTangle := by
  rw [← crossingTangle_diff_standardBall]
  exact sdiff_subset

/-- The four straight pieces `outerStubs` lie in the `0`-smoothing. -/
theorem outerStubs_subset_zeroSmoothing : outerStubs ⊆ zeroSmoothing := by
  rw [← zeroSmoothing_diff_standardBall]
  exact sdiff_subset

/-- The four straight pieces `outerStubs` lie in the `∞`-smoothing. -/
theorem outerStubs_subset_inftySmoothing : outerStubs ⊆ inftySmoothing := by
  rw [← inftySmoothing_diff_standardBall]
  exact sdiff_subset

end Skein.MarkedCrossing
