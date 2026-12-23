import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.TwoBordism
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.CurveFraming
import Canon.Lemmas.CobordismLow.Submanifold
import Canon.Lemmas.CobordismLow.TwistedCylinder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The birth of a framed circle

A disk that opens upwards into the cylinder over the circle is a framed 2-bordism from the empty
1-bordism to the circle, framed by the constant vectors of its plane in the height and the
rotation. It is a cell that changes the topology of the bordisms it joins.

The disk is parametrised by the plane: a point `x` goes to height `|x|²`, and to time and
position `2 + φ x₀` and `φ x₁`, with `φ` equal to `1` near the centre and to `1 / |x|` far out.

## Main definitions

* `CobordismLow.FramedCap.rim`: the circle with the framing that bounds a disk.
* `CobordismLow.FramedCap.cell`: the disk, as a 2-bordism from the empty bordism to the rim.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.FramedCap

open TwistedCylinder (cylinderSet rotation circle)

/-- The step between squared radii one half and one. -/
def step (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 1)

/-- The square of the inverse of the factor of the positions: one near the centre, the squared
radius from radius one on. -/
def spread (r : ℝ) : ℝ := 1 + step r * (r - 1)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The spread is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  contDiff_const.add (contDiff_step.mul (contDiff_id.sub contDiff_const))

/-- Up to squared radius one half there is no step. -/
theorem step_of_le {r : ℝ} (h : r ≤ 1 / 2) : step r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From squared radius one on the step is complete. -/
theorem step_of_ge {r : ℝ} (h : 1 ≤ r) : step r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step lies between zero and one. -/
theorem step_mem (r : ℝ) : 0 ≤ step r ∧ step r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The spread is positive. -/
theorem spread_pos (r : ℝ) : 0 < spread r := by
  obtain ⟨h0, h1⟩ := step_mem r
  rcases le_or_gt r (1 / 2) with h | h
  · simp [spread, step_of_le h]
  · unfold spread
    nlinarith

/-- The spread is at least the squared radius. -/
theorem le_spread (r : ℝ) : r ≤ spread r := by
  obtain ⟨h0, h1⟩ := step_mem r
  rcases le_or_gt 1 r with h' | h'
  · simp [spread, step_of_ge h']
  · unfold spread
    nlinarith

/-- The squared radius of a parameter. -/
def sq2 (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The squared radius is smooth. -/
theorem contDiff_sq2 : ContDiff ℝ ∞ sq2 :=
  ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)

/-- The factor of the positions at a squared radius. -/
def shrink (r : ℝ) : ℝ := (Real.sqrt (spread r))⁻¹

/-- The factor of the positions is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  (contDiff_spread.sqrt fun r ↦ (spread_pos r).ne').inv fun r ↦ (Real.sqrt_pos.2 (spread_pos r)).ne'

/-- The parametrisation of the disk. -/
def param (x : Fin 2 → ℝ) : SurfaceSpace :=
  (sq2 x, (2 + x 0 * shrink (sq2 x), (x 1 * shrink (sq2 x)) • axis 0))

/-- The parametrisation is smooth. -/
theorem contDiff_param : ContDiff ℝ ∞ param :=
  contDiff_sq2.prodMk ((contDiff_const.add
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_shrink.comp contDiff_sq2))).prodMk
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).mul (contDiff_shrink.comp contDiff_sq2)).smul
        contDiff_const))

/-- The left inverse of the parametrisation. -/
def coord (q : SurfaceSpace) : Fin 2 → ℝ :=
  ![(q.2.1 - 2) * Real.sqrt (spread q.1), axisCoord 0 q.2.2 * Real.sqrt (spread q.1)]

/-- The left inverse is smooth. -/
theorem contDiff_coord : ContDiff ℝ ∞ coord := by
  have h : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ Real.sqrt (spread q.1) :=
    (contDiff_spread.comp contDiff_fst).sqrt fun q ↦ (spread_pos _).ne'
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  · exact ((contDiff_fst.comp contDiff_snd).sub contDiff_const).mul h
  · exact ((axisCoord 0).contDiff.comp (contDiff_snd.comp contDiff_snd)).mul h

/-- The left inverse undoes the parametrisation. -/
theorem coord_param (x : Fin 2 → ℝ) : coord (param x) = x := by
  have h : Real.sqrt (spread (sq2 x)) ≠ 0 := (Real.sqrt_pos.2 (spread_pos _)).ne'
  funext i
  fin_cases i <;> simp [coord, param, shrink] <;> field_simp

/-- The points of the disk. -/
def diskSet : Set SurfaceSpace := range param

/-- The global chart of the disk. -/
def chart : SubmanifoldChart 2 diskSet where
  domain := univ
  source := univ
  param := param
  coord := coord
  isOpen_domain := isOpen_univ
  isOpen_source := isOpen_univ
  contDiffOn_param := contDiff_param.contDiffOn
  contDiffOn_coord := contDiff_coord.contDiffOn
  param_mem x _ := ⟨mem_range_self x, trivial⟩
  coord_mem _ _ := trivial
  coord_param x _ := coord_param x
  param_coord := by
    rintro _ ⟨⟨x, rfl⟩, -⟩
    rw [coord_param]

/-- The two parameter vectors of the framing at a parameter `x`: the standard basis bent, far
out, to the rotated frame of height and rotation. -/
def field (x : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ := fun i j ↦
  (if i = j then Real.sqrt (spread (sq2 x)) else 0) +
    step (sq2 x) * (1 / (2 * spread (sq2 x)) - 1) / Real.sqrt (spread (sq2 x)) * (x i * x j)

/-- The parameter vectors are smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ field := by
  have hs : ContDiff ℝ ∞ fun x ↦ spread (sq2 x) := contDiff_spread.comp contDiff_sq2
  have hr : ContDiff ℝ ∞ fun x ↦ Real.sqrt (spread (sq2 x)) :=
    hs.sqrt fun x ↦ (spread_pos _).ne'
  have hν := ((contDiff_step.comp contDiff_sq2).mul
    (((contDiff_const (c := (1 : ℝ))).div (contDiff_const (c := (2 : ℝ)).mul hs)
      fun x ↦ mul_ne_zero two_ne_zero (spread_pos _).ne').sub (contDiff_const (c := (1 : ℝ))))).div
    hr fun x ↦ (Real.sqrt_pos.2 (spread_pos _)).ne'
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  refine ContDiff.add ?_ (hν.mul ((contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ j)))
  split_ifs
  · exact hr
  · exact contDiff_const

/-- The parameter vectors are independent. -/
theorem linearIndependent_field (x : Fin 2 → ℝ) : LinearIndependent ℝ (field x) := by
  set r := sq2 x with hr
  set w := Real.sqrt (spread r) with hw
  have hwpos : 0 < w := Real.sqrt_pos.2 (spread_pos r)
  set ν := step r * (1 / (2 * spread r) - 1) / w with hν
  have hpos : 0 < w + ν * r := by
    have h : w + ν * r = (1 - step r + step r * r / (2 * spread r)) / w := by
      have hsq : w * w = 1 + step r * (r - 1) := Real.mul_self_sqrt (spread_pos r).le
      rw [hν]
      field_simp [(spread_pos r).ne']
      linear_combination 2 * spread r * hsq
    rw [h]
    refine div_pos ?_ hwpos
    obtain ⟨h0, h1⟩ := step_mem r
    rcases h1.lt_or_eq with h | h
    · have : 0 ≤ step r * r / (2 * spread r) :=
        div_nonneg (mul_nonneg h0 (by rw [hr, sq2]; positivity)) (by linarith [spread_pos r])
      linarith
    · have hr2 : 1 / 2 < r := by
        by_contra hc
        rw [step_of_le (not_lt.1 hc)] at h
        norm_num at h
      have := spread_pos r
      rw [h]
      simp only [sub_self, zero_add, one_mul]
      positivity
  refine Fintype.linearIndependent_iff.2 fun g h ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, g 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, g 1 = b := ⟨_, rfl⟩
  rw [Fin.forall_fin_two, ha, hb]
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [field, Fin.sum_univ_two, ha, hb, ← hr, ← hw] at h0 h1
  have hdet : w * (w + ν * r) ≠ 0 := (mul_pos hwpos hpos).ne'
  constructor
  · refine (mul_eq_zero.1 (?_ : a * (w * (w + ν * r)) = 0)).resolve_right hdet
    rw [hr, sq2]
    linear_combination (w + ν * x 1 ^ 2) * h0 - ν * x 0 * x 1 * h1
  · refine (mul_eq_zero.1 (?_ : b * (w * (w + ν * r)) = 0)).resolve_right hdet
    rw [hr, sq2]
    linear_combination (w + ν * x 0 ^ 2) * h1 - ν * x 0 * x 1 * h0

/-- The framed disk. -/
def surface : FramedSurface where
  carrier := diskSet
  frame := diskSet.indicator fun q i ↦ fderiv ℝ param (coord q) (field (coord q) i)
  isSubmanifold _ _ := ⟨chart, trivial⟩
  contDiffOn_frame := by
    refine (contDiff_pi.2 fun i ↦ ?_).contDiffOn.congr fun q hq ↦ indicator_of_mem hq _
    exact ((contDiff_param.fderiv_right (m := ∞) (by simp)).comp contDiff_coord).clm_apply
      ((contDiff_pi.1 contDiff_field i).comp contDiff_coord)
  isTangentFrame q hq := by
    rw [indicator_of_mem hq]
    exact chart.isTangentFrame_fderiv_param ⟨hq, trivial⟩ (linearIndependent_field _)
  frame_eq_zero _ hq := indicator_of_notMem hq _

/-- The array that turns the coordinate frame of the cylinder once around the circle. -/
def rimMatrix (x : ℝ × Ambient) : Fin 2 → Fin 2 → ℝ :=
  ![![x.1 - 2, -axisCoord 0 x.2], ![axisCoord 0 x.2, x.1 - 2]]

/-- The turning array is smooth. -/
theorem contDiff_rimMatrix : ContDiff ℝ ∞ rimMatrix := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [contDiff_fst.sub contDiff_const, ((axisCoord 0).contDiff.comp contDiff_snd).neg,
    (axisCoord 0).contDiff.comp contDiff_snd, contDiff_fst.sub contDiff_const]

/-- The circle with the framing that turns once along it and so bounds a disk. -/
def rim : FramedBordism FramedPoints.empty FramedPoints.empty :=
  circle.reframe rimMatrix contDiff_rimMatrix.contDiffOn
    (fun x hx ↦ by
      have h : (x.1 - 2) ^ 2 + axisCoord 0 x.2 ^ 2 = 1 := hx.1
      simp only [rimMatrix, det2, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith)
    (a := 1 / 2) (b := 7 / 2) one_half_pos (show (7 / 2 : ℝ) < 4 by norm_num)
    (fun x hx h ↦ absurd (TwistedCylinder.time_mem_Icc hx).1 (by simp only; linarith))
    (fun x hx h ↦ absurd (TwistedCylinder.time_mem_Icc hx).2 (by simp only; linarith))

/-- The framing of the rim on its cylinder. -/
theorem frame_rim {q : SurfaceSpace} (hq : q ∈ cylinderSet) :
    rim.toSurface.frame q =
      ![(q.2.1 - 2) • ((1 : ℝ), (0 : ℝ × Ambient)) + -axisCoord 0 q.2.2 • rotation q,
        axisCoord 0 q.2.2 • ((1 : ℝ), (0 : ℝ × Ambient)) + (q.2.1 - 2) • rotation q] := by
  show recombine (rimMatrix q.2) (cylinderSet.indicator (TwistedCylinder.turnedFrame 0) q) = _
  rw [indicator_of_mem hq]
  funext i
  fin_cases i <;> simp [recombine, rimMatrix, TwistedCylinder.turnedFrame, Fin.sum_univ_two]

/-- A point of the disk has nonnegative height. -/
theorem height_nonneg {q : SurfaceSpace} (hq : q ∈ diskSet) : 0 ≤ q.1 := by
  obtain ⟨x, rfl⟩ := hq
  exact add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))

/-- The disk lies over the times from one to three. -/
theorem time_mem_Icc {q : SurfaceSpace} (hq : q ∈ diskSet) : q.2.1 ∈ Icc (1 : ℝ) 3 := by
  obtain ⟨x, rfl⟩ := hq
  have hw := Real.sqrt_pos.2 (spread_pos (sq2 x))
  have h : |x 0 * shrink (sq2 x)| ≤ 1 := by
    rw [shrink, abs_mul, abs_inv, abs_of_pos hw, mul_inv_le_iff₀ hw, one_mul]
    refine Real.abs_le_sqrt ((le_add_of_nonneg_right (sq_nonneg (x 1))).trans
      (le_spread (sq2 x)))
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> simp [param] <;> linarith

/-- Above height one the points of the disk are those of the cylinder. -/
theorem mem_iff {q : SurfaceSpace} (h : 1 < q.1) : q ∈ diskSet ↔ q ∈ cylinderSet := by
  constructor
  · rintro ⟨x, rfl⟩
    have h' : 1 < sq2 x := h
    have hw : spread (sq2 x) = sq2 x := by simp [spread, step_of_ge h'.le]
    refine ⟨?_, ?_⟩
    · simp only [param, add_sub_cancel_left, TwistedCylinder.axisCoord_smul_axis, shrink, hw,
        mul_pow, inv_pow]
      rw [Real.sq_sqrt (by linarith), ← add_mul]
      exact mul_inv_cancel₀ (show sq2 x ≠ 0 by linarith)
    · simp only [param, TwistedCylinder.axisCoord_smul_axis]
  · rintro ⟨h1, h2⟩
    have hw : spread q.1 = q.1 := by simp [spread, step_of_ge h.le]
    refine ⟨coord q, ?_⟩
    have hr : sq2 (coord q) = q.1 := by
      simp only [sq2, coord, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hw,
        Real.sq_sqrt (show 0 ≤ q.1 by linarith), ← add_mul, h1, one_mul]
    have hne : Real.sqrt q.1 ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    refine Prod.ext hr (Prod.ext ?_ ?_)
    · simp only [param, shrink, hr, hw]
      simp [coord, hw, hne]
    · simp only [param, shrink, hr, hw]
      simp only [coord, hw, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_inv_cancel_right₀ hne]
      exact h2.symm

/-- Above height one the disk is framed as the rim. -/
theorem frame_eq {q : SurfaceSpace} (h : 1 < q.1) (hq : q ∈ cylinderSet) :
    surface.frame q = rim.toSurface.frame q := by
  obtain ⟨x, rfl⟩ := (mem_iff h).2 hq
  have hr : 1 < sq2 x := h
  have hx : 0 < sq2 x := by linarith
  rw [frame_rim hq]
  show diskSet.indicator (fun q i ↦ fderiv ℝ param (coord q) (field (coord q) i)) (param x) = _
  rw [indicator_of_mem (show param x ∈ diskSet from mem_range_self x)]
  funext i
  rw [coord_param]
  set v := field x i
  set w := Real.sqrt (sq2 x) with hw
  have hw0 : w ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hsq : w ^ 2 = sq2 x := Real.sq_sqrt hx.le
  have hsp : ∀ y, 1 < sq2 y → spread (sq2 y) = sq2 y := fun y hy ↦ by
    simp [spread, step_of_ge hy.le]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hi : ∀ k, HasDerivAt (fun t : ℝ ↦ (x + t • v) k) (v k) 0 := hasDerivAt_pi.1 hline
  have hsq2 : HasDerivAt (fun t : ℝ ↦ sq2 (x + t • v)) (2 * (x 0 * v 0 + x 1 * v 1)) 0 := by
    refine (((hi 0).pow 2).add ((hi 1).pow 2)).congr_deriv ?_
    simp
    ring
  have hφ : HasDerivAt (fun t : ℝ ↦ shrink (sq2 (x + t • v)))
      (-(x 0 * v 0 + x 1 * v 1) / w ^ 3) 0 := by
    have hs := (hsq2.sqrt (by simpa using hx.ne')).inv (by simpa [← hw] using hw0)
    refine (hs.congr_of_eventuallyEq ?_).congr_deriv ?_
    · have : ∀ᶠ t in 𝓝 (0 : ℝ), 1 < sq2 (x + t • v) :=
        hsq2.continuousAt.eventually_const_lt (by simpa using hr)
      filter_upwards [this] with t ht
      simp [shrink, hsp _ ht]
    · simp [← hw]
      field_simp
      ring
  have hd := ((contDiff_param.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)).unique (hsq2.prodMk ((((hi 0).mul hφ).const_add 2).prodMk
      (((hi 1).mul hφ).smul_const (axis 0))))
  rw [hd]
  simp only [zero_smul, add_zero, rotation, param, shrink, hsp x hr, ← hw, add_sub_cancel_left,
    TwistedCylinder.axisCoord_smul_axis]
  have hv : ∀ k, v k = (if i = k then w else 0) + (1 / (2 * w ^ 2) - 1) / w * (x i * x k) :=
    fun k ↦ by simp [v, field, hsp x hr, ← hw, step_of_ge hr.le, hsq]
  have hS : w ^ 2 = x 0 ^ 2 + x 1 ^ 2 := hsq
  set a := 1 - 2 * w ^ 2 with ha
  fin_cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [hv, smul_smul, -neg_smul]
  · field_simp
    linear_combination -(x 0 * a) * hS
  · field_simp
    linear_combination (2 * w ^ 4 + a * x 0 ^ 2) * hS
  · congr 1
    field_simp
    linear_combination x 0 * x 1 * a * hS
  · field_simp
    linear_combination -(x 1 * a) * hS
  · field_simp
    linear_combination x 0 * x 1 * a * hS
  · congr 1
    field_simp
    linear_combination (2 * w ^ 4 + a * x 1 ^ 2) * hS

/-- The disk, as a 2-bordism from the empty bordism to the rim. -/
def cell : FramedTwoBordism (FramedBordism.id FramedPoints.empty) rim where
  toSurface := surface
  isCompact_inter K hK := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hcl : IsClosed (heightTime ⁻¹' K) := hK.isClosed.preimage continuous_heightTime
    have he : diskSet ∩ heightTime ⁻¹' K =
        param '' Metric.closedBall 0 (|R| + 1) ∩ heightTime ⁻¹' K := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ (image_subset_range _ _))
      rintro _ ⟨⟨x, rfl⟩, hxK⟩
      have hs : |sq2 x| ≤ R := (norm_fst_le (heightTime (param x))).trans
        (mem_closedBall_zero_iff.1 (hR hxK))
      have hb : ∀ k, |x k| ≤ |R| + 1 := fun k ↦ by
        have hk : x k ^ 2 ≤ sq2 x := by
          fin_cases k <;> simp [sq2, sq_nonneg]
        have hR' : |x k| ^ 2 ≤ |R| := by
          rw [sq_abs]
          exact hk.trans ((le_abs_self _).trans (hs.trans (le_abs_self R)))
        nlinarith [abs_nonneg R, sq_nonneg (|x k| - 1)]
      exact ⟨⟨x, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 hb),
        rfl⟩, hxK⟩
    show IsCompact (diskSet ∩ _)
    rw [he]
    exact ((isCompact_closedBall 0 _).image contDiff_param.continuous).inter_right hcl
  exists_bottom := ⟨0, fun q hq ↦ by
    have h : q ∉ diskSet := fun h ↦ (height_nonneg h).not_gt hq
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (FramedPoints.empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩
  exists_top := ⟨1, fun q hq ↦ by
    refine ⟨mem_iff hq, ?_⟩
    by_cases h : q ∈ cylinderSet
    · exact frame_eq hq h
    · exact (surface.frame_eq_zero q (mt (mem_iff hq).1 h)).trans
        (rim.toSurface.frame_eq_zero q h).symm⟩
  exists_left := ⟨1, one_pos, fun q hq ↦ by
    have h : q ∉ diskSet := fun h ↦ (time_mem_Icc h).1.not_gt hq
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (FramedPoints.empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩
  exists_right := ⟨3, fun q hq ↦ by
    have h : q ∉ diskSet := fun h ↦ (time_mem_Icc h).2.not_gt hq
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (FramedPoints.empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩

end CobordismLow.FramedCap
