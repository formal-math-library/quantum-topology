/-
The plane map of the plumbing, with its heights, separates the points of the band and the strip
up to the integer lattice.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingPlane
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSeparation

/-!
# The plane map of the plumbing is injective up to the lattice and the heights

The map `Skein.TwicePuncturedDisc.Plumbing.planeMap` immerses the union of the horizontal band
and the vertical strip in the plane.  Its only double points lie over the crossing of the
figure-eight curve, where the two sheets of the band have the heights `1` and `0`.  This file
proves the resulting statement: two points of the band or the strip with the same image, whose
heights `planeHeight` agree after changes by values of `level`, differ by a vector of the integer
lattice.  This is the separation condition of
`Skein.TwicePuncturedDisc.IsPlumbingData.of_comp`.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.sub_mem_lattice_of_planeMap_eq`: the separation condition
  on the union of the band and the strip.
-/

open Real

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The coordinates of the band and of the strip -/

/-- A real number at distance at least `1/4` from the nearest half-integer is at distance at most
`1/4` from the nearest integer. -/
theorem abs_offInt_le_of_le_abs_offHalf {x : ℝ} (h : 1 / 4 ≤ |offHalf x|) : |offInt x| ≤ 1 / 4 := by
  obtain ⟨k, hk⟩ := exists_eq_offHalf_add x
  have h2 := abs_le.1 (abs_offHalf_le x)
  rcases le_abs'.1 h with h1 | h1
  · have h3 : |x - (k : ℝ)| < 1 / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [offInt_of_abs_lt h3, abs_le]
    constructor <;> linarith
  · have h3 : |x - ((k + 1 : ℤ) : ℝ)| < 1 / 2 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    rw [offInt_of_abs_lt h3, abs_le]
    push_cast
    constructor <;> linarith

/-- On the band, the transverse coordinate in the cylinder differs from the sine of the angle by
less than `1/40 sin (π/4)`. -/
theorem abs_bandMu_sub_lt {q : ℝ × ℝ} (hq : q ∈ band) :
    |1 / 40 * sin (π * offHalf q.2)| < 1 / 40 * sin (π / 4) := by
  have hπ := pi_pos
  have h1 := abs_lt.1 (mem_band.1 hq)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  rw [abs_lt]
  constructor
  · rw [← sin_neg]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)

/-- On the strip the base angle lies between `0` and `π/2`. -/
theorem stripBase_pos_le {q : ℝ × ℝ} (hq : q ∈ strip) : 0 < stripBase q ∧ stripBase q ≤ π / 2 := by
  have h1 := abs_lt.1 (mem_strip.1 hq)
  have hπ := pi_gt_three
  have hπ' := pi_lt_four
  rw [stripBase]
  constructor <;> nlinarith

/-- On the strip off the band, the angle is at most the base angle in absolute value, and the
transverse coordinate in the cylinder exceeds the sine of the base angle by at least
`1/40 sin (π/4)`. -/
theorem strip_off_band {q : ℝ × ℝ} (hq : q ∈ strip) (hb : q ∉ band) :
    |stripAngle q| ≤ stripBase q ∧ sin (stripBase q) + 1 / 40 * sin (π / 4) ≤ stripMu q := by
  have hπ := pi_pos
  have hA := stripBase_pos_le hq
  have hw := abs_le.1 (abs_offInt_le_of_le_abs_offHalf (not_lt.1 (mt mem_band.2 hb)))
  constructor
  · rw [stripAngle, abs_neg, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (abs_turn_le_one _)
  · have h2 : cos (π / 4) ≤ cos |π * offInt q.2| := by
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_le]
      constructor <;> nlinarith
    rw [cos_abs, cos_pi_div_four] at h2
    rw [stripMu, sin_pi_div_four]
    linarith

/-- The transverse coordinate of the strip in terms of the level `offInt v + 1`, which runs from
`1/2` to `3/2` along the strip. -/
theorem stripMu_eq (q : ℝ × ℝ) :
    stripMu q = sin (stripBase q) - 1 / 40 * cos (π * (offInt q.2 + 1)) := by
  rw [stripMu, mul_add, mul_one, cos_add_pi]
  ring

/-- The angle of the strip in terms of the level `offInt v + 1`. -/
theorem stripAngle_eq (q : ℝ × ℝ) :
    stripAngle q = stripBase q * turn (sin (π * (offInt q.2 + 1))) := by
  rw [stripAngle, mul_add, mul_one, sin_add_pi, turn_neg]
  ring

/-! ### The separation condition -/

/-- The two coordinates of the plane map at two points with the same image. -/
theorem fold_eq_of_planeMap_eq {μ ϑ μ' ϑ' : ℝ}
    (h : (!₂[foldX μ ϑ, foldY μ ϑ] : EuclideanSpace ℝ (Fin 2)) = !₂[foldX μ' ϑ', foldY μ' ϑ']) :
    (μ' = μ ∧ sin ϑ' = sin ϑ ∧ cos ϑ' = cos ϑ) ∨ (μ' = -μ ∧ sin ϑ' = sin ϑ ∧ cos ϑ' = -cos ϑ) := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact fold_eq_fold h0 h1

/-- **The plane map separates the points of the band and the strip up to the lattice and the
heights**: two points of the union of the band and the strip with the same image under the plane
map, whose heights agree after changes by values of `level`, differ by a vector of the integer
lattice. -/
theorem sub_mem_lattice_of_planeMap_eq {q q' : ℝ × ℝ} (t t' : ℝ) (hq : q ∈ band ∪ strip)
    (hq' : q' ∈ band ∪ strip) (hF : planeMap q = planeMap q')
    (hg : planeHeight q + level t = planeHeight q' + level t') :
    q - q' ∈ Skein.Punctured.lattice := by
  have hπ := pi_pos
  rw [Skein.Punctured.Cover.mem_lattice_iff_exists]
  by_cases hb : q ∈ band <;> by_cases hb' : q' ∈ band
  · -- two points of the band
    rw [planeMap_of_mem_band hb, planeMap_of_mem_band hb'] at hF
    rw [planeHeight_of_mem_band hb, planeHeight_of_mem_band hb'] at hg
    rcases band_band (abs_bandMu_sub_lt hb) (abs_bandMu_sub_lt hb') (fold_eq_of_planeMap_eq hF)
      with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · -- the same point of the cylinder
      have hν : offHalf q'.2 = offHalf q.2 := by
        have h4 : sin (π * offHalf q'.2) = sin (π * offHalf q.2) := by linarith
        have h5 := abs_lt.1 (mem_band.1 hb)
        have h6 := abs_lt.1 (mem_band.1 hb')
        have h7 := injOn_sin
          (⟨by nlinarith, by nlinarith⟩ : π * offHalf q'.2 ∈ Set.Icc (-(π / 2)) (π / 2))
          (⟨by nlinarith, by nlinarith⟩ : π * offHalf q.2 ∈ Set.Icc (-(π / 2)) (π / 2)) h4
        exact mul_left_cancel₀ hπ.ne' h7
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h3 h2)
      obtain ⟨n, hn⟩ := exists_eq_offHalf_add q.2
      obtain ⟨n', hn'⟩ := exists_eq_offHalf_add q'.2
      refine ⟨-k, n - n', ?_, ?_⟩
      · simp only [bandAngle, hν] at hk
        have h8 : 2 * π * (q'.1 - q.1 - k) = 0 := by linarith
        have h9 := (mul_eq_zero.1 h8).resolve_left (by positivity)
        simp only [Prod.fst_sub]
        push_cast
        linarith
      · simp only [Prod.snd_sub]
        push_cast
        linarith
    · -- a double point: the heights differ by one
      exfalso
      have hs : |sin (bandAngle q)| < 1 / 40 := by
        refine h1.trans_le ?_
        have h4 := sin_le_one (π / 4)
        linarith
      have hc := le_abs_cos hs
      have hl := abs_lt.1 (abs_level_lt t)
      have hl' := abs_lt.1 (abs_level_lt t')
      rcases le_abs'.1 hc with hc | hc
      · rw [lift_of_cos_le (by linarith), lift_of_le_cos (by linarith)] at hg
        linarith
      · rw [lift_of_le_cos hc, lift_of_cos_le (by linarith)] at hg
        linarith
  · -- a point of the band and a point of the strip off the band
    exfalso
    have hs' : q' ∈ strip := hq'.resolve_left hb'
    rw [planeMap_of_mem_band hb, planeMap_of_notMem_band hb'] at hF
    obtain ⟨hθ, hμ⟩ := strip_off_band hs' hb'
    refine band_bridge (μ := bandMu q) (θ := bandAngle q) ?_ (stripBase_pos_le hs').2 hθ hμ
      (fold_eq_of_planeMap_eq hF)
    simpa [bandMu] using abs_bandMu_sub_lt hb
  · exfalso
    have hs : q ∈ strip := hq.resolve_left hb
    rw [planeMap_of_notMem_band hb, planeMap_of_mem_band hb'] at hF
    obtain ⟨hθ, hμ⟩ := strip_off_band hs hb
    refine band_bridge (μ := bandMu q') (θ := bandAngle q') ?_ (stripBase_pos_le hs).2 hθ hμ
      (fold_eq_of_planeMap_eq hF.symm)
    simpa [bandMu] using abs_bandMu_sub_lt hb'
  · -- two points of the strip off the band
    have hs : q ∈ strip := hq.resolve_left hb
    have hs' : q' ∈ strip := hq'.resolve_left hb'
    rw [planeMap_of_notMem_band hb, planeMap_of_notMem_band hb', stripMu_eq q, stripMu_eq q',
      stripAngle_eq q, stripAngle_eq q'] at hF
    have hw := abs_le.1 (abs_offInt_le_of_le_abs_offHalf (not_lt.1 (mt mem_band.2 hb)))
    have hw' := abs_le.1 (abs_offInt_le_of_le_abs_offHalf (not_lt.1 (mt mem_band.2 hb')))
    have hA := stripBase_pos_le hs
    have hA' := stripBase_pos_le hs'
    obtain ⟨h1, h2⟩ := bridge_bridge monotone_turn turn_zero (fun x hx => turn_pos_iff.2 hx)
      (fun x hx => by
        have h3 := turn_pos_iff.2 (by linarith : 0 < -x)
        rw [turn_neg] at h3
        linarith)
      abs_turn_le_one hA.1 hA.2 hA'.1 hA'.2 (by linarith) (by linarith) (by linarith)
      (by linarith) (fold_eq_of_planeMap_eq hF)
    obtain ⟨m, hm⟩ := exists_eq_offHalf_add q.1
    obtain ⟨m', hm'⟩ := exists_eq_offHalf_add q'.1
    obtain ⟨n, hn⟩ := exists_eq_offInt_add q.2
    obtain ⟨n', hn'⟩ := exists_eq_offInt_add q'.2
    refine ⟨m - m', n - n', ?_, ?_⟩
    · simp only [stripBase] at h1
      have h3 : 2 * π * (offHalf q'.1 - offHalf q.1) = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
      simp only [Prod.fst_sub]
      push_cast
      linarith
    · simp only [Prod.snd_sub]
      push_cast
      linarith

end Skein.TwicePuncturedDisc.Plumbing
