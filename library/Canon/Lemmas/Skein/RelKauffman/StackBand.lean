/-
A straight band and bent bands between two framed points of the cylinder.
-/
import Canon.Lemmas.Skein.Relative.TransverseToBoundary
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Monotone

/-!
# A band between two framed points of the cylinder

In the cylinder `D² × I`, the set of points `p` of `ℝ³` with `p 0 ^ 2 + p 1 ^ 2 ≤ 1` and
`0 ≤ p 2 ≤ 1`, take the two framed points which are the vertical intervals of half-length `w`
about the height `c` on the lines `x = 0`, `y = 1` and `x = 0`, `y = -1` of the lateral surface,
the second the mirror image of the first in the plane `y = 0`, run through backwards.  For every
`e` the band in the plane `x = 0` whose centre line is the parabola `z = c + e (1 - y²)` joins
the two framed points, and it is a relative framed link of the cylinder when it fits between the
two lids.  For `e = 0` it runs along the chords `x = 0`, `z` constant; for `e ≠ 0` it is bent.
Near its two ends the band is run through at unit speed in the direction of the second
coordinate axis.

## Main definitions and results

* `Skein.StackBand.points c w`: the two framed points.
* `Skein.StackBand.profile`: the second coordinate along the band.
* `Skein.StackBand.band c w e`: the rectangle of the band.
* `Skein.StackBand.mem_interior_cyl_iff`, `Skein.StackBand.mem_frontier_cyl_iff`,
  `Skein.StackBand.mem_regionBoundary_cyl_iff`: the interior and the boundary of the cylinder.
* `Skein.StackBand.isFramedPoints_points`: the two intervals are framed points of the cylinder.
* `Skein.StackBand.isRelLinkParam_band`: the band is a relative framed link of the cylinder.
* `Skein.StackBand.band_of_le`, `Skein.StackBand.band_of_ge`: the band near its ends.
* `Skein.StackBand.isTransverseToBoundary_of_chords`: rectangles which leave the lateral surface
  over chords are transverse to the boundary of the cylinder.
* `Skein.StackBand.arcSet_band`, `Skein.StackBand.isDirectedRelLink_band`: the set swept out by the
  band, a relative framed link.
* `Skein.StackBand.image_upper_band`, `Skein.StackBand.image_lower_band`: the two half-size
  copies of the band; `Skein.StackBand.image_upper_union_image_lower`: the stack of the straight
  band on itself is the straight band; `Skein.StackBand.image_upper_band_inter`,
  `Skein.StackBand.image_lower_band_inter`, `Skein.StackBand.axisInterval_ne`: the traces of the
  copies on the middle plane, different for bands at different heights.
* `Skein.StackBand.exists_chord_notMem`: a bent band does not run along the chords.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace StackBand

/-! ## The cylinder -/

/-- An interior point of a set can be moved a little in every direction inside the set. -/
theorem exists_pos_add_smul_mem {S : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ interior S) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ s : ℝ, 0 < s ∧ p + s • v ∈ S := by
  have hcont : Continuous fun s : ℝ => p + s • v := by fun_prop
  have h0 : (fun s : ℝ => p + s • v) ⁻¹' interior S ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨ε / 2, by positivity, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- **The interior of the cylinder.**  A point is an interior point of the cylinder exactly if
it lies over the open unit disc, strictly between the two lids. -/
theorem mem_interior_cyl_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ interior {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ↔
      p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 2 ∧ p 2 < 1 := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨s, hs, hmem⟩ := exists_pos_add_smul_mem hp !₂[p 0, p 1, 0]
      have h := hmem.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      by_contra hge
      rw [not_lt] at hge
      nlinarith [mul_pos hs hs]
    · obtain ⟨s, hs, hmem⟩ := exists_pos_add_smul_mem hp !₂[0, 0, -1]
      have h := hmem.2.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h
      linarith
    · obtain ⟨s, hs, hmem⟩ := exists_pos_add_smul_mem hp !₂[0, 0, 1]
      have h := hmem.2.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h
      linarith
  · rintro ⟨h0, h1, h2⟩
    have c : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 2 ∧ p 2 < 1} :=
      (isOpen_lt (((c 0).pow 2).add ((c 1).pow 2)) continuous_const).and
        ((isOpen_lt continuous_const (c 2)).and (isOpen_lt (c 2) continuous_const))
    have hsub : {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 2 ∧ p 2 < 1} ⊆
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} :=
      fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
    exact interior_maximal hsub hopen ⟨h0, h1, h2⟩

/-- The cylinder is closed. -/
theorem isClosed_cyl :
    IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
  have c : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  exact (isClosed_le (((c 0).pow 2).add ((c 1).pow 2)) continuous_const).and
    ((isClosed_le continuous_const (c 2)).and (isClosed_le (c 2) continuous_const))

/-- **The frontier of the cylinder.**  A point lies on the frontier of the cylinder exactly if it
lies in the cylinder and on its lateral surface or on one of its two lids. -/
theorem mem_frontier_cyl_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ↔
      (p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∧
        (p 0 ^ 2 + p 1 ^ 2 = 1 ∨ p 2 = 0 ∨ p 2 = 1) := by
  rw [frontier, isClosed_cyl.closure_eq, mem_sdiff, mem_interior_cyl_iff]
  refine and_congr_right fun hp => ?_
  obtain ⟨h0, h1, h2⟩ := hp
  constructor
  · intro h
    by_contra hcon
    rw [not_or, not_or] at hcon
    exact h ⟨lt_of_le_of_ne h0 hcon.1, lt_of_le_of_ne h1 (Ne.symm hcon.2.1),
      lt_of_le_of_ne h2 hcon.2.2⟩
  · rintro (h | h | h) ⟨a0, a1, a2⟩ <;> linarith

/-- The boundary of the cylinder as a region of `ℝ³` is its frontier. -/
theorem mem_regionBoundary_cyl_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ↔
      (p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∧
        (p 0 ^ 2 + p 1 ^ 2 = 1 ∨ p 2 = 0 ∨ p 2 = 1) := by
  rw [← mem_frontier_cyl_iff]
  simp [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- **Rectangles which leave the lateral surface over chords.**  Let the ends of a family of smooth
rectangles lie on the lateral surface of the cylinder, strictly between the two lids and off the
plane `y = 0`, and let the rectangles leave them over the chords parallel to the second coordinate
axis, at constant speed.  Then the rectangles are transverse to the boundary of the cylinder. -/
theorem isTransverseToBoundary_of_chords {m : ℕ} {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (a j)
      (Icc 0 1 ×ˢ Icc (-1) 1))
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hend : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (s, t) 0 ^ 2 + a j (s, t) 1 ^ 2 = 1 ∧ 0 < a j (s, t) 2 ∧ a j (s, t) 2 < 1 ∧
        a j (s, t) 1 ≠ 0)
    (hs : ∀ j, ∀ s ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1,
      (a j (s, t) 0 = a j (0, t) 0 ∧ a j (s, t) 1 = (1 - r * s) * a j (0, t) 1) ∧
        a j (1 - s, t) 0 = a j (1, t) 0 ∧ a j (1 - s, t) 1 = (1 - r * s) * a j (1, t) 1) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} a := by
  have hcoord : ∀ i : Fin 3, Differentiable ℝ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hf : Differentiable ℝ fun q : EuclideanSpace ℝ (Fin 3) => -(q 0 ^ 2 + q 1 ^ 2) :=
    (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).neg
  refine .of_hasDerivWithinAt ha fun j s hs01 t ht => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hend j s hs01 t ht
  have h4' : 0 < r * a j (s, t) 1 ^ 2 := by positivity
  refine ⟨fun q => -(q 0 ^ 2 + q 1 ^ 2), (1 - 2 * s) * (2 * (r * a j (s, t) 1 ^ 2)), ?_,
    (hf _).mdifferentiableAt, fun t' ht' => ?_, ?_, ?_⟩
  · rcases hs01 with rfl | rfl <;> nlinarith
  · exact congrArg Neg.neg ((hend j s hs01 t' ht').1.trans h1.symm)
  · have hlin : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 1 - r * u) (-r) x := fun x => by
      simpa using ((hasDerivAt_id' x).const_mul r).const_sub 1
    rcases hs01 with rfl | rfl
    · have hd0 : HasDerivAt (fun u : ℝ => -(a j (0, t) 0 ^ 2 + ((1 - r * u) * a j (0, t) 1) ^ 2))
          ((1 - 2 * 0) * (2 * (r * a j (0, t) 1 ^ 2))) 0 :=
        ((((hlin 0).mul_const (a j (0, t) 1)).fun_pow 2).const_add
          (a j (0, t) 0 ^ 2)).fun_neg.congr_deriv (by norm_num; ring)
      refine hd0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd)] with u hu hud
      obtain ⟨⟨c0, c1⟩, -⟩ := hs j u ⟨hu.1, le_of_lt hud⟩ t ht
      rw [c0, c1]
    · have hd0 : HasDerivAt
          (fun u : ℝ => -(a j (1, t) 0 ^ 2 + ((1 - r * (1 - u)) * a j (1, t) 1) ^ 2))
          ((1 - 2 * 1) * (2 * (r * a j (1, t) 1 ^ 2))) 1 :=
        (((((hlin (1 - 1)).comp_const_sub 1 1).mul_const (a j (1, t) 1)).fun_pow 2).const_add
          (a j (1, t) 0 ^ 2)).fun_neg.congr_deriv (by norm_num; ring)
      refine hd0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Ioi_mem_nhds (show 1 - d < 1 by linarith))] with u hu hud
      have hud' : 1 - d < u := hud
      obtain ⟨-, c0, c1⟩ := hs j (1 - u) ⟨by linarith [hu.2], by linarith⟩ t ht
      rw [sub_sub_cancel] at c0 c1
      rw [c0, c1]
  · have hev : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 (a j (s, t)), 0 < q 2 ∧ q 2 < 1 :=
      ((hcoord 2).continuous.continuousAt.eventually_const_lt h2).and
        ((hcoord 2).continuous.continuousAt.eventually_lt_const h3)
    filter_upwards [hev] with q hq hlt hqb
    rw [h1] at hlt
    obtain ⟨-, h | h | h⟩ := (mem_regionBoundary_cyl_iff q).1 hqb
    · rw [h] at hlt
      exact hlt.false
    · exact hq.1.ne' h
    · exact hq.2.ne h

/-! ## The two framed points -/

/-- Two framed points of the cylinder: the vertical interval of half-length `w` about the height
`c` on the line `x = 0`, `y = 1`, run through upwards, and its mirror image in the plane `y = 0`
on the line `x = 0`, `y = -1`, run through downwards. -/
def points (c w : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => !₂[0, 1, c + w * t], fun t => !₂[0, -1, c - w * t]]

/-- The first of the two framed points. -/
theorem points_zero (c w t : ℝ) : points c w 0 t = !₂[0, 1, c + w * t] := rfl

/-- The second of the two framed points. -/
theorem points_one (c w t : ℝ) : points c w 1 t = !₂[0, -1, c - w * t] := rfl

/-- The framed points lie in the plane `x = 0`. -/
theorem points_apply_zero (c w : ℝ) (i : Fin 2) (t : ℝ) : points c w i t 0 = 0 := by
  fin_cases i <;> simp [points]

/-- The framed points lie on the lines `y = 1` and `y = -1`. -/
theorem points_apply_one (c w : ℝ) (i : Fin 2) (t : ℝ) :
    points c w i t 1 = if i = 0 then 1 else -1 := by
  fin_cases i <;> simp [points]

/-- The heights of the framed points. -/
theorem points_apply_two (c w : ℝ) (i : Fin 2) (t : ℝ) :
    points c w i t 2 = c + (if i = 0 then 1 else -1) * (w * t) := by
  fin_cases i <;> simp [points]
  ring

/-- The two intervals are smooth arcs. -/
theorem contDiff_points (c w : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (points c w i) := by
  rw [contDiff_piLp]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun t : ℝ => points c w i t 0
    simp only [points_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => points c w i t 1
    simp only [points_apply_one]
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => points c w i t 2
    simp only [points_apply_two]
    fun_prop

/-- **The two intervals are framed points of the cylinder**, when they lie strictly between the
two lids. -/
theorem isFramedPoints_points {c w : ℝ} (hw : 0 < w) (h0 : w < c) (h1 : c + w < 1) :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} (points c w) := by
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hσ : ∀ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) ≠ 0 := fun i => by
    split_ifs <;> norm_num
  have hσ' : ∀ i : Fin 2, |if i = 0 then (1 : ℝ) else -1| = 1 := fun i => by
    split_ifs <;> norm_num
  refine ⟨fun i => (contDiff_points c w i).contMDiff.contMDiffOn, fun i t ht h => ?_,
    fun i j t _ t' _ h => ?_, fun i t ht => ?_⟩
  · -- the velocity does not vanish: the height is a coordinate along each interval
    have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
        (q 2 - c) / ((if i = 0 then 1 else -1) * w) := by fun_prop
    have hinj := injective_mfderivWithin_of_leftInverse
      (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := points c w i)
      (g := fun q : EuclideanSpace ℝ (Fin 3) => (q 2 - c) / ((if i = 0 then 1 else -1) * w))
      (s := Icc (-1 : ℝ) 1) (x := t)
      (((contDiff_points c w i).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (hg.contMDiff.mdifferentiableAt (by simp))
      (fun τ => by
        have := hσ i
        rw [points_apply_two]
        field_simp
        ring)
      ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
    have h10 : (1 : ℝ) = 0 := hinj (by rw [h]; rfl)
    exact one_ne_zero h10
  · -- the two intervals are embedded and disjoint
    have e1 : points c w i t 1 = points c w j t' 1 := by rw [h]
    have e2 : points c w i t 2 = points c w j t' 2 := by rw [h]
    rw [points_apply_one, points_apply_one] at e1
    have hij : i = j := by
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · rw [hi, hj]
      · rw [if_pos hi, if_neg hj] at e1
        norm_num at e1
      · rw [if_neg hi, if_pos hj] at e1
        norm_num at e1
      · have hi' : i = 1 := by omega
        have hj' : j = 1 := by omega
        rw [hi', hj']
    subst hij
    rw [points_apply_two, points_apply_two] at e2
    have e3 : (if i = 0 then (1 : ℝ) else -1) * (w * t) =
        (if i = 0 then (1 : ℝ) else -1) * (w * t') := by linarith
    exact ⟨rfl, mul_left_cancel₀ hw.ne' (mul_left_cancel₀ (hσ i) e3)⟩
  · -- the intervals lie on the lateral surface
    rw [mem_regionBoundary_cyl_iff]
    have ht' := abs_le.2 ht
    have hwt : |(if i = 0 then (1 : ℝ) else -1) * (w * t)| ≤ w := by
      rw [abs_mul, hσ', one_mul, abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le ht'
    have := abs_le.1 hwt
    have hone : points c w i t 1 ^ 2 = 1 := by
      rw [points_apply_one]
      split_ifs <;> norm_num
    rw [points_apply_zero, points_apply_two, hone]
    exact ⟨⟨by norm_num, by linarith, by linarith⟩, Or.inl (by norm_num)⟩

/-! ## The second coordinate along the band -/

/-- A smooth strictly decreasing function which is `s ↦ 1 - s` up to `1 / 4` and `s ↦ -s` from
`3 / 4` on. -/
theorem exists_profile :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, deriv f s < 0) ∧ (∀ s, s ≤ 1 / 4 → f s = 1 - s) ∧
      ∀ s, 3 / 4 ≤ s → f s = -s := by
  obtain ⟨g, hg, hg', hl, hr⟩ := exists_smooth_interp (m₁ := 1) (m₂ := 1) (q₁ := -1) (q₂ := 0)
    (a := 1 / 4) (b := 3 / 4) one_pos one_pos (by norm_num) (by norm_num)
  refine ⟨fun s => -g s, hg.neg, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hd : HasDerivAt (fun s => -g s) (-deriv g s) s :=
      ((hg.differentiable (by simp)).differentiableAt.hasDerivAt).neg
    rw [hd.deriv]
    linarith [hg' s]
  · show -g s = 1 - s
    rw [hl s hs]
    ring
  · show -g s = -s
    rw [hr s hs]
    ring

/-- The second coordinate along the band, as a function of the lengthwise variable: a smooth
strictly decreasing function with `profile s = 1 - s` for `s ≤ 1 / 4` and `profile s = -s` for
`3 / 4 ≤ s`.  It runs from `1` at `s = 0` to `-1` at `s = 1`. -/
def profile : ℝ → ℝ := Classical.choose exists_profile

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := (Classical.choose_spec exists_profile).1

/-- The derivative of the profile is negative. -/
theorem deriv_profile_neg (s : ℝ) : deriv profile s < 0 :=
  (Classical.choose_spec exists_profile).2.1 s

/-- The profile up to `1 / 4`. -/
theorem profile_of_le {s : ℝ} (hs : s ≤ 1 / 4) : profile s = 1 - s :=
  (Classical.choose_spec exists_profile).2.2.1 s hs

/-- The profile from `3 / 4` on. -/
theorem profile_of_ge {s : ℝ} (hs : 3 / 4 ≤ s) : profile s = -s :=
  (Classical.choose_spec exists_profile).2.2.2 s hs

/-- The profile is strictly decreasing. -/
theorem strictAnti_profile : StrictAnti profile :=
  strictAnti_of_deriv_neg deriv_profile_neg

/-- The profile takes the value `1` at `0`. -/
@[simp]
theorem profile_zero : profile 0 = 1 := by
  rw [profile_of_le (by norm_num)]
  ring

/-- The profile takes the value `-1` at `1`. -/
@[simp]
theorem profile_one : profile 1 = -1 := profile_of_ge (by norm_num)

/-- Along the band the second coordinate stays between `-1` and `1`. -/
theorem abs_profile_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |profile s| ≤ 1 := by
  rw [abs_le]
  constructor
  · rw [← profile_one]
    exact strictAnti_profile.antitone hs.2
  · rw [← profile_zero]
    exact strictAnti_profile.antitone hs.1

/-- The second coordinate is `1` or `-1` only at the two ends of the band. -/
theorem profile_sq_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    profile s ^ 2 = 1 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have hmul : (profile s - 1) * (profile s + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hmul with h | h
    · exact Or.inl (strictAnti_profile.injective ((sub_eq_zero.1 h).trans profile_zero.symm))
    · exact Or.inr (strictAnti_profile.injective
        ((eq_neg_of_add_eq_zero_left h).trans profile_one.symm))
  · rintro (rfl | rfl) <;> simp

/-- Every level between `-1` and `1` is reached along the band. -/
theorem exists_profile_eq {y : ℝ} (hy : |y| ≤ 1) : ∃ s ∈ Icc (0 : ℝ) 1, profile s = y := by
  have hc : ContinuousOn profile (Icc (0 : ℝ) 1) := contDiff_profile.continuous.continuousOn
  have h := intermediate_value_Icc' zero_le_one hc
  rw [profile_zero, profile_one] at h
  exact h (abs_le.1 hy)

/-! ## The band -/

/-- The rectangle of the band between the two framed points `points c w`, in the plane `x = 0`:
the lengthwise variable `s` runs from the line `y = 1` to the line `y = -1` and the second
variable `t` across the band, whose centre line is the parabola `z = c + e (1 - y²)`. -/
def band (c w e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, profile p.1, c - w * p.2 + e * (1 - profile p.1 ^ 2)]

/-- The first coordinate of the point `band c w e p` is `0`. -/
@[simp]
theorem band_apply_zero (c w e : ℝ) (p : ℝ × ℝ) : band c w e p 0 = 0 := by
  simp [band]

/-- The second coordinate of the point `band c w e p` is `profile p.1`. -/
@[simp]
theorem band_apply_one (c w e : ℝ) (p : ℝ × ℝ) : band c w e p 1 = profile p.1 := by
  simp [band]

/-- The third coordinate of the point `band c w e p` is `c - w * p.2 + e * (1 - profile p.1 ^ 2)`.
-/
@[simp]
theorem band_apply_two (c w e : ℝ) (p : ℝ × ℝ) :
    band c w e p 2 = c - w * p.2 + e * (1 - profile p.1 ^ 2) := by
  simp [band]

/-- **The band near its first end** runs at unit speed in the direction of the second coordinate
axis, from the line `y = 1`. -/
theorem band_of_le (c w e : ℝ) {s : ℝ} (hs : s ≤ 1 / 4) (t : ℝ) :
    band c w e (s, t) = !₂[0, 1 - s, c - w * t + e * (1 - (1 - s) ^ 2)] := by
  simp only [band, profile_of_le hs]

/-- **The band near its second end** runs at unit speed in the direction of the second coordinate
axis, to the line `y = -1`. -/
theorem band_of_ge (c w e : ℝ) {s : ℝ} (hs : 3 / 4 ≤ s) (t : ℝ) :
    band c w e (s, t) = !₂[0, -s, c - w * t + e * (1 - s ^ 2)] := by
  simp only [band, profile_of_ge hs, neg_sq]

/-- The band is a smooth map. -/
theorem contDiff_band (c w e : ℝ) : ContDiff ℝ ∞ (band c w e) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile p.1 := contDiff_profile.comp contDiff_fst
  rw [contDiff_piLp]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => band c w e p 0
    simp only [band_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => band c w e p 1
    simp only [band_apply_one]
    exact hp
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => band c w e p 2
    simp only [band_apply_two]
    fun_prop

/-- The level and the position across the band, read off from a point of the band. -/
theorem coords_band (c e : ℝ) {w : ℝ} (hw : w ≠ 0) (p : ℝ × ℝ) :
    (band c w e p 1, (c + e * (1 - band c w e p 1 ^ 2) - band c w e p 2) / w) =
      (profile p.1, p.2) := by
  simp only [band_apply_one, band_apply_two, Prod.mk.injEq, true_and]
  field_simp
  ring

/-- The band is an injective map. -/
theorem band_injective (c e : ℝ) {w : ℝ} (hw : w ≠ 0) : Function.Injective (band c w e) := by
  intro p q h
  have hp := coords_band c e hw p
  rw [h, coords_band c e hw q] at hp
  exact Prod.ext (strictAnti_profile.injective (congrArg Prod.fst hp).symm)
    (congrArg Prod.snd hp).symm

/-- The differential of the band is injective at every point of the rectangle. -/
theorem injective_mfderivWithin_band (c e : ℝ) {w : ℝ} (hw : w ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (band c w e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  -- the coordinates `(y, t)` of the plane of the band
  set G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun q =>
    (q 1, (c + e * (1 - q 1 ^ 2) - q 2) / w) with hG
  have hGs : ContDiff ℝ ∞ G := by fun_prop
  have hbd : DifferentiableAt ℝ (band c w e) p :=
    (contDiff_band c w e).differentiable (by simp) p
  have hGd : DifferentiableAt ℝ G (band c w e p) := hGs.differentiable (by simp) _
  have hcomp : G ∘ band c w e = Prod.map profile id := by
    funext q
    exact coords_band c e hw q
  have hprof : HasFDerivAt (Prod.map profile (id : ℝ → ℝ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv profile p.1)).prodMap
        (ContinuousLinearMap.id ℝ ℝ)) p :=
    HasFDerivAt.prodMap p
      ((contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt.hasFDerivAt)
      (hasFDerivAt_id p.2)
  have hchain : fderiv ℝ (Prod.map profile (id : ℝ → ℝ)) p =
      (fderiv ℝ G (band c w e p)).comp (fderiv ℝ (band c w e) p) := by
    rw [← hcomp]
    exact fderiv_comp p hGd hbd
  have hinj : Function.Injective (fderiv ℝ (band c w e) p) := by
    intro u v huv
    have h3 : fderiv ℝ (Prod.map profile (id : ℝ → ℝ)) p u =
        fderiv ℝ (Prod.map profile (id : ℝ → ℝ)) p v := by
      rw [hchain]
      show fderiv ℝ G (band c w e p) (fderiv ℝ (band c w e) p u) =
        fderiv ℝ G (band c w e p) (fderiv ℝ (band c w e) p v)
      rw [huv]
    rw [hprof.fderiv] at h3
    have h4 : (u.1 = v.1 ∨ deriv profile p.1 = 0) ∧ u.2 = v.2 := by
      have h5 := congrArg Prod.fst h3
      have h6 := congrArg Prod.snd h3
      exact ⟨by simpa using h5, by simpa using h6⟩
    exact Prod.ext (h4.1.resolve_right (deriv_profile_neg p.1).ne) h4.2
  rw [mfderivWithin_eq_fderivWithin,
    hbd.fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp)]
  exact hinj

/-- The band lies in the cylinder, strictly between the two lids. -/
theorem band_apply_two_mem {c w e : ℝ} (hw : 0 < w) (h0 : w + |e| < c) (h1 : c + w + |e| < 1)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < band c w e p 2 ∧ band c w e p 2 < 1 := by
  have hy := abs_le.1 (abs_profile_le hp.1)
  have hy2 : profile p.1 ^ 2 ≤ 1 := by nlinarith
  have hwt : |w * p.2| ≤ w := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 hp.2)
  have he : |e * (1 - profile p.1 ^ 2)| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e)
      (abs_le.2 ⟨by nlinarith [sq_nonneg (profile p.1)], by nlinarith [sq_nonneg (profile p.1)]⟩)
  have a := abs_le.1 hwt
  have b := abs_le.1 he
  rw [band_apply_two]
  constructor <;> linarith

/-- **The band is a relative framed link of the cylinder** with the two framed points, when it
fits strictly between the two lids. -/
theorem isRelLinkParam_band {c w e : ℝ} (hw : 0 < w) (h0 : w + |e| < c) (h1 : c + w + |e| < 1) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} (points c w)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => band c w e) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun i => i.elim0, fun _ => (contDiff_band c w e).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_band c e hw.ne' hp,
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j', band_injective c e hw.ne' h⟩,
    fun i => i.elim0, fun _ p hp => ?_, fun _ => ⟨0, 1, fun t _ => ⟨?_, ?_⟩⟩, fun i => ⟨0, ?_⟩⟩
  · -- in the cylinder, on its boundary exactly at the two ends
    obtain ⟨hz0, hz1⟩ := band_apply_two_mem hw h0 h1 hp
    have hy := abs_le.1 (abs_profile_le hp.1)
    have hy2 : profile p.1 ^ 2 ≤ 1 := by nlinarith
    have hmem : band c w e p ∈ {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
      refine ⟨?_, hz0.le, hz1.le⟩
      rw [band_apply_zero, band_apply_one]
      linarith
    refine ⟨hmem, ?_⟩
    rw [mem_regionBoundary_cyl_iff, ← profile_sq_eq_one_iff hp.1]
    constructor
    · rintro ⟨-, h | h | h⟩
      · rw [band_apply_zero, band_apply_one] at h
        linarith
      · linarith
      · linarith
    · intro h
      refine ⟨hmem, Or.inl ?_⟩
      rw [band_apply_zero, band_apply_one, h]
      norm_num
  · -- the first end is the first framed point, run through backwards
    show band c w e (0, t) = points c w 0 (-t)
    rw [band_of_le c w e (by norm_num), points_zero]
    congr 1
    ext l
    fin_cases l <;> simp
    ring
  · -- the second end is the second framed point
    show band c w e (1, t) = points c w 1 t
    rw [band_of_ge c w e (by norm_num), points_one]
    congr 1
    ext l
    fin_cases l <;> simp
  · -- every framed point is an end
    by_cases hi : i = 0
    · left
      show band c w e (0, 0) = points c w i 0
      rw [hi, band_of_le c w e (by norm_num), points_zero]
      congr 1
      ext l
      fin_cases l <;> simp
    · right
      have hi' : i = 1 := by omega
      show band c w e (1, 0) = points c w i 0
      rw [hi', band_of_ge c w e (by norm_num), points_one]
      congr 1
      ext l
      fin_cases l <;> simp

/-- **The set swept out by the band**: the points of the plane `x = 0` at the levels between
`-1` and `1` whose height differs by at most `w` from the height `c + e (1 - y²)` of the centre
line. -/
theorem arcSet_band (c e : ℝ) {w : ℝ} (hw : 0 < w) :
    arcSet (fun _ : Fin 1 => band c w e) =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} := by
  ext p
  constructor
  · rintro ⟨-, s, t, hs0, hs1, ht, rfl⟩
    refine ⟨band_apply_zero c w e _, ?_, ?_⟩
    · rw [band_apply_one]
      exact abs_profile_le ⟨hs0, hs1⟩
    · rw [band_apply_one, band_apply_two]
      have : c - w * t + e * (1 - profile s ^ 2) - c - e * (1 - profile s ^ 2) = -(w * t) := by
        ring
      rw [this, abs_neg, abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le ht
  · rintro ⟨hp0, hp1, hp2⟩
    obtain ⟨s, hs, hsy⟩ := exists_profile_eq hp1
    refine ⟨0, s, -(p 2 - c - e * (1 - p 1 ^ 2)) / w, hs.1, hs.2, ?_, ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hw, div_le_one hw]
      exact hp2
    · ext l
      fin_cases l
      · simp [hp0]
      · simp [hsy]
      · simp only [band, hsy]
        simp
        field_simp
        ring

/-- The band is transverse to the boundary of the cylinder. -/
theorem isTransverseToBoundary_band {c w e : ℝ} (hw : 0 < w) (h0 : w + |e| < c)
    (h1 : c + w + |e| < 1) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      (fun _ : Fin 1 => band c w e) := by
  refine isTransverseToBoundary_of_chords (fun _ => (contDiff_band c w e).contMDiff.contMDiffOn)
    one_pos (show (0 : ℝ) < 1 / 4 by norm_num) (fun _ s hs t ht => ?_) fun _ s hs t _ => ?_
  · have hs1 : profile s ^ 2 = 1 :=
      (profile_sq_eq_one_iff (by rcases hs with rfl | rfl <;> simp)).2 hs
    obtain ⟨hz0, hz1⟩ := band_apply_two_mem hw h0 h1
      (show (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
        ⟨by rcases hs with rfl | rfl <;> simp, ht⟩)
    refine ⟨?_, hz0, hz1, fun h => ?_⟩
    · rw [band_apply_zero, band_apply_one, hs1]
      norm_num
    · rw [band_apply_one] at h
      rw [h] at hs1
      norm_num at hs1
  · have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
    simp only [band_apply_zero, band_apply_one, profile_of_le hs.2, profile_of_ge h1s, profile_zero,
      profile_one]
    exact ⟨⟨trivial, by ring⟩, trivial, by ring⟩

/-- **The band as a set is a relative framed link of the cylinder** which respects the directions of
the two framed points, when it fits strictly between the two lids. -/
theorem isDirectedRelLink_band {c w e : ℝ} (hw : 0 < w) (h0 : w + |e| < c)
    (h1 : c + w + |e| < 1) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} (points c w)
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} := by
  have hempty : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext p
    simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  have h := (isRelLinkParam_band hw h0 h1).isDirectedRelLink (isTransverseToBoundary_band hw h0 h1)
  rwa [hempty, empty_union, arcSet_band c e hw] at h

/-! ## The two half-size copies of the band -/

/-- **The upper half-size copy of the band.**  The affine map `(x, y, z) ↦ (x / 2, (y + 1) / 2, z)`
carries the band onto the band over the levels `0 ≤ y ≤ 1` whose centre line is the parabola
`z = c + e (1 - (2 y - 1)²)`. -/
theorem image_upper_band (c w e : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0 / 2, (p 1 + 1) / 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} =
      {p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 2 - c - e * (1 - (2 * p 1 - 1) ^ 2)| ≤ w} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    have := abs_le.1 h1
    refine ⟨by simp [h0], by simp; linarith, by simp; linarith, ?_⟩
    have h3 : (2 * ((p 1 + 1) / 2) - 1 : ℝ) = p 1 := by ring
    simpa [h3] using h2
  · rintro ⟨h0, h1, h1', h2⟩
    refine ⟨!₂[0, 2 * q 1 - 1, q 2], ⟨by simp, ?_, by simpa using h2⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_le]
      constructor <;> linarith
    · ext l
      fin_cases l
      · simp [h0]
      · simp
      · simp

/-- **The lower half-size copy of the band.**  The affine map `(x, y, z) ↦ (x / 2, (y - 1) / 2, z)`
carries the band onto the band over the levels `-1 ≤ y ≤ 0` whose centre line is the parabola
`z = c + e (1 - (2 y + 1)²)`. -/
theorem image_lower_band (c w e : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0 / 2, (p 1 - 1) / 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} =
      {p | p 0 = 0 ∧ -1 ≤ p 1 ∧ p 1 ≤ 0 ∧ |p 2 - c - e * (1 - (2 * p 1 + 1) ^ 2)| ≤ w} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    have := abs_le.1 h1
    refine ⟨by simp [h0], by simp; linarith, by simp; linarith, ?_⟩
    have h3 : (2 * ((p 1 - 1) / 2) + 1 : ℝ) = p 1 := by ring
    simpa [h3] using h2
  · rintro ⟨h0, h1, h1', h2⟩
    refine ⟨!₂[0, 2 * q 1 + 1, q 2], ⟨by simp, ?_, by simpa using h2⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_le]
      constructor <;> linarith
    · ext l
      fin_cases l
      · simp [h0]
      · simp
      · simp

/-- **The stack of the straight band on itself is the straight band**: the union of its two
half-size copies is the band again. -/
theorem image_upper_union_image_lower (c w : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0 / 2, (p 1 + 1) / 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - 0 * (1 - p 1 ^ 2)| ≤ w} ∪
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0 / 2, (p 1 - 1) / 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - 0 * (1 - p 1 ^ 2)| ≤ w} =
      {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - 0 * (1 - p 1 ^ 2)| ≤ w} := by
  rw [image_upper_band, image_lower_band]
  ext q
  simp only [zero_mul, sub_zero, mem_union, mem_ofPred_eq, abs_le]
  constructor
  · rintro (⟨h0, h1, h1', h2⟩ | ⟨h0, h1, h1', h2⟩)
    · exact ⟨h0, ⟨by linarith, h1'⟩, h2⟩
    · exact ⟨h0, ⟨h1, by linarith⟩, h2⟩
  · rintro ⟨h0, ⟨h1, h1'⟩, h2⟩
    rcases le_total 0 (q 1) with h | h
    · exact Or.inl ⟨h0, h, h1', h2⟩
    · exact Or.inr ⟨h0, h1, h, h2⟩

/-- **The trace of the upper copy on the middle plane**: the upper half-size copy of the band
meets the plane `y = 0` in the interval of half-length `w` about the height `c` on the axis. -/
theorem image_upper_band_inter (c w e : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0 / 2, (p 1 + 1) / 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} ∩ {p | p 1 = 0} =
      {p | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c| ≤ w} := by
  rw [image_upper_band]
  ext q
  constructor
  · rintro ⟨⟨h0, -, -, h2⟩, h1⟩
    have h1' : q 1 = 0 := h1
    rw [h1'] at h2
    exact ⟨h0, h1', by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, h1.ge, by rw [h1]; norm_num, ?_⟩, h1⟩
    rw [h1]
    simpa using h2

/-- **The trace of the lower copy on the middle plane**: the lower half-size copy of the band
meets the plane `y = 0` in the interval of half-length `w` about the height `c` on the axis. -/
theorem image_lower_band_inter (c w e : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0 / 2, (p 1 - 1) / 2, p 2] : EuclideanSpace ℝ (Fin 3))) ''
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} ∩ {p | p 1 = 0} =
      {p | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c| ≤ w} := by
  rw [image_lower_band]
  ext q
  constructor
  · rintro ⟨⟨h0, -, -, h2⟩, h1⟩
    have h1' : q 1 = 0 := h1
    rw [h1'] at h2
    exact ⟨h0, h1', by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, by rw [h1]; norm_num, h1.le, ?_⟩, h1⟩
    rw [h1]
    simpa using h2

/-- Intervals of the axis about different heights are different. -/
theorem axisInterval_ne {c c' w : ℝ} (hw : 0 ≤ w) (hc : c ≠ c') :
    {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c| ≤ w} ≠
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c'| ≤ w} := by
  intro h
  rcases lt_or_gt_of_ne hc with hlt | hlt
  · have hmem : (!₂[0, 0, c - w] : EuclideanSpace ℝ (Fin 3)) ∈
        {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c| ≤ w} :=
      ⟨by simp, by simp, by simp [abs_of_nonneg hw]⟩
    rw [h] at hmem
    have h2 := (abs_le.1 hmem.2.2).1
    simp at h2
    linarith
  · have hmem : (!₂[0, 0, c + w] : EuclideanSpace ℝ (Fin 3)) ∈
        {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0 ∧ |p 2 - c| ≤ w} :=
      ⟨by simp, by simp, by simp [abs_of_nonneg hw]⟩
    rw [h] at hmem
    have h2 := (abs_le.1 hmem.2.2).2
    simp at h2
    linarith

/-- **A bent band does not run along the chords.**  For `e ≠ 0` and every depth `0 < s < 2`,
some point at depth `s` on a chord over the first framed point is not in the band. -/
theorem exists_chord_notMem (c w : ℝ) {e : ℝ} (he : e ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ t ∈ Icc (-1 : ℝ) 1, (!₂[0, 1 - s, c + w * t] : EuclideanSpace ℝ (Fin 3)) ∉
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ w} := by
  have hpos : 0 < 1 - (1 - s) ^ 2 := by nlinarith
  rcases lt_or_gt_of_ne he with hneg | hpos'
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, fun h => ?_⟩
    have h2 := (abs_le.1 h.2.2).2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h2
    nlinarith
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, fun h => ?_⟩
    have h2 := (abs_le.1 h.2.2).1
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h2
    nlinarith

end StackBand

end Skein
