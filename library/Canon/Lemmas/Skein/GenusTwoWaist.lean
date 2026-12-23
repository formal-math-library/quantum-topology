/-
A closed curve on the double of a pair of pants that joins two of its seams.
-/
import Canon.Lemmas.Skein.DehnThurstonGenusTwo
import Canon.Lemmas.Surface.IntersectionLift

/-!
# The waist of the double of a pair of pants

On the double of the planar pair of pants `|x| ≤ 9/2`, `|x ± 2| ≥ 3/4` the waist runs over the
segment between the two holes, there on one sheet and back on the other.  It crosses the seam about
each hole once and cannot be pulled off it.

## Main definitions and results

* `DehnThurston.GenusTwo.waist`: the curve.
* `DehnThurston.GenusTwo.one_le_geometricIntersection_waist`,
  `DehnThurston.GenusTwo.encard_waist_inter_le_one`: it crosses the seams of the holes once.
* `DehnThurston.GenusTwo.exists_waistArc`: its part on a sheet is an arc.
-/

noncomputable section

open Set Topology

namespace DehnThurston.GenusTwo

/-- The waist of the double: the closed curve that runs from one hole to the other on the upper
sheet and back on the lower one. -/
def waist : Set Surface := {p | p.1.1.im = 0 ∧ |p.1.1.re| ≤ 5 / 4}

/-- On the waist the depth is the distance to the nearer hole. -/
theorem depth_ofReal {x : ℝ} (hx : |x| ≤ 5 / 4) : depth x = 5 / 4 - |x| := by
  have h := abs_le.1 hx
  have e0 : ‖(x : ℂ) - 0‖ = |x| := by rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
  have e1 : ‖(x : ℂ) - -2‖ = x + 2 := by
    rw [show (x : ℂ) - -2 = ((x + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have e2 : ‖(x : ℂ) - 2‖ = 2 - x := by
    rw [show (x : ℂ) - 2 = ((-(2 - x) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by linarith)]
  rw [depth, e0, e1, e2, show min (x + 2 - 3 / 4) (2 - x - 3 / 4) = 5 / 4 - |x| by
    rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    · rw [min_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith)]; ring]
  exact min_eq_right (by linarith)

/-- A point of the double keeps its distance from the centre of a hole. -/
theorem le_norm_sub (p : Surface) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    3 / 4 ≤ ‖p.1.1 - (2 * ε : ℝ)‖ := by
  have h0 : 0 ≤ depth p.1.1 := p.2 ▸ abs_nonneg p.1.2
  rw [depth, le_min_iff, le_min_iff, sub_nonneg, sub_nonneg, sub_nonneg] at h0
  rcases hε with rfl | rfl
  · simpa using h0.2.2
  · simpa using h0.2.1

/-- The circle about a hole and the waist cannot be pulled apart: the direction of
`(x - c) / (x + c)` turns once along the circle about the hole `c`, and off the waist it has an
angle. -/
theorem one_le_geometricIntersection_waist {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    1 ≤ Surface.geometricIntersection {p : Surface | ‖p.1.1 - (2 * ε : ℝ)‖ = 3 / 4} waist := by
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hε1 : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hn (p : Surface) : p.1.1 - (2 * ε : ℝ) ≠ 0 := fun h => by
    have := le_norm_sub p hε
    rw [h, norm_zero] at this
    norm_num at this
  have hd (p : Surface) : p.1.1 + (2 * ε : ℝ) ≠ 0 := fun h => by
    have := le_norm_sub p (ε := -ε) (by rcases hε with rfl | rfl <;> simp)
    rw [show p.1.1 - (2 * -ε : ℝ) = p.1.1 + (2 * ε : ℝ) by push_cast; ring, h, norm_zero] at this
    norm_num at this
  let q : C(Surface, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨(p.1.1 - (2 * ε : ℝ)) / (p.1.1 + (2 * ε : ℝ)), div_ne_zero (hn p) (hd p)⟩,
      ((by fun_prop : Continuous fun p : Surface => p.1.1 - (2 * ε : ℝ)).div (by fun_prop)
        hd).subtype_mk _⟩
  have hnorm (z : Circle) : ‖3 / 4 * ε * (z : ℂ)‖ = 3 / 4 := by
    rw [norm_mul, norm_mul, hε1, Circle.norm_coe]
    norm_num
  have hmem (z : Circle) : ((2 * ε : ℝ) + 3 / 4 * ε * (z : ℂ), (0 : ℝ)) ∈ carrier := by
    have h := hnorm z
    show |(0 : ℝ)| = depth _
    rcases hε with rfl | rfl
    · have e : ‖((2 * 1 : ℝ) : ℂ) + 3 / 4 * (1 : ℝ) * (z : ℂ) - 2‖ = 3 / 4 := by
        rw [← h]
        congr 1
        push_cast
        ring
      rw [depth_of_right _ (by rw [e]; norm_num), e]
      norm_num
    · have e : ‖((2 * -1 : ℝ) : ℂ) + 3 / 4 * (-1 : ℝ) * (z : ℂ) - -2‖ = 3 / 4 := by
        rw [← h]
        congr 1
        push_cast
        ring
      rw [depth_of_left _ (by rw [e]; norm_num), e]
      norm_num
  let γ : C(Circle, Surface) := ⟨fun z => ⟨_, hmem z⟩, by fun_prop⟩
  have hγ : {p : Surface | ‖p.1.1 - (2 * ε : ℝ)‖ = 3 / 4} = range γ := by
    refine subset_antisymm (fun p hp => ?_) ?_
    · have hz : ‖(p.1.1 - (2 * ε : ℝ)) / (3 / 4 * ε)‖ = 1 := by
        rw [norm_div, norm_mul, hε1, show ‖p.1.1 - (2 * ε : ℝ)‖ = 3 / 4 from hp]
        norm_num
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · show ((2 * ε : ℝ) : ℂ) + 3 / 4 * ε * ((p.1.1 - (2 * ε : ℝ)) / (3 / 4 * ε)) = p.1.1
        field_simp
        ring
      · refine ((snd_eq_zero_iff p).2 ?_).symm
        rcases hε with rfl | rfl
        · exact .inr (.inr (by simpa using hp))
        · exact .inr (.inl (by simpa using hp))
    · rintro _ ⟨z, rfl⟩
      show ‖((2 * ε : ℝ) + 3 / 4 * ε * (z : ℂ)) - (2 * ε : ℝ)‖ = 3 / 4
      rw [add_sub_cancel_left, hnorm]
  have hslit (p : (waistᶜ : Set Surface)) : (q p.1).1 ∈ Complex.slitPlane := by
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    obtain ⟨r, hr, hqr⟩ : ∃ r : ℝ, r ≤ 0 ∧ (q p.1).1 = r := ⟨_, h.1, Complex.ext rfl h.2⟩
    have hr1 : (0 : ℝ) < 1 - r := by linarith
    have hx : p.1.1.1 = (2 * ε * ((1 + r) / (1 - r)) : ℝ) := by
      have h1 := (div_eq_iff (hd p.1)).1 hqr
      have h2 : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
      push_cast at h1 h2 ⊢
      field_simp
      linear_combination h1
    have ht : |(1 + r) / (1 - r)| ≤ 1 := by
      rw [abs_div, abs_of_pos hr1, div_le_one hr1]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine p.2 ⟨by rw [hx]; exact Complex.ofReal_im _, ?_⟩
    have h1 := le_norm_sub p.1 (.inl rfl)
    have h2 := le_norm_sub p.1 (.inr rfl)
    rw [hx] at h1 h2 ⊢
    generalize (1 + r) / (1 - r) = t at h1 h2 ht ⊢
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    rw [Complex.ofReal_re]
    refine abs_le.2 ⟨?_, ?_⟩ <;> rcases hε with rfl | rfl <;> rcases le_abs.1 h1 with h1 | h1 <;>
      rcases le_abs.1 h2 with h2 | h2 <;> linarith
  rw [hγ]
  refine Surface.one_le_geometricIntersection_of_lift γ waist (Circle.ofNonzero.comp q) ?_
    ⟨fun p => Complex.arg (q p.1).1, continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun p : (waistᶜ : Set Surface) => (q p.1).1)
        (Complex.continuousAt_arg (hslit p)) (by fun_prop)⟩
    fun p => Surface.GenusTwo.exp_arg (q p.1).2
  rintro ⟨w, hw⟩
  have hne (s : unitInterval) (z : Circle) : 4 + (s : ℝ) * (3 / 4 * (z : ℂ)) ≠ 0 := fun h => by
    have h1 : ‖(s : ℝ) * (3 / 4 * (z : ℂ))‖ ≤ 3 / 4 := by
      rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg s.2.1]
      norm_num
      linarith [s.2.2]
    have h2 : ‖(s : ℝ) * (3 / 4 * (z : ℂ))‖ = 4 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg]
      norm_num
    linarith
  refine Circle.not_nullhomotopic_id ⟨w, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun p => Circle.ofNonzero ⟨3 / 4 * (p.2 : ℂ) / (4 + (p.1 : ℝ) * (3 / 4 * (p.2 : ℂ))),
      div_ne_zero (mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)) (hne p.1 p.2)⟩
    continuous_toFun := Circle.ofNonzero.continuous.comp
      (((by fun_prop : Continuous fun p : unitInterval × Circle => 3 / 4 * (p.2 : ℂ)).div
        (by fun_prop) fun p => hne p.1 p.2).subtype_mk _)
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩ hw⟩
  · refine Circle.ext ?_
    show 3 / 4 * (z : ℂ) / (4 + ((0 : ℝ) : ℂ) * (3 / 4 * z)) /
      ‖3 / 4 * (z : ℂ) / (4 + ((0 : ℝ) : ℂ) * (3 / 4 * z))‖ = z
    rw [Complex.ofReal_zero, zero_mul, add_zero, norm_div, norm_mul, Circle.norm_coe]
    norm_num
    ring
  · refine congrArg Circle.ofNonzero (Subtype.ext ?_)
    show 3 / 4 * (z : ℂ) / (4 + ((1 : ℝ) : ℂ) * (3 / 4 * z)) =
      ((2 * ε : ℝ) + 3 / 4 * ε * (z : ℂ) - (2 * ε : ℝ)) /
        ((2 * ε : ℝ) + 3 / 4 * ε * (z : ℂ) + (2 * ε : ℝ))
    rw [show ((2 * ε : ℝ) : ℂ) + 3 / 4 * ε * (z : ℂ) - (2 * ε : ℝ) = ε * (3 / 4 * z) by ring,
      show ((2 * ε : ℝ) : ℂ) + 3 / 4 * ε * (z : ℂ) + (2 * ε : ℝ) =
        ε * (4 + ((1 : ℝ) : ℂ) * (3 / 4 * z)) by push_cast; ring, mul_div_mul_left _ _ hε0]

/-- The waist meets the seam about a hole in at most one point. -/
theorem encard_waist_inter_le_one {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (waist ∩ {p : Surface | ‖p.1.1 - (2 * ε : ℝ)‖ = 3 / 4}).encard ≤ 1 := by
  refine encard_le_one_iff.2 ?_
  suffices ∀ p ∈ waist ∩ {p : Surface | ‖p.1.1 - (2 * ε : ℝ)‖ = 3 / 4},
      p.1 = (((5 / 4 * ε : ℝ) : ℂ), (0 : ℝ)) from
    fun p q hp hq => Subtype.ext ((this p hp).trans (this q hq).symm)
  rintro ⟨⟨⟨x, y⟩, s⟩, h0⟩ ⟨⟨h1, h2⟩, h3⟩
  obtain rfl : y = 0 := h1
  change |x| ≤ 5 / 4 at h2
  change ‖(x : ℂ) - (2 * ε : ℝ)‖ = 3 / 4 at h3
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  have hx : x = 5 / 4 * ε := by
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rcases hε with rfl | rfl <;> rcases eq_or_eq_neg_of_abs_eq h3 with h | h <;> linarith
  have h4 : |s| = 5 / 4 - |x| := (h0 : |s| = depth (x : ℂ)).trans (depth_ofReal h2)
  refine Prod.ext (congrArg Complex.ofReal hx) (abs_eq_zero.1 ?_)
  rw [h4, hx]
  rcases hε with rfl | rfl <;> norm_num [abs_of_neg]

/-- **The part of the waist on a sheet** is an arc from the seam about the left hole to the seam
about the right hole. -/
theorem exists_waistArc {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ γ : C(unitInterval, Surface), IsEmbedding γ ∧
      range γ = waist ∩ {p : Surface | 0 ≤ η * p.1.2} ∧
      ‖(γ 0).1.1 - -2‖ = 3 / 4 ∧ ‖(γ 1).1.1 - 2‖ = 3 / 4 ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, (γ t).1.2 ≠ 0 := by
  have hη1 : |η| = 1 := by rcases hη with rfl | rfl <;> simp
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> simp
  have hx (t : unitInterval) : |5 / 2 * (t : ℝ) - 5 / 4| ≤ 5 / 4 :=
    abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hmem (t : unitInterval) : (((5 / 2 * (t : ℝ) - 5 / 4 : ℝ) : ℂ),
      η * (5 / 4 - |5 / 2 * (t : ℝ) - 5 / 4|)) ∈ carrier := by
    show |η * _| = depth _
    rw [depth_ofReal (hx t), abs_mul, hη1, one_mul, abs_of_nonneg (by linarith [hx t])]
  let γ : C(unitInterval, Surface) := ⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩
  have hinj : Function.Injective γ := fun t u h => by
    have := Complex.ofReal_injective (congrArg (fun p : Surface => p.1.1) h)
    exact Subtype.ext (by linarith)
  refine ⟨γ, (γ.continuous.isClosedEmbedding hinj).isEmbedding, subset_antisymm ?_ fun p hp => ?_,
    ?_, ?_, fun t ht => ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨⟨Complex.ofReal_im _, hx t⟩, ?_⟩
    show 0 ≤ η * (η * _)
    rw [← mul_assoc, hη2, one_mul]
    linarith [hx t]
  · obtain ⟨⟨⟨x, y⟩, s⟩, h0⟩ := p
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain rfl : y = 0 := h1
    change |x| ≤ 5 / 4 at h2
    change 0 ≤ η * s at h3
    have h4 : |s| = 5 / 4 - |x| := (h0 : |s| = depth (x : ℂ)).trans (depth_ofReal h2)
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    refine ⟨⟨(x + 5 / 4) / (5 / 2), div_nonneg (by linarith) (by norm_num),
      (div_le_one (by norm_num)).2 (by linarith)⟩, Subtype.ext ?_⟩
    show (((5 / 2 * ((x + 5 / 4) / (5 / 2)) - 5 / 4 : ℝ) : ℂ),
      η * (5 / 4 - |5 / 2 * ((x + 5 / 4) / (5 / 2)) - 5 / 4|)) = ((x : ℂ), s)
    rw [show 5 / 2 * ((x + 5 / 4) / (5 / 2)) - 5 / 4 = x by ring, ← h4]
    refine congrArg (Prod.mk _) ?_
    rcases hη with rfl | rfl
    · rw [abs_of_nonneg (by linarith), one_mul]
    · rw [abs_of_nonpos (by linarith)]
      ring
  · show ‖((5 / 2 * (0 : ℝ) - 5 / 4 : ℝ) : ℂ) - -2‖ = 3 / 4
    norm_num
  · show ‖((5 / 2 * (1 : ℝ) - 5 / 4 : ℝ) : ℂ) - 2‖ = 3 / 4
    norm_num
  · refine mul_ne_zero (fun h => by simp [h] at hη1) (sub_pos.2 (abs_lt.2 ⟨?_, ?_⟩)).ne'
    · have : (0 : ℝ) < t := ht.1
      linarith
    · have : (t : ℝ) < 1 := ht.2
      linarith

end DehnThurston.GenusTwo
