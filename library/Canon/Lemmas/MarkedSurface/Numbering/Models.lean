/-
Numberings of the complements of the line, the cross and a smoothing of the cross in the plane.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Cross

/-!
# Model numberings in the plane

The local models of a curve diagram away from the marked points are the real line, the cross
and, after a crossing is resolved, a smoothing of the cross.  This file gives the numberings of
their complements in the plane, which are pulled back along charts
(`MarkedSurface.IsNumberingAt.of_chart`).

* `MarkedSurface.lineModel c c'`: the value `c` above the real line and `c'` below it; a
  numbering if `c ≠ c'` (`MarkedSurface.isNumberingAt_lineModel`).
* `MarkedSurface.isNumberingAt_crossModel`: the function `MarkedSurface.crossModel` is a
  numbering of the complement of the cross if neighbouring quadrants have different values and
  all three values occur.
* `MarkedSurface.smoothModel a m c`: the complement of the smoothing `smoothing 1` has three
  components, one beyond each of the two sides of the square that belong to the smoothing and a
  middle one; the function has the value `a` beyond the side in the positive quadrant, `c`
  beyond the opposite side and `m` in the middle.  It is a numbering if `a ≠ m` and `c ≠ m`
  (`MarkedSurface.isNumberingAt_smoothModel`).
-/

open Topology Filter Set

namespace MarkedSurface

/-- A property that holds on an open segment that leaves the point `u` holds at points
arbitrarily close to `u`. -/
theorem frequently_nhds_of_forall_add_smul {p : ℂ → Prop} (u d : ℂ) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ s : ℝ, 0 < s → s < τ → p (u + s • d)) : ∃ᶠ w in 𝓝 u, p w := by
  have ht : Tendsto (fun s : ℝ => u + s • d) (𝓝[>] 0) (𝓝 u) := by
    have h1 : Tendsto (fun s : ℝ => u + s • d) (𝓝 0) (𝓝 (u + (0 : ℝ) • d)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine ht.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
  exact h s hs.1 hs.2

/-- Near a point where a continuous real function does not vanish, the function keeps its
sign. -/
theorem eventually_pos_iff_of_ne {f : ℂ → ℝ} (hf : Continuous f) {u : ℂ} (h : f u ≠ 0) :
    ∀ᶠ w in 𝓝 u, (0 < f w ↔ 0 < f u) ∧ f w ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(isOpen_lt hf continuous_const).mem_nhds h] with w hw
    have hw' : f w < 0 := hw
    exact ⟨iff_of_false (not_lt.2 hw'.le) (not_lt.2 h.le), hw'.ne⟩
  · filter_upwards [(isOpen_lt continuous_const hf).mem_nhds h] with w hw
    have hw' : 0 < f w := hw
    exact ⟨iff_of_true hw' h, hw'.ne'⟩

/-- The real part of a point on a segment that leaves `u`. -/
theorem add_smul_re (u : ℂ) (s x y : ℝ) : (u + s • (⟨x, y⟩ : ℂ)).re = u.re + s * x := by simp

/-- The imaginary part of a point on a segment that leaves `u`. -/
theorem add_smul_im (u : ℂ) (s x y : ℝ) : (u + s • (⟨x, y⟩ : ℂ)).im = u.im + s * y := by simp

/-! ### The line -/

/-- The function on the plane with the value `c` above the real line, `c'` below it and `0` on
it. -/
noncomputable def lineModel (c c' : ZMod 3) (u : ℂ) : ZMod 3 :=
  if u.im = 0 then 0 else if 0 < u.im then c else c'

/-- The real line is a line in a chart of the plane at each of its points. -/
theorem planarAt_line_of_im_eq_zero {u : ℂ} (hu : u.im = 0) :
    PlanarAt {w : ℂ | w.im = 0} u {w | w.im = 0} := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_self (K := {w : ℂ | w.im = 0}) (A := {w : ℂ | w.im = 0})
    isOpen_univ (mem_univ u) (Homeomorph.addRight (-u)) fun w _ => by
      simp [hu]
  exact ⟨e, h1, by simpa using h2, h3⟩

/-- The model function of the line is a numbering of the complement of the real line, if its
two values are different. -/
theorem isNumberingAt_lineModel {c c' : ZMod 3} (hne : c ≠ c') (u : ℂ) :
    IsNumberingAt ∅ {w : ℂ | w.im = 0} (lineModel c c') u := by
  by_cases hu : u.im = 0
  · refine isNumberingAt_of_line (if_pos hu) (planarAt_line_of_im_eq_zero hu) hne
      (frequently_nhds_of_forall_add_smul u ⟨0, 1⟩ one_pos fun s hs _ => ?_)
      (frequently_nhds_of_forall_add_smul u ⟨0, -1⟩ one_pos fun s hs _ => ?_)
    · have him : (u + s • (⟨0, 1⟩ : ℂ)).im = s := by simp [hu]
      refine ⟨fun h => hs.ne' (him ▸ h), ?_⟩
      unfold lineModel
      rw [him, if_neg hs.ne', if_pos hs]
    · have him : (u + s • (⟨0, -1⟩ : ℂ)).im = -s := by simp [hu]
      refine ⟨fun h => hs.ne' ?_, ?_⟩
      · have h' : (u + s • (⟨0, -1⟩ : ℂ)).im = 0 := h
        rw [him] at h'
        linarith
      unfold lineModel
      rw [him, if_neg (by linarith), if_neg (by linarith)]
  · refine isNumberingAt_of_notMem hu ?_
    filter_upwards [eventually_pos_iff_of_ne Complex.continuous_im hu] with w hw
    unfold lineModel
    rw [if_neg hw.2, if_neg hu]
    simp only [hw.1]

/-! ### The cross -/

section cross

variable {q₁ q₂ q₃ q₄ : ZMod 3} {u : ℂ}

/-- The model function of the cross on the first quadrant. -/
theorem crossModel_pos_pos (hre : 0 < u.re) (him : 0 < u.im) :
    u ∉ cross ∧ crossModel q₁ q₂ q₃ q₄ u = q₁ := by
  have hc : ¬ (u.re = 0 ∨ u.im = 0) := fun h => h.elim hre.ne' him.ne'
  exact ⟨hc, by unfold crossModel; rw [if_neg hc, if_pos hre, if_pos him]⟩

/-- The model function of the cross on the second quadrant. -/
theorem crossModel_neg_pos (hre : u.re < 0) (him : 0 < u.im) :
    u ∉ cross ∧ crossModel q₁ q₂ q₃ q₄ u = q₂ := by
  have hc : ¬ (u.re = 0 ∨ u.im = 0) := fun h => h.elim hre.ne him.ne'
  exact ⟨hc, by unfold crossModel; rw [if_neg hc, if_neg (not_lt.2 hre.le), if_pos him]⟩

/-- The model function of the cross on the third quadrant. -/
theorem crossModel_neg_neg (hre : u.re < 0) (him : u.im < 0) :
    u ∉ cross ∧ crossModel q₁ q₂ q₃ q₄ u = q₃ := by
  have hc : ¬ (u.re = 0 ∨ u.im = 0) := fun h => h.elim hre.ne him.ne
  exact ⟨hc, by
    unfold crossModel; rw [if_neg hc, if_neg (not_lt.2 hre.le), if_neg (not_lt.2 him.le)]⟩

/-- The model function of the cross on the fourth quadrant. -/
theorem crossModel_pos_neg (hre : 0 < u.re) (him : u.im < 0) :
    u ∉ cross ∧ crossModel q₁ q₂ q₃ q₄ u = q₄ := by
  have hc : ¬ (u.re = 0 ∨ u.im = 0) := fun h => h.elim hre.ne' him.ne
  exact ⟨hc, by unfold crossModel; rw [if_neg hc, if_pos hre, if_neg (not_lt.2 him.le)]⟩

/-- The cross is a cross in the identity chart at the origin. -/
theorem planarAt_cross_zero : PlanarAt cross (0 : ℂ) cross :=
  ⟨OpenPartialHomeomorph.refl ℂ, mem_univ _, rfl, by simp⟩

/-- The cross is a line in a chart at each point of the real axis other than the origin. -/
theorem planarAt_cross_of_im_eq_zero (hre : u.re ≠ 0) (him : u.im = 0) :
    PlanarAt cross u {w | w.im = 0} := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_self (K := cross) (A := {w : ℂ | w.im = 0})
    (isOpen_compl_singleton.preimage Complex.continuous_re) (show u ∈ Complex.re ⁻¹' {0}ᶜ from hre)
    (Homeomorph.addRight (-u)) fun w hw => by
      have hw' : w.re ≠ 0 := hw
      simp [cross, hw', him]
  exact ⟨e, h1, by simpa using h2, h3⟩

/-- The cross is a line in a chart at each point of the imaginary axis other than the origin. -/
theorem planarAt_cross_of_re_eq_zero (hre : u.re = 0) (him : u.im ≠ 0) :
    PlanarAt cross u {w | w.im = 0} := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_self (K := cross) (A := {w : ℂ | w.im = 0})
    (isOpen_compl_singleton.preimage Complex.continuous_im) (show u ∈ Complex.im ⁻¹' {0}ᶜ from him)
    ((Homeomorph.addRight (-u)).trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero))
    fun w hw => by
      have hw' : w.im ≠ 0 := hw
      simp [cross, hw', hre]
  exact ⟨e, h1, by simpa using h2, h3⟩

/-- The model function of the cross is a numbering of the complement of the cross in the plane,
if neighbouring quadrants have different values and all three values occur. -/
theorem isNumberingAt_crossModel (h12 : q₁ ≠ q₂) (h23 : q₂ ≠ q₃) (h34 : q₃ ≠ q₄) (h41 : q₄ ≠ q₁)
    (hall : ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) (u : ℂ) :
    IsNumberingAt ∅ cross (crossModel q₁ q₂ q₃ q₄) u := by
  by_cases hre : u.re = 0 <;> by_cases him : u.im = 0
  · -- the origin
    have hu : u = 0 := Complex.ext hre him
    subst hu
    refine isNumberingAt_of_cross (if_pos (Or.inl rfl)) planarAt_cross_zero fun v => ?_
    rcases hall v with rfl | rfl | rfl | rfl
    · exact frequently_nhds_of_forall_add_smul 0 ⟨1, 1⟩ one_pos fun s hs _ =>
        crossModel_pos_pos (by simpa using hs) (by simpa using hs)
    · exact frequently_nhds_of_forall_add_smul 0 ⟨-1, 1⟩ one_pos fun s hs _ =>
        crossModel_neg_pos (by simpa using hs) (by simpa using hs)
    · exact frequently_nhds_of_forall_add_smul 0 ⟨-1, -1⟩ one_pos fun s hs _ =>
        crossModel_neg_neg (by simpa using hs) (by simpa using hs)
    · exact frequently_nhds_of_forall_add_smul 0 ⟨1, -1⟩ one_pos fun s hs _ =>
        crossModel_pos_neg (by simpa using hs) (by simpa using hs)
  · -- the imaginary axis
    have h0 : crossModel q₁ q₂ q₃ q₄ u = 0 := if_pos (Or.inl hre)
    have hl := planarAt_cross_of_re_eq_zero hre him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · exact isNumberingAt_of_line h0 hl h34.symm
        (frequently_nhds_of_forall_add_smul u ⟨1, 0⟩ one_pos fun s hs _ =>
          crossModel_pos_neg (by simpa [hre] using hs) (by simpa using hneg))
        (frequently_nhds_of_forall_add_smul u ⟨-1, 0⟩ one_pos fun s hs _ =>
          crossModel_neg_neg (by simpa [hre] using hs) (by simpa using hneg))
    · exact isNumberingAt_of_line h0 hl h12
        (frequently_nhds_of_forall_add_smul u ⟨1, 0⟩ one_pos fun s hs _ =>
          crossModel_pos_pos (by simpa [hre] using hs) (by simpa using hpos))
        (frequently_nhds_of_forall_add_smul u ⟨-1, 0⟩ one_pos fun s hs _ =>
          crossModel_neg_pos (by simpa [hre] using hs) (by simpa using hpos))
  · -- the real axis
    have h0 : crossModel q₁ q₂ q₃ q₄ u = 0 := if_pos (Or.inr him)
    have hl := planarAt_cross_of_im_eq_zero hre him
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · exact isNumberingAt_of_line h0 hl h23
        (frequently_nhds_of_forall_add_smul u ⟨0, 1⟩ one_pos fun s hs _ =>
          crossModel_neg_pos (by simpa using hneg) (by simpa [him] using hs))
        (frequently_nhds_of_forall_add_smul u ⟨0, -1⟩ one_pos fun s hs _ =>
          crossModel_neg_neg (by simpa using hneg) (by simpa [him] using hs))
    · exact isNumberingAt_of_line h0 hl h41.symm
        (frequently_nhds_of_forall_add_smul u ⟨0, 1⟩ one_pos fun s hs _ =>
          crossModel_pos_pos (by simpa using hpos) (by simpa [him] using hs))
        (frequently_nhds_of_forall_add_smul u ⟨0, -1⟩ one_pos fun s hs _ =>
          crossModel_pos_neg (by simpa using hpos) (by simpa [him] using hs))
  · -- off the cross
    refine isNumberingAt_of_notMem (fun h => h.elim hre him) ?_
    filter_upwards [eventually_pos_iff_of_ne Complex.continuous_re hre,
      eventually_pos_iff_of_ne Complex.continuous_im him] with w hw hw'
    unfold crossModel
    rw [if_neg (show ¬ (w.re = 0 ∨ w.im = 0) from fun h => h.elim hw.2 hw'.2),
      if_neg (show ¬ (u.re = 0 ∨ u.im = 0) from fun h => h.elim hre him)]
    simp only [hw.1, hw'.1]

end cross

/-! ### The smoothing -/

section smoothing

variable {a m c : ZMod 3} {u : ℂ}

open Classical in
/-- The function on the plane that vanishes on the smoothing `smoothing 1` and has the value `a`
beyond its side in the positive quadrant, the value `c` beyond its side in the negative quadrant
and the value `m` on the rest of its complement: the open square and the two other quadrants. -/
noncomputable def smoothModel (a m c : ZMod 3) (u : ℂ) : ZMod 3 :=
  if u ∈ smoothing 1 then 0
  else if |u.re| + |u.im| < 1 ∨ u.re * u.im < 0 then m
  else if 0 < u.re then a else c

/-- The model function of the smoothing in the open square. -/
theorem smoothModel_of_abs_lt (h : |u.re| + |u.im| < 1) :
    u ∉ smoothing 1 ∧ smoothModel a m c u = m := by
  have hu : u ∉ smoothing 1 := by
    rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> linarith
  exact ⟨hu, by unfold smoothModel; rw [if_neg hu, if_pos (Or.inl h)]⟩

/-- The model function of the smoothing in the second and fourth quadrants. -/
theorem smoothModel_of_mul_neg (h : u.re * u.im < 0) :
    u ∉ smoothing 1 ∧ smoothModel a m c u = m := by
  have hu : u ∉ smoothing 1 := by
    rintro (⟨-, h1 | h1⟩ | ⟨-, h1⟩)
    · rw [h1, zero_mul] at h
      exact lt_irrefl _ h
    · rw [h1, mul_zero] at h
      exact lt_irrefl _ h
    · linarith
  exact ⟨hu, by unfold smoothModel; rw [if_neg hu, if_pos (Or.inr h)]⟩

/-- The model function of the smoothing beyond the side in the positive quadrant. -/
theorem smoothModel_of_pos (hre : 0 < u.re) (him : 0 < u.im) (h : 1 < u.re + u.im) :
    u ∉ smoothing 1 ∧ smoothModel a m c u = a := by
  have hN : |u.re| + |u.im| = u.re + u.im := by rw [abs_of_pos hre, abs_of_pos him]
  have hu : u ∉ smoothing 1 := by
    rintro (⟨-, h1 | h1⟩ | ⟨h1, -⟩)
    · exact hre.ne' h1
    · exact him.ne' h1
    · rw [hN] at h1
      linarith
  refine ⟨hu, ?_⟩
  have h2 : ¬ (|u.re| + |u.im| < 1 ∨ u.re * u.im < 0) := by
    rintro (h1 | h1)
    · rw [hN] at h1
      linarith
    · linarith [mul_pos hre him]
  unfold smoothModel
  rw [if_neg hu, if_neg h2, if_pos hre]

/-- The model function of the smoothing beyond the side in the negative quadrant. -/
theorem smoothModel_of_neg (hre : u.re < 0) (him : u.im < 0) (h : 1 < -u.re - u.im) :
    u ∉ smoothing 1 ∧ smoothModel a m c u = c := by
  have hN : |u.re| + |u.im| = -u.re - u.im := by
    rw [abs_of_neg hre, abs_of_neg him]
    ring
  have hu : u ∉ smoothing 1 := by
    rintro (⟨-, h1 | h1⟩ | ⟨h1, -⟩)
    · exact hre.ne h1
    · exact him.ne h1
    · rw [hN] at h1
      linarith
  refine ⟨hu, ?_⟩
  have h2 : ¬ (|u.re| + |u.im| < 1 ∨ u.re * u.im < 0) := by
    rintro (h1 | h1)
    · rw [hN] at h1
      linarith
    · linarith [mul_pos_of_neg_of_neg hre him]
  unfold smoothModel
  rw [if_neg hu, if_neg h2, if_neg (not_lt.2 hre.le)]

/-- The smoothing is a line in a chart of the plane at each of its points. -/
theorem planarAt_smoothing (hu : u ∈ smoothing 1) : PlanarAt (smoothing 1) u {w | w.im = 0} := by
  obtain ⟨V, hV, huV, φ, hφ, hVφ⟩ := exists_straightening_smoothing one_ne_zero hu
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_self (K := smoothing 1) (A := {w : ℂ | w.im = 0}) hV huV
    φ hVφ
  exact ⟨e, h1, h2.trans hφ, h3⟩

/-- The model function of the smoothing is a numbering of the complement of the smoothing in the
plane, if the middle value is different from the two outer values. -/
theorem isNumberingAt_smoothModel (ha : a ≠ m) (hc : c ≠ m) (u : ℂ) :
    IsNumberingAt ∅ (smoothing 1) (smoothModel a m c) u := by
  by_cases hu : u ∈ smoothing 1
  · have h0 : smoothModel a m c u = 0 := if_pos hu
    have hl := planarAt_smoothing hu
    have hN : 1 ≤ |u.re| + |u.im| := by
      rcases hu with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    -- the middle value occurs near `u`
    have hmid : ∃ᶠ w in 𝓝 u, w ∉ smoothing 1 ∧ smoothModel a m c w = m := by
      rcases lt_trichotomy u.re 0 with hre | hre | hre <;>
        rcases lt_trichotomy u.im 0 with him | him | him
      · have hs : |u.re| + |u.im| = 1 := by
          rcases hu with ⟨-, h | h⟩ | ⟨h, -⟩
          · exact absurd h hre.ne
          · exact absurd h him.ne
          · exact h
        rw [abs_of_neg hre, abs_of_neg him] at hs
        refine frequently_nhds_of_forall_add_smul u ⟨1, 1⟩ (lt_min (neg_pos.2 hre) (neg_pos.2 him))
          fun s hs0 hs1 => smoothModel_of_abs_lt ?_
        have h1 : (u + s • (⟨1, 1⟩ : ℂ)).re < 0 := by
          rw [add_smul_re]
          linarith [min_le_left (-u.re) (-u.im)]
        have h2 : (u + s • (⟨1, 1⟩ : ℂ)).im < 0 := by
          rw [add_smul_im]
          linarith [min_le_right (-u.re) (-u.im)]
        rw [abs_of_neg h1, abs_of_neg h2, add_smul_re, add_smul_im]
        linarith
      · refine frequently_nhds_of_forall_add_smul u ⟨0, 1⟩ one_pos fun s hs0 _ =>
          smoothModel_of_mul_neg ?_
        simp only [add_smul_re, add_smul_im, him, mul_zero, mul_one, add_zero, zero_add]
        exact mul_neg_of_neg_of_pos hre hs0
      · exact Filter.Eventually.frequently (by
          filter_upwards [(isOpen_lt (f := fun w : ℂ => w.re * w.im) (by fun_prop)
            continuous_const).mem_nhds (show u.re * u.im < 0 from mul_neg_of_neg_of_pos hre him)]
            with w hw
          exact smoothModel_of_mul_neg hw)
      · refine frequently_nhds_of_forall_add_smul u ⟨1, 0⟩ one_pos fun s hs0 _ =>
          smoothModel_of_mul_neg ?_
        simp only [add_smul_re, add_smul_im, hre, mul_zero, mul_one, add_zero, zero_add]
        exact mul_neg_of_pos_of_neg hs0 him
      · rw [hre, him] at hN
        norm_num at hN
      · refine frequently_nhds_of_forall_add_smul u ⟨-1, 0⟩ one_pos fun s hs0 _ =>
          smoothModel_of_mul_neg ?_
        simp only [add_smul_re, add_smul_im, hre, mul_zero, mul_neg, mul_one, add_zero, zero_add]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hs0) him
      · exact Filter.Eventually.frequently (by
          filter_upwards [(isOpen_lt (f := fun w : ℂ => w.re * w.im) (by fun_prop)
            continuous_const).mem_nhds (show u.re * u.im < 0 from mul_neg_of_pos_of_neg hre him)]
            with w hw
          exact smoothModel_of_mul_neg hw)
      · refine frequently_nhds_of_forall_add_smul u ⟨0, -1⟩ one_pos fun s hs0 _ =>
          smoothModel_of_mul_neg ?_
        simp only [add_smul_re, add_smul_im, him, mul_zero, mul_neg, mul_one, add_zero, zero_add]
        exact neg_lt_zero.2 (mul_pos hre hs0)
      · have hs : |u.re| + |u.im| = 1 := by
          rcases hu with ⟨-, h | h⟩ | ⟨h, -⟩
          · exact absurd h hre.ne'
          · exact absurd h him.ne'
          · exact h
        rw [abs_of_pos hre, abs_of_pos him] at hs
        refine frequently_nhds_of_forall_add_smul u ⟨-1, -1⟩ (lt_min hre him)
          fun s hs0 hs1 => smoothModel_of_abs_lt ?_
        have h1 : 0 < (u + s • (⟨-1, -1⟩ : ℂ)).re := by
          rw [add_smul_re]
          linarith [min_le_left u.re u.im]
        have h2 : 0 < (u + s • (⟨-1, -1⟩ : ℂ)).im := by
          rw [add_smul_im]
          linarith [min_le_right u.re u.im]
        rw [abs_of_pos h1, abs_of_pos h2, add_smul_re, add_smul_im]
        linarith
    -- an outer value occurs near `u`
    have hsign : (0 ≤ u.re ∧ 0 ≤ u.im) ∨ (u.re ≤ 0 ∧ u.im ≤ 0) := by
      rcases le_total 0 u.re with hre | hre <;> rcases le_total 0 u.im with him | him
      · exact Or.inl ⟨hre, him⟩
      · rcases hu with ⟨-, h | h⟩ | ⟨-, h⟩
        · exact Or.inr ⟨h.le, him⟩
        · exact Or.inl ⟨hre, h.ge⟩
        · have h1 : u.re * u.im = 0 :=
            le_antisymm (mul_nonpos_of_nonneg_of_nonpos hre him) (by linarith)
          rcases mul_eq_zero.1 h1 with h | h
          · exact Or.inr ⟨h.le, him⟩
          · exact Or.inl ⟨hre, h.ge⟩
      · rcases hu with ⟨-, h | h⟩ | ⟨-, h⟩
        · exact Or.inl ⟨h.ge, him⟩
        · exact Or.inr ⟨hre, h.le⟩
        · have h1 : u.re * u.im = 0 :=
            le_antisymm (mul_nonpos_of_nonpos_of_nonneg hre him) (by linarith)
          rcases mul_eq_zero.1 h1 with h | h
          · exact Or.inl ⟨h.ge, him⟩
          · exact Or.inr ⟨hre, h.le⟩
      · exact Or.inr ⟨hre, him⟩
    rcases hsign with ⟨hre, him⟩ | ⟨hre, him⟩
    · rw [abs_of_nonneg hre, abs_of_nonneg him] at hN
      exact isNumberingAt_of_line h0 hl ha.symm hmid
        (frequently_nhds_of_forall_add_smul u ⟨1, 1⟩ one_pos fun s hs0 _ =>
          smoothModel_of_pos (by rw [add_smul_re]; linarith) (by rw [add_smul_im]; linarith)
            (by rw [add_smul_re, add_smul_im]; linarith))
    · rw [abs_of_nonpos hre, abs_of_nonpos him] at hN
      exact isNumberingAt_of_line h0 hl hc.symm hmid
        (frequently_nhds_of_forall_add_smul u ⟨-1, -1⟩ one_pos fun s hs0 _ =>
          smoothModel_of_neg (by rw [add_smul_re]; linarith) (by rw [add_smul_im]; linarith)
            (by rw [add_smul_re, add_smul_im]; linarith))
  · refine isNumberingAt_of_notMem hu ?_
    by_cases h1 : |u.re| + |u.im| < 1
    · filter_upwards [(isOpen_lt (f := fun w : ℂ => |w.re| + |w.im|) (by fun_prop)
        continuous_const).mem_nhds h1] with w hw
      rw [(smoothModel_of_abs_lt hw).2, (smoothModel_of_abs_lt h1).2]
    by_cases h2 : u.re * u.im < 0
    · filter_upwards [(isOpen_lt (f := fun w : ℂ => w.re * w.im) (by fun_prop)
        continuous_const).mem_nhds h2] with w hw
      rw [(smoothModel_of_mul_neg hw).2, (smoothModel_of_mul_neg h2).2]
    rw [not_lt] at h1 h2
    have hre : u.re ≠ 0 := fun h => hu (Or.inl ⟨h1, Or.inl h⟩)
    have him : u.im ≠ 0 := fun h => hu (Or.inl ⟨h1, Or.inr h⟩)
    have hN : 1 < |u.re| + |u.im| :=
      lt_of_le_of_ne h1 fun h => hu (Or.inr ⟨h.symm, by linarith⟩)
    have hmul : 0 < u.re * u.im := lt_of_le_of_ne h2 (mul_ne_zero hre him).symm
    rcases lt_or_gt_of_ne hre with hre | hre
    · have him : u.im < 0 := by
        by_contra h
        exact absurd hmul (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hre.le (not_lt.1 h)))
      rw [abs_of_neg hre, abs_of_neg him] at hN
      have hopen : IsOpen {w : ℂ | w.re < 0 ∧ w.im < 0 ∧ 1 < -w.re - w.im} :=
        (isOpen_lt Complex.continuous_re continuous_const).and
          ((isOpen_lt Complex.continuous_im continuous_const).and
            (isOpen_lt continuous_const (by fun_prop)))
      filter_upwards [hopen.mem_nhds ⟨hre, him, by linarith⟩] with w hw
      rw [(smoothModel_of_neg hw.1 hw.2.1 hw.2.2).2, (smoothModel_of_neg hre him (by linarith)).2]
    · have him : 0 < u.im := by
        by_contra h
        exact absurd hmul (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hre.le (not_lt.1 h)))
      rw [abs_of_pos hre, abs_of_pos him] at hN
      have hopen : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ 1 < w.re + w.im} :=
        (isOpen_lt continuous_const Complex.continuous_re).and
          ((isOpen_lt continuous_const Complex.continuous_im).and
            (isOpen_lt continuous_const (by fun_prop)))
      filter_upwards [hopen.mem_nhds ⟨hre, him, hN⟩] with w hw
      rw [(smoothModel_of_pos hw.1 hw.2.1 hw.2.2).2, (smoothModel_of_pos hre him hN).2]

end smoothing

end MarkedSurface
