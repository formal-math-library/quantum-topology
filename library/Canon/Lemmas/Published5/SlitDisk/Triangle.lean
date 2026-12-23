/-
The images of the holomorphic triangles between a diameter and the circle.
-/
import Canon.Lemmas.Published5.BrokenRectangles
import Canon.Lemmas.Published5.SlitDisk.Map
import Canon.Lemmas.Published5.SlitDisk.Mobius
import Canon.Lemmas.Published5.SlitDisk.Winding

/-!
# Triangles between a diameter and the circle

A holomorphic triangle with one edge on the real line and the other two on the unit circle, which
runs once around the circle from `1` to `1`, is a bijection of the disk onto the disk without a
segment that ends at `1`.

## Main result

* `Published5.SlitDisk.exists_bijOn`.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Real

noncomputable section

namespace Published5

namespace SlitDisk

/-- The diameter of the unit disk on the real line. -/
def diameter : Set ℂ := {w | w.im = 0 ∧ ‖w‖ ≤ 1}

/-- The arc of the unit circle below the line through `1` of the slope `-y`. -/
def lowerArc (y : ℝ) : Set ℂ := {w | ‖w‖ = 1 ∧ w.im ≤ y * (1 - w.re)}

/-- The arc of the unit circle above the line through `1` of the slope `-y`. -/
def upperArc (y : ℝ) : Set ℂ := {w | ‖w‖ = 1 ∧ y * (1 - w.re) ≤ w.im}

variable {y : ℝ} {u : C(closedBall (0 : ℂ) 1, ℂ)}

/-- A disk with these edges winds once around the points off the diameter. -/
theorem hasWinding_of_isWhitneyTriangle
    (h : IsWhitneyTriangle diameter (lowerArc y) (upperArc y) 1 (circlePoint y) 1 u) {c : ℂ}
    (hc : ‖c‖ < 1) (hc' : c.im ≠ 0) :
    ModelDisk.HasWinding (fun z => diskExtension u z - c) 1 := by
  have he : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z =>
    StripDisc.diskExtension_apply z.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hs : 0 < √(1 + y ^ 2) := by positivity
  have hs2 : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs3 : |y| < √(1 + y ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  set r := √(1 + y ^ 2)
  set ν : ℂ := (y + I) / r with hν
  have hre : ν.re = y / r ∧ ν.im = 1 / r := by
    rw [hν, div_ofReal_re, div_ofReal_im]
    simp
  have hr0 : r ≠ 0 := hs.ne'
  have hn : ‖ν‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply, hre.1, hre.2]
    field_simp
    linarith
  refine hasWinding_sub ?_ hn (by rw [hre.2]; positivity) (fun z hz hz' => ?_)
    (fun z hz hz' => ?_) ⟨?_, ?_⟩ ?_ hc hc'
  · exact StripDisc.continuousOn_diskExtension.mono sphere_subset_closedBall
  · have := h4 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hz'
    rw [← he] at this
    exact this.1
  · have h5' := h5 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hz'
    have h6' := h6 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hz'
    rw [← he] at h5' h6'
    refine ⟨(le_total z.im 0).elim (fun h => (h5' h).1) fun h => (h6' h).1, fun h h0 => ?_,
      fun h h0 => ?_⟩
    · have h7 := (h6' h).2
      rw [h0, neg_re, neg_im, hre.1, hre.2] at h7
      have h8 := mul_le_mul_of_nonneg_right h7 hs.le
      field_simp at h8
      nlinarith [neg_abs_le y]
    · have h7 := (h5' h).2
      rw [h0, hre.1, hre.2] at h7
      have h8 := mul_le_mul_of_nonneg_right h7 hs.le
      field_simp at h8
      nlinarith [le_abs_self y]
  · exact (he topPoint).trans (h3 _ rfl)
  · exact (he bottomPoint).trans (h1 _ rfl)
  · have h7 : (y - I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have h8 : (r : ℂ) ^ 2 = (y + I) * (y - I) := by
      have : (r : ℂ) ^ 2 = 1 + y ^ 2 := by exact_mod_cast hs2
      rw [this]
      linear_combination I_sq
    have h9 := (he ⟨-1, by simp⟩).trans (h2 _ rfl)
    have h10 : (y + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    rw [h9, hν, div_pow, h8, circlePoint]
    field_simp

/-- **The image**: the disk with a slit on the diameter that ends at `1`. -/
theorem exists_bijOn
    (h : IsWhitneyTriangle diameter (lowerArc y) (upperArc y) 1 (circlePoint y) 1 u)
    (hu : DiffContOnCl ℂ (diskExtension u) (ball 0 1)) :
    ∃ m ∈ Ioo (-1 : ℝ) 1,
      BijOn (diskExtension u) (ball 0 1) (ball 0 1 \ (fun x : ℝ => (x : ℂ)) '' Icc m 1) ∧
        diskExtension u '' {z | ‖z‖ = 1 ∧ 0 ≤ z.re} = (fun x : ℝ => (x : ℂ)) '' Icc m 1 := by
  have he : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z =>
    StripDisc.diskExtension_apply z.2
  have hc : ContinuousOn (diskExtension u) (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hR : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → diskExtension u z ∈ diameter := fun z hz hz' => by
    have := h.2.2.2.1 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hz'
    rwa [← he] at this
  have hL : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖diskExtension u z‖ = 1 := fun z hz hz' => by
    rw [he ⟨z, mem_closedBall_zero_iff.2 hz.le⟩]
    exact (le_total z.im 0).elim (fun h0 => (h.2.2.2.2.1 _ hz hz' h0).1) fun h0 =>
      (h.2.2.2.2.2 _ hz hz' h0).1
  have hI : diskExtension u I = 1 ∧ diskExtension u (-I) = 1 :=
    ⟨(he topPoint).trans (h.2.2.1 _ rfl), (he bottomPoint).trans (h.1 _ rfl)⟩
  -- the values on the right arc
  obtain ⟨m, hm, himg⟩ : ∃ m ≤ 1, diskExtension u '' {z | ‖z‖ = 1 ∧ 0 ≤ z.re} =
      (fun x : ℝ => (x : ℂ)) '' Icc m 1 := by
    set g : ℝ → ℝ := fun t => (diskExtension u (Complex.exp (t * I))).re with hg
    have hπ : -(π / 2) ≤ π / 2 := ModelDisk.neg_pi_div_two_le_pi_div_two
    have hgc : ContinuousOn g (Icc (-(π / 2)) (π / 2)) := by
      refine continuous_re.comp_continuousOn (hc.comp (by fun_prop) fun t _ => ?_)
      rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]
    have hge : ∀ t ∈ Icc (-(π / 2)) (π / 2), diskExtension u (Complex.exp (t * I)) = g t ∧
        g t ≤ 1 := fun t ht => by
      have h1 := hR _ (norm_exp_ofReal_mul_I t) (by
        rw [exp_ofReal_mul_I_re]
        exact Real.cos_nonneg_of_mem_Icc ht)
      exact ⟨Complex.ext rfl h1.1, (re_le_norm _).trans h1.2⟩
    have h1 : g (π / 2) = 1 := by
      simp only [hg, ModelDisk.exp_pi_div_two_mul_I', hI.1, one_re]
    have h2 := hgc.image_Icc hπ
    have h3 : 1 ∈ g '' Icc (-(π / 2)) (π / 2) := ⟨_, right_mem_Icc.2 hπ, h1⟩
    have h4 : sSup (g '' Icc (-(π / 2)) (π / 2)) = 1 :=
      IsGreatest.csSup_eq ⟨h3, by rintro _ ⟨t, ht, rfl⟩; exact (hge t ht).2⟩
    rw [h4] at h2
    refine ⟨_, (h2 ▸ h3).1, ?_⟩
    rw [← h2]
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have h5 : Complex.exp (z.arg * I) = z := by
        rw [ModelDisk.exp_arg_mul_I (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)), hz, ofReal_one,
          div_one]
      have h6 := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hz')
      exact ⟨_, ⟨z.arg, h6, rfl⟩, (hge _ h6).1.symm.trans (by rw [h5])⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨_, ⟨norm_exp_ofReal_mul_I t, ?_⟩, (hge t ht).1⟩
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  have hb : BijOn (diskExtension u) (ball 0 1)
      (ball 0 1 \ (fun x : ℝ => (x : ℂ)) '' Icc m 1) := by
    have h1 := bijOn_of_hasWinding hu (fun z hz => ?_) fun c => hasWinding_of_isWhitneyTriangle h
    · convert h1 using 1
      rw [← himg]
      ext w
      refine and_congr_right fun hw => not_congr ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz.1, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        by_contra h2
        exact (mem_ball_zero_iff.1 hw).ne (hL z hz (not_le.1 h2).le)
    · rw [mem_sphere_zero_iff_norm] at hz
      exact (le_total 0 z.re).elim (fun h2 => (hR z hz h2).2) fun h2 => (hL z hz h2).le
  refine ⟨m, ⟨?_, hm.lt_of_ne fun h1 => ?_⟩, hb, himg⟩
  · by_contra! h1
    have h2 : IsPreconnected (Complex.im '' (ball 0 1 \ (fun x : ℝ => (x : ℂ)) '' Icc m 1)) := by
      rw [← hb.image_eq]
      exact (((convex_ball _ _).isPreconnected.image _
        (hc.mono ball_subset_closedBall))).image _ continuous_im.continuousOn
    have h3 : ∀ t : ℝ, |t| < 1 → t ≠ 0 →
        t ∈ Complex.im '' (ball 0 1 \ (fun x : ℝ => (x : ℂ)) '' Icc m 1) := fun t ht ht' => by
      refine ⟨t * I, ⟨by simpa using ht, ?_⟩, by simp⟩
      rintro ⟨x, -, hx⟩
      exact ht' (by simpa using (congrArg Complex.im hx).symm)
    obtain ⟨w, ⟨hw, hw'⟩, h0⟩ := h2.ordConnected.out (h3 (-(1 / 2)) (by norm_num [abs_lt])
      (by norm_num)) (h3 (1 / 2) (by norm_num [abs_lt]) (by norm_num))
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2))
    have h4 := abs_lt.1 ((abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
    exact hw' ⟨w.re, ⟨h1.trans h4.1.le, h4.2.le⟩, Complex.ext rfl h0.symm⟩
  · have h2 : (ball 0 1 \ (fun x : ℝ => (x : ℂ)) '' Icc m 1) = ball 0 1 := by
      rw [h1, Icc_self, image_singleton, sdiff_eq_left, disjoint_singleton_right]
      simp
    rw [h2] at hb
    obtain ⟨a, c, ha, -, hac⟩ := exists_eq_blaschke_of_bijOn hu.differentiableOn hb
    have h3 := hac.of_subset_closure hc (continuousOn_const.mul
      (diffContOnCl_blaschke ha).continuousOn_ball) ball_subset_closedBall
      (closure_ball _ one_ne_zero).ge
    have h4 := (h3 topPoint.2).symm.trans hI.1
    have h5 := (h3 bottomPoint.2).symm.trans hI.2
    have h6 : c ≠ 0 := fun h => by simp [h] at h4
    have h7 := injOn_blaschke ha topPoint.2 bottomPoint.2 (mul_left_cancel₀ h6 (h4.trans h5.symm))
    have h8 := congrArg Complex.im h7
    norm_num [topPoint, bottomPoint] at h8

end SlitDisk

end Published5
