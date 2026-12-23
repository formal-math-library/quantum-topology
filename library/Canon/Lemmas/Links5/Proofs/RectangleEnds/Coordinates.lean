/-
Changes of coordinates at the vertices of a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily
import Canon.Published5.RectangleEnds

/-!
# Coordinates at the vertices

The automorphisms of the disc that put a vertex of a rectangle on top differ from those of the
published limits, after a translation far along the strip, by little from another translation.

## Main results

* `Links5.norm_sub_le_halfPlanePoint`: points of the disc and of the half plane.
-/

open Set Filter Metric Topology FloerAnalysis HeegaardFloer
open Complex (I)
open scoped Real

noncomputable section

namespace Links5

/-- Points of the disc are at most twice as far apart as those of the half plane. -/
theorem norm_sub_le_halfPlanePoint {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z - w‖ ≤ 2 * ‖halfPlanePoint z - halfPlanePoint w‖ := by
  have hne : ∀ {z : ℂ}, ‖z‖ < 1 → 1 - I * z ≠ 0 := fun hz =>
    one_sub_I_mul_ne_zero fun h => by simp [h] at hz
  have h2 : ∀ {z : ℂ}, ‖z‖ < 1 → ‖1 - I * z‖ ≤ 2 := fun {z} hz => by
    have := norm_sub_le 1 (I * z)
    rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this
    linarith
  have e : z - w = (halfPlanePoint w - halfPlanePoint z) * ((1 - I * z) * (1 - I * w)) / 2 := by
    rw [halfPlanePoint, halfPlanePoint, div_sub_div _ _ (hne hw) (hne hz),
      mul_comm (1 - I * z) (1 - I * w), div_mul_cancel₀ _ (mul_ne_zero (hne hw) (hne hz))]
    linear_combination (z - w) * Complex.I_mul_I
  rw [e, norm_div, norm_mul, norm_mul, norm_sub_rev, Complex.norm_ofNat, div_le_iff₀ two_pos]
  have := mul_le_mul (h2 hz) (h2 hw) (norm_nonneg _) zero_le_two
  nlinarith [norm_nonneg (halfPlanePoint z - halfPlanePoint w)]

/-- Maps of the disc are close when their points in the half plane are. -/
theorem dist_le_of_halfPlanePoint {A B : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} {ε : ℝ}
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ‖(A z : ℂ)‖ < 1 ∧ ‖(B z : ℂ)‖ < 1 ∧
      ‖halfPlanePoint (A z) - halfPlanePoint (B z)‖ ≤ ε) (z : closedBall (0 : ℂ) 1) :
    dist (A z) (B z) ≤ 2 * ε := by
  have hd : Dense {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
    refine Subtype.dense_iff.2 fun z hz => ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
    refine closure_mono (fun w hw => ?_) hz
    exact ⟨⟨w, ball_subset_closedBall hw⟩, by simpa using hw, rfl⟩
  refine closure_minimal (t := {z | dist (A z) (B z) ≤ 2 * ε}) (fun z hz => ?_)
    (isClosed_le (A.continuous.dist B.continuous) continuous_const) (hd z)
  obtain ⟨h1, h2, h3⟩ := h z hz
  show dist (A z : ℂ) (B z) ≤ 2 * ε
  rw [dist_eq_norm]
  exact (norm_sub_le_halfPlanePoint h1 h2).trans (by linarith)

/-! ### The points of the half plane of interior points -/

/-- The points of the half plane are not real. -/
theorem halfPlanePoint_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (a : ℝ) : halfPlanePoint z - a ≠ 0 :=
  fun h => (im_halfPlanePoint_pos hz).ne' (by rw [sub_eq_zero.1 h, Complex.ofReal_im])

/-- A turn. -/
theorem turnMap_interior (k : ℝ) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(turnMap k z : ℂ)‖ < 1 ∧
      halfPlanePoint (turnMap k z) = 1 - (Real.exp (-(π * k)) : ℂ) / halfPlanePoint z :=
  ⟨norm_rectangleTurn_lt k hz, (halfPlanePoint_rectangleTurn k hz.le (fun e => by simp [e] at hz)
    fun e => by simp [e] at hz).2⟩

/-- A translation. -/
theorem diskShift_interior (c : ℝ) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(diskShift c z : ℂ)‖ < 1 ∧
      halfPlanePoint (diskShift c z) = (Real.exp (-(π * c)) : ℂ) * halfPlanePoint z :=
  ⟨norm_stripShift_lt c hz, halfPlanePoint_stripShift c hz.le⟩

/-- The rotation of the disc by a quarter turn. -/
def quarterMap : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩

/-- A quarter turn. -/
theorem quarterMap_interior {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(quarterMap z : ℂ)‖ < 1 ∧
      halfPlanePoint (quarterMap z) = (1 + halfPlanePoint z) / (1 - halfPlanePoint z) := by
  refine ⟨by simpa [quarterMap] using hz, (halfPlanePoint_I_mul (fun e => ?_) fun e => ?_).2⟩ <;>
    simp [e] at hz

/-- A half turn. -/
theorem negDisk_interior {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(Duality.negDisk z : ℂ)‖ < 1 ∧ halfPlanePoint (Duality.negDisk z) = -1 / halfPlanePoint z := by
  refine ⟨by simpa [Duality.negDisk] using hz, halfPlanePoint_neg (fun e => ?_) fun e => ?_⟩ <;>
    simp [e] at hz

/-! ### The vertices on top -/

/-- The coordinates of the published limits at the first three vertices, seen from the readings with
the vertex on top. -/
def vertexFrame (h : ℝ) : Fin 3 → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ![vertexTurn 0 h, quarterMap.comp (vertexTurn 1 h),
    quarterMap.comp ((diskShift (-h)).comp (vertexTurn 2 h))]

/-- In the half plane it is `ζ ↦ b - a / ζ`. -/
theorem vertexFrame_interior {h : ℝ} (hh : 0 < h) (m : Fin 3) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : ‖(vertexFrame h m z : ℂ)‖ < 1 ∧
      halfPlanePoint (vertexFrame h m z) =
        (![1, (1 + Real.exp (-(π * h))) / (1 - Real.exp (-(π * h))), 1] m : ℝ) -
          (![1 - Real.exp (-(π * h)), 2 * Real.exp (-(π * h)) / (1 - Real.exp (-(π * h))),
            2] m : ℝ) / halfPlanePoint z := by
  have hq := exp_neg_pi_mul_lt_one hh
  have hq0 := Real.exp_pos (-(π * h))
  have hk := exp_neg_dualHeight hh
  have hs : Real.exp (-(π * -h)) = 1 / Real.exp (-(π * h)) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  have a1 := turnMap_interior (dualHeight h) hz
  rw [hk] at a1
  have b1 := turnMap_interior h hz
  have b2 := turnMap_interior (dualHeight h) b1.1
  have c2 := turnMap_interior h a1.1
  have c3 := turnMap_interior (dualHeight h) c2.1
  rw [hk] at b2 c3
  set q := Real.exp (-(π * h))
  have H0 := halfPlanePoint_sub_ne_zero hz 0
  have H1 := halfPlanePoint_sub_ne_zero hz 1
  have Hq := halfPlanePoint_sub_ne_zero hz q
  have Hk := halfPlanePoint_sub_ne_zero hz (1 - q)
  have h1q : (1 : ℂ) - q ≠ 0 := by exact_mod_cast (sub_pos.2 hq).ne'
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  push_cast at H0 H1 Hq Hk a1 b1 b2 c2 c3
  rw [sub_zero] at H0
  fin_cases m
  · simpa [vertexFrame, vertexTurn] using a1
  · have d := quarterMap_interior b2.1
    refine ⟨d.1, d.2.trans ?_⟩
    have e : halfPlanePoint (turnMap (dualHeight h) (turnMap h z)) =
        q * (halfPlanePoint z - 1) / (halfPlanePoint z - q) := by
      rw [b2.2, b1.2, one_sub_div H0, div_div_eq_mul_div, one_sub_div Hq]
      ring
    have e1 : (1 : ℂ) - halfPlanePoint (turnMap (dualHeight h) (turnMap h z)) =
        (1 - q) * halfPlanePoint z / (halfPlanePoint z - q) := by
      rw [e, one_sub_div Hq]
      ring
    have e2 : (1 : ℂ) + halfPlanePoint (turnMap (dualHeight h) (turnMap h z)) =
        ((1 + q) * halfPlanePoint z - 2 * q) / (halfPlanePoint z - q) := by
      rw [e, one_add_div Hq]
      ring
    rw [e1, e2, div_div_div_cancel_right₀ Hq]
    simp
    field_simp
  · have d := quarterMap_interior (diskShift_interior (-h) c3.1).1
    refine ⟨d.1, d.2.trans ?_⟩
    have e : (Real.exp (-(π * -h)) : ℂ) * halfPlanePoint (turnMap (dualHeight h) (turnMap h
        (turnMap (dualHeight h) z))) = -1 / (halfPlanePoint z - 1) := by
      rw [c3.2, c2.2, a1.2, one_sub_div H0, div_div_eq_mul_div, one_sub_div Hk, div_div_eq_mul_div,
        show halfPlanePoint z - (1 - q) - q * halfPlanePoint z = (1 - q) * (halfPlanePoint z - 1) by
          ring, mul_div_mul_left _ _ h1q, one_sub_div H1, hs]
      push_cast
      field_simp
      ring
    rw [(diskShift_interior (-h) c3.1).2, e, one_add_div H1, one_sub_div H1,
      div_div_div_cancel_right₀ H1]
    simp
    field_simp
    ring

/-- Rotating back. -/
def quarterBack : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨-I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩

/-- The coordinates in which the published limits are read at the first three vertices. -/
def limitFrame (h : ℝ) : Fin 3 → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ![ContinuousMap.id _, quarterBack, (diskShift h).comp quarterBack]

/-- A quarter turn back and forth. -/
theorem quarterBack_quarterMap (z : closedBall (0 : ℂ) 1) : quarterBack (quarterMap z) = z :=
  Subtype.ext (by
    show -I * (I * z) = z
    linear_combination (-z : ℂ) * Complex.I_mul_I)

/-- A quarter turn forth and back. -/
theorem quarterMap_quarterBack (z : closedBall (0 : ℂ) 1) : quarterMap (quarterBack z) = z :=
  Subtype.ext (by
    show I * (-I * z) = z
    linear_combination (-z : ℂ) * Complex.I_mul_I)

/-- Translations are inverse to each other. -/
theorem diskShift_diskShift_neg (h : ℝ) (z : closedBall (0 : ℂ) 1) :
    diskShift h (diskShift (-h) z) = z := by
  rw [← ContinuousMap.comp_apply, ← diskShift_add, add_neg_cancel, diskShift_zero]
  rfl

/-- The two coordinates together put the vertex on top. -/
theorem limitFrame_vertexFrame (h : ℝ) (m : Fin 3) (z : closedBall (0 : ℂ) 1) :
    limitFrame h m (vertexFrame h m z) = vertexTurn m.castSucc h z := by
  fin_cases m
  · rfl
  · exact quarterBack_quarterMap _
  · exact (congrArg (diskShift h) (quarterBack_quarterMap _)).trans (diskShift_diskShift_neg h _)

/-- The coordinates reach every point. -/
theorem surjective_vertexFrame (h : ℝ) (m : Fin 3) : Function.Surjective (vertexFrame h m) := by
  have h1 : Function.Surjective quarterMap := fun z => ⟨_, quarterMap_quarterBack z⟩
  have h2 : Function.Surjective (diskShift (-h)) := fun z => ⟨diskShift h z, by
    simpa using diskShift_diskShift_neg (-h) z⟩
  fin_cases m
  · exact surjective_vertexTurn 0 h
  · exact h1.comp (surjective_vertexTurn 1 h)
  · exact h1.comp (h2.comp (surjective_vertexTurn 2 h))

/-- The coordinates depend continuously on the height. -/
theorem continuousAt_vertexFrame {h : ℝ} (hh : 0 < h) (m : Fin 3) :
    ContinuousAt (fun h => vertexFrame h m) h := by
  have h1 := fun m => (continuousOn_vertexTurn m).continuousAt (Ioi_mem_nhds hh)
  have h2 : ContinuousAt (fun h => diskShift (-h)) h :=
    (continuous_diskShift.comp continuous_neg).continuousAt
  fin_cases m
  · exact h1 0
  · exact continuousAt_const.compCM (h1 1)
  · exact continuousAt_const.compCM (h2.compCM (h1 2))

/-- **Far along the strip the coordinates are translations**, up to a half turn. -/
theorem exists_vertexFrame_close {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    (m : Fin 3) : ∃ (c : ℕ → ℝ) (c₀ : ℝ), Tendsto c atTop (𝓝 c₀) ∧
      ∀ r : ℕ → ℝ, Tendsto r atTop atTop → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z,
        dist (diskShift (r n) (vertexFrame (h n) m z))
          (diskShift (r n - c n) (Duality.negDisk z)) ≤ ε := by
  have hq := exp_neg_pi_mul_lt_one hh₀
  have hq0 := Real.exp_pos (-(π * h₀))
  have hq1 : 1 - Real.exp (-(π * h₀)) ≠ 0 := (sub_pos.2 hq).ne'
  set a : ℝ → ℝ := fun h =>
    ![1 - Real.exp (-(π * h)), 2 * Real.exp (-(π * h)) / (1 - Real.exp (-(π * h))), 2] m
  set b : ℝ → ℝ := fun h =>
    ![1, (1 + Real.exp (-(π * h))) / (1 - Real.exp (-(π * h))), 1] m
  have ha : 0 < a h₀ ∧ ContinuousAt a h₀ := by
    fin_cases m
    · exact ⟨sub_pos.2 hq, by simp only [a]; fun_prop⟩
    · exact ⟨div_pos (by positivity) (sub_pos.2 hq),
        ContinuousAt.div (by fun_prop) (by fun_prop) hq1⟩
    · exact ⟨two_pos, continuousAt_const⟩
  have hb : ContinuousAt b h₀ := by
    fin_cases m
    · exact continuousAt_const
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) hq1
    · exact continuousAt_const
  refine ⟨fun n => Real.log (a (h n)) / π, Real.log (a h₀) / π,
    ((Real.continuousAt_log ha.1.ne').tendsto.comp (ha.2.tendsto.comp hh)).div_const π,
    fun r hr ε hε => ?_⟩
  have hlim : Tendsto (fun n => 2 * (Real.exp (-(π * r n)) * |b (h n)|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.exp (-(π * r n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hr.const_mul_atTop Real.pi_pos)
    simpa using (h1.mul (hb.tendsto.comp hh).abs).const_mul 2
  filter_upwards [hlim.eventually_le_const hε, hh.eventually_const_lt hh₀,
    (ha.2.tendsto.comp hh).eventually_const_lt ha.1] with n hn hpos han z
  refine (dist_le_of_halfPlanePoint (A := (diskShift (r n)).comp (vertexFrame (h n) m))
    (B := (diskShift (r n - Real.log (a (h n)) / π)).comp Duality.negDisk)
    (fun z hz => ?_) z).trans hn
  replace han : 0 < a (h n) := han
  obtain ⟨f1, f2⟩ := vertexFrame_interior hpos m hz
  replace f2 : _ = (b (h n) : ℂ) - a (h n) / halfPlanePoint z := f2
  obtain ⟨g1, g2⟩ := negDisk_interior hz
  obtain ⟨i1, i2⟩ := diskShift_interior (r n) f1
  obtain ⟨j1, j2⟩ := diskShift_interior (r n - Real.log (a (h n)) / π) g1
  refine ⟨i1, j1, ?_⟩
  have e : Real.exp (-(π * (r n - Real.log (a (h n)) / π))) = Real.exp (-(π * r n)) * a (h n) := by
    rw [show -(π * (r n - Real.log (a (h n)) / π)) = -(π * r n) + Real.log (a (h n)) by
      field_simp
      ring, Real.exp_add, Real.exp_log han]
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, i2, j2, f2, g2, e,
    show (Real.exp (-(π * r n)) : ℂ) * ((b (h n) : ℂ) - a (h n) / halfPlanePoint z) -
      ((Real.exp (-(π * r n)) * a (h n) : ℝ) : ℂ) * (-1 / halfPlanePoint z) =
        ((Real.exp (-(π * r n)) * b (h n) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]

/-! ### Flat rectangles -/

/-- The published dual height of a rectangle of height `h`. -/
theorem exp_neg_published_dualHeight {h : ℝ} (hh : 0 < h) :
    Real.exp (-(π * Published5.dualHeight h)) =
      (1 - Real.exp (-(π * h))) / (1 + Real.exp (-(π * h))) := by
  have e := tanh_eq_one_sub_exp (π * h / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  have hq := exp_neg_pi_mul_lt_one hh
  have hpos : 0 < Real.tanh (π * h / 2) := by
    rw [e]
    exact div_pos (sub_pos.2 hq) (by positivity)
  rw [← e, Published5.dualHeight, show -(π * (-Real.log (Real.tanh (π * h / 2)) / π)) =
    Real.log (Real.tanh (π * h / 2)) by field_simp, Real.exp_log hpos]

/-- Both dual heights tend to infinity when the height tends to zero. -/
theorem tendsto_published_dualHeight_iff {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) :
    Tendsto (fun n => Published5.dualHeight (h n)) atTop atTop ↔
      Tendsto (fun n => dualHeight (h n)) atTop atTop := by
  have key : ∀ d : ℕ → ℝ, Tendsto d atTop atTop ↔
      Tendsto (fun n => Real.exp (-(π * d n))) atTop (𝓝 0) := fun d => by
    rw [Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff,
      tendsto_const_mul_atTop_of_pos Real.pi_pos]
  rw [key, key]
  simp only [exp_neg_published_dualHeight (hh _), exp_neg_dualHeight (hh _)]
  have h1 := fun n => sub_pos.2 (exp_neg_pi_mul_lt_one (hh n))
  have h2 := fun n => Real.exp_pos (-(π * h n))
  constructor
  · intro h
    refine squeeze_zero (fun n => (h1 n).le) (fun n => ?_) (by simpa using h.const_mul 2)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith [h2 n])]
    nlinarith [h1 n, h2 n]
  · exact squeeze_zero (fun n => div_nonneg (h1 n).le (by linarith [h2 n]))
      fun n => div_le_self (h1 n).le (by linarith [h2 n])

/-- **For flat rectangles the coordinates of the published limits are those of the turned
rectangle**, up to an error that tends to zero. -/
theorem eventually_flat_close {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hd : Tendsto (fun n => dualHeight (h n)) atTop atTop) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z,
      dist (diskShift (Published5.dualHeight (h n)) (quarterMap (turnMap (dualHeight (h n)) z)))
        z ≤ ε := by
  intro ε hε
  have hx : Tendsto (fun n => Real.exp (-(π * dualHeight (h n)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hd.const_mul_atTop Real.pi_pos)
  simp only [exp_neg_dualHeight (hh _)] at hx
  have hq : Tendsto (fun n => Real.exp (-(π * h n))) atTop (𝓝 1) := by
    simpa using hx.const_sub 1
  have hs : Tendsto (fun n => -Real.log (2 / (1 + Real.exp (-(π * h n)))) / π) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 / (1 + Real.exp (-(π * h n)))) atTop (𝓝 (2 / (1 + 1))) :=
      tendsto_const_nhds.div (hq.const_add 1) (by norm_num)
    rw [one_add_one_eq_two, div_self two_ne_zero] at h1
    simpa using (((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg).div_const π
  have hs' := Metric.tendsto_nhds.1 ((continuous_diskShift.tendsto' 0 _ diskShift_zero).comp hs)
    (ε / 2) (half_pos hε)
  filter_upwards [hs', hx.eventually_le_const (show 0 < ε / 4 by positivity)] with n h1 h2 z
  have hp := Real.exp_pos (-(π * h n))
  have hlt := exp_neg_pi_mul_lt_one (hh n)
  have e1 : Real.exp (-(π * (-Real.log (2 / (1 + Real.exp (-(π * h n)))) / π))) =
      2 / (1 + Real.exp (-(π * h n))) := by
    rw [show -(π * (-Real.log (2 / (1 + Real.exp (-(π * h n)))) / π)) =
      Real.log (2 / (1 + Real.exp (-(π * h n)))) by field_simp, Real.exp_log (by positivity)]
  have h3 := dist_le_of_halfPlanePoint (A := (diskShift (Published5.dualHeight (h n))).comp
    (quarterMap.comp (turnMap (dualHeight (h n)))))
    (B := diskShift (-Real.log (2 / (1 + Real.exp (-(π * h n)))) / π))
    (ε := 1 - Real.exp (-(π * h n))) (fun z hz => ?_) z
  · have h4 := (ContinuousMap.dist_apply_le_dist (f := diskShift
      (-Real.log (2 / (1 + Real.exp (-(π * h n)))) / π)) (g := ContinuousMap.id _) z).trans h1.le
    have h5 := dist_triangle (diskShift (Published5.dualHeight (h n)) (quarterMap
      (turnMap (dualHeight (h n)) z))) (diskShift
        (-Real.log (2 / (1 + Real.exp (-(π * h n)))) / π) z) z
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at h3 h4
    linarith
  · obtain ⟨a1, a2⟩ := turnMap_interior (dualHeight (h n)) hz
    obtain ⟨b1, b2⟩ := quarterMap_interior a1
    obtain ⟨c1, c2⟩ := diskShift_interior (Published5.dualHeight (h n)) b1
    obtain ⟨d1, d2⟩ := diskShift_interior (-Real.log (2 / (1 + Real.exp (-(π * h n)))) / π) hz
    refine ⟨c1, d1, ?_⟩
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, c2, b2, a2, d2, e1,
      exp_neg_published_dualHeight (hh n), exp_neg_dualHeight (hh n)]
    have H0 := halfPlanePoint_sub_ne_zero hz 0
    rw [Complex.ofReal_zero, sub_zero] at H0
    set q := Real.exp (-(π * h n))
    have h1q : (1 : ℂ) - q ≠ 0 := by exact_mod_cast (sub_pos.2 hlt).ne'
    have h1q' : (1 : ℂ) + q ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + q ≠ 0)
    have e2 : (((1 - q) / (1 + q) : ℝ) : ℂ) * ((1 + (1 - ((1 - q : ℝ) : ℂ) / halfPlanePoint z)) /
        (1 - (1 - ((1 - q : ℝ) : ℂ) / halfPlanePoint z))) - ((2 / (1 + q) : ℝ) : ℂ) *
          halfPlanePoint z = ((-((1 - q) / (1 + q)) : ℝ) : ℂ) := by
      push_cast
      rw [sub_sub_cancel]
      field_simp
      ring
    rw [e2, Complex.norm_real, norm_neg, Real.norm_of_nonneg
      (div_nonneg (sub_pos.2 hlt).le (by positivity))]
    exact div_le_self (sub_pos.2 hlt).le (by linarith)

end Links5

end
