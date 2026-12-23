/-
Opening a slit across the core of a tube.
-/
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Real.Sqrt

/-!
# Pushing a slit onto a half circle

In the disc coordinate of a tube the segment from `-i` to `i` is pushed horizontally onto the
right or the left half of the unit circle, by a move which is the identity off the open box
`|Re w| < 2`, `|Im w| < 1`.  Carried by the tube it is an injective continuous map of the
manifold to itself.  The right push takes the closed right half of the box onto its part off the
open unit disc, the left push does the same on the left.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.slitPush`: the move of the plane.
* `TopologicalFour.SolvableAlgebraic.one_le_norm_slitPush`,
  `TopologicalFour.SolvableAlgebraic.exists_slitPush_eq`: where it takes the two halves.
* `TopologicalFour.SolvableAlgebraic.tubePush`: the move of the manifold.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- The half width of the unit disc at height `y`, zero outside. -/
def slitWidth (y : ℝ) : ℝ := √(max 0 (1 - y ^ 2))

/-- The half width is between zero and one. -/
theorem slitWidth_mem_Icc (y : ℝ) : slitWidth y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (max_le zero_le_one (by nlinarith [sq_nonneg y]))⟩

/-- The square of the half width at a height of the disc. -/
theorem slitWidth_sq {y : ℝ} (hy : |y| ≤ 1) : slitWidth y ^ 2 = 1 - y ^ 2 := by
  have h : 0 ≤ 1 - y ^ 2 := by nlinarith [(abs_le.1 hy).1, (abs_le.1 hy).2]
  rw [slitWidth, max_eq_right h, Real.sq_sqrt h]

/-- The half width vanishes off the open interval. -/
theorem slitWidth_eq_zero {y : ℝ} (hy : 1 ≤ |y|) : slitWidth y = 0 := by
  have h : 1 - y ^ 2 ≤ 0 := by nlinarith [sq_abs y]
  simp [slitWidth, max_eq_left h]

/-- The half width is positive in the open interval. -/
theorem slitWidth_pos {y : ℝ} (hy : |y| < 1) : 0 < slitWidth y :=
  Real.sqrt_pos.2 (lt_max_of_lt_right (by nlinarith [sq_abs y, abs_nonneg y]))

/-- The horizontal move by `σ` times the tapered half width. -/
def slitPush (σ : ℝ) (w : ℂ) : ℂ :=
  ⟨w.re + σ * (slitWidth w.im * max 0 (1 - |w.re| / 2)), w.im⟩

/-- The height is kept. -/
@[simp] theorem im_slitPush (σ : ℝ) (w : ℂ) : (slitPush σ w).im = w.im := rfl

/-- The horizontal coordinate of the move. -/
theorem re_slitPush (σ : ℝ) (w : ℂ) :
    (slitPush σ w).re = w.re + σ * (slitWidth w.im * max 0 (1 - |w.re| / 2)) := rfl

/-- The move is continuous. -/
theorem continuous_slitPush (σ : ℝ) : Continuous (slitPush σ) := by
  refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ Complex.continuous_im)
  unfold slitWidth
  fun_prop

/-- The open box outside which nothing moves. -/
def slitBox : Set ℂ := {w | |w.re| < 2 ∧ |w.im| < 1}

/-- The closure of the box. -/
def slitBoxClosed : Set ℂ := {w | |w.re| ≤ 2 ∧ |w.im| ≤ 1}

/-- The box lies in its closure. -/
theorem slitBox_subset : slitBox ⊆ slitBoxClosed := fun _ h => ⟨h.1.le, h.2.le⟩

/-- The closed box is compact. -/
theorem isCompact_slitBoxClosed : IsCompact slitBoxClosed := by
  refine ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
      Complex.equivRealProdCLM.symm.continuous |>.of_isClosed_subset ?_ fun w hw => ?_
  · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  · exact ⟨(w.re, w.im), ⟨abs_le.1 hw.1, abs_le.1 hw.2⟩, Complex.ext (by simp) (by simp)⟩

/-- Nothing moves off the open box. -/
theorem slitPush_of_notMem (σ : ℝ) {w : ℂ} (hw : w ∉ slitBox) : slitPush σ w = w := by
  refine Complex.ext ?_ rfl
  rw [re_slitPush]
  rcases not_and_or.1 hw with h | h
  · rw [max_eq_left (by linarith [not_lt.1 h])]
    ring
  · rw [slitWidth_eq_zero (not_lt.1 h)]
    ring

/-- The move keeps the open box. -/
theorem slitPush_mem_slitBox {σ : ℝ} (hσ : |σ| = 1) {w : ℂ} (hw : w ∈ slitBox) :
    slitPush σ w ∈ slitBox := by
  refine ⟨?_, by simpa using hw.2⟩
  obtain ⟨h0, h1⟩ := slitWidth_mem_Icc w.im
  have hm : 0 ≤ 1 - |w.re| / 2 := by linarith [hw.1]
  rw [re_slitPush, max_eq_right hm]
  calc _ ≤ |w.re| + |σ * (slitWidth w.im * (1 - |w.re| / 2))| := abs_add_le _ _
    _ ≤ |w.re| + 1 * (1 - |w.re| / 2) := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (mul_nonneg h0 hm)]
      gcongr
    _ < 2 := by linarith [hw.1]

/-- The move is injective. -/
theorem slitPush_injective {σ : ℝ} (hσ : |σ| = 1) : Injective (slitPush σ) := by
  intro w w' h
  have hi : w.im = w'.im := (congrArg Complex.im h :)
  refine Complex.ext ?_ hi
  have hr := congrArg Complex.re h
  rw [re_slitPush, re_slitPush, hi] at hr
  set s := slitWidth w'.im
  obtain ⟨h0, h1⟩ := slitWidth_mem_Icc w'.im
  have hlip : |max 0 (1 - |w.re| / 2) - max 0 (1 - |w'.re| / 2)| ≤ |w.re - w'.re| / 2 := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - |w.re| / 2 - (1 - |w'.re| / 2) = -((|w.re| - |w'.re|) / 2) by ring, abs_neg,
      abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) zero_le_two
  have h2 : |w.re - w'.re| ≤ 1 * (|w.re - w'.re| / 2) := by
    calc |w.re - w'.re|
        = |σ * (s * (max 0 (1 - |w'.re| / 2) - max 0 (1 - |w.re| / 2)))| :=
          congrArg abs (by linarith)
      _ ≤ 1 * (|w.re - w'.re| / 2) := by
          rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg h0, abs_sub_comm]
          exact mul_le_mul h1 hlip (abs_nonneg _) zero_le_one
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))

/-- The push to its side takes a closed half of the box, and everything off the box, out of the
open disc. -/
theorem one_le_norm_slitPush {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ}
    (hw : w ∈ slitBox → 0 ≤ σ * w.re) (hout : w ∉ slitBox → 1 ≤ ‖w‖) :
    1 ≤ ‖slitPush σ w‖ := by
  by_cases hb : w ∈ slitBox
  swap
  · rw [slitPush_of_notMem σ hb]
    exact hout hb
  obtain ⟨h0, h1⟩ := slitWidth_mem_Icc w.im
  have hp := hw hb
  have hx : |w.re| = σ * w.re := by
    rcases hσ with rfl | rfl <;> simp at hp ⊢ <;> assumption
  have hm : 0 ≤ 1 - |w.re| / 2 := by linarith [hb.1]
  have hge : slitWidth w.im ≤ |(slitPush σ w).re| := by
    have e : σ * (slitPush σ w).re = |w.re| + slitWidth w.im * (1 - |w.re| / 2) := by
      rw [re_slitPush, max_eq_right hm, hx]
      rcases hσ with rfl | rfl <;> ring
    have : slitWidth w.im ≤ σ * (slitPush σ w).re := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg w.re), abs_nonneg w.re]
    exact this.trans ((le_abs_self _).trans_eq (by rcases hσ with rfl | rfl <;> simp))
  rw [Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply, im_slitPush]
  nlinarith [slitWidth_sq hb.2.le, sq_abs (slitPush σ w).re, mul_self_le_mul_self h0 hge]

/-- Every point of the box off the open disc comes from the half on its side. -/
theorem exists_slitPush_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : w ∈ slitBox)
    (hn : 1 ≤ ‖w‖) (hside : 0 ≤ σ * w.re) :
    ∃ z : ℂ, z ∈ slitBox ∧ 0 ≤ σ * z.re ∧ slitPush σ z = w := by
  obtain ⟨h0, h1⟩ := slitWidth_mem_Icc w.im
  set s := slitWidth w.im
  have hx : |w.re| = σ * w.re := by
    rcases hσ with rfl | rfl <;> simp at hside ⊢ <;> assumption
  have hs : s ≤ |w.re| := by
    rw [Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply] at hn
    exact (sq_le_sq₀ h0 (abs_nonneg _)).1 (by rw [slitWidth_sq hw.2.le, sq_abs]; nlinarith)
  have hd : (0 : ℝ) < 1 - s / 2 := by linarith
  set a := (|w.re| - s) / (1 - s / 2)
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hd.le
  have ha2 : a < 2 := by
    rw [div_lt_iff₀ hd]
    linarith [hw.1]
  have haa : |σ * a| = a := by
    rcases hσ with rfl | rfl <;> simp [abs_of_nonneg ha0]
  refine ⟨⟨σ * a, w.im⟩, ⟨by rw [haa]; exact ha2, hw.2⟩, ?_, Complex.ext ?_ rfl⟩
  · show 0 ≤ σ * (σ * a)
    rcases hσ with rfl | rfl <;> simpa using ha0
  · rw [re_slitPush]
    show σ * a + σ * (s * max 0 (1 - |σ * a| / 2)) = w.re
    rw [haa, max_eq_right (by linarith)]
    have e : a * (1 - s / 2) = |w.re| - s := div_mul_cancel₀ _ hd.ne'
    rcases hσ with rfl | rfl <;> linarith

/-! ### The move of the manifold -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} (T : Knot.Tube L)

/-- The push carried by the tube. -/
def tubePush (σ : ℝ) : M → M :=
  extend (T.circleMap 0) (fun x => T.circleMap 0 (x.1, slitPush σ x.2)) id

/-- The push at a point of the tube. -/
theorem tubePush_apply (σ t : ℝ) (w : ℂ) :
    tubePush T σ (T 0 (t, w)) = T 0 (t, slitPush σ w) := by
  rw [← T.circleMap_coe, tubePush, (T.injective_circleMap 0).extend_apply, T.circleMap_coe]

/-- Nothing moves off the open box of the tube. -/
theorem tubePush_of_notMem (σ : ℝ) {x : M} (hx : x ∉ T 0 '' (univ ×ˢ slitBox)) :
    tubePush T σ x = x := by
  by_cases h : x ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    rw [tubePush_apply, slitPush_of_notMem σ fun hw => hx ⟨(t, w), ⟨mem_univ _, hw⟩, rfl⟩]
  · exact extend_apply' _ _ _ (T.range_circleMap 0 ▸ h : x ∉ range (T.circleMap 0))

/-- The push is injective. -/
theorem tubePush_injective {σ : ℝ} (hσ : |σ| = 1) : Injective (tubePush T σ) := by
  intro x y h
  by_cases hx : x ∈ T 0 '' (univ ×ˢ slitBox) <;> by_cases hy : y ∈ T 0 '' (univ ×ˢ slitBox)
  · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hx
    obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ := hy
    rw [tubePush_apply, tubePush_apply] at h
    obtain ⟨-, e, k, hk⟩ := T.injective h
    exact T.apply_eq_iff.2 ⟨rfl, slitPush_injective hσ e, k, hk⟩
  · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hx
    rw [tubePush_apply, tubePush_of_notMem T σ hy] at h
    exact absurd ⟨(t, slitPush σ w), ⟨mem_univ _, slitPush_mem_slitBox hσ hw⟩, h⟩ hy
  · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hy
    rw [tubePush_apply, tubePush_of_notMem T σ hx] at h
    exact absurd ⟨(t, slitPush σ w), ⟨mem_univ _, slitPush_mem_slitBox hσ hw⟩, h.symm⟩ hx
  · rwa [tubePush_of_notMem T σ hx, tubePush_of_notMem T σ hy] at h

/-- The push is continuous. -/
theorem continuous_tubePush [T2Space M] (σ : ℝ) : Continuous (tubePush T σ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x ∈ range (T.circleMap 0)
  · obtain ⟨p, rfl⟩ := h
    refine (T.isOpenEmbedding_circleMap 0).continuousAt_iff.1 ?_
    have : ContinuousAt (fun q : AddCircle (2 * Real.pi) × ℂ =>
        T.circleMap 0 (q.1, slitPush σ q.2)) p :=
      ((T.continuous_circleMap 0).comp
        (continuous_fst.prodMk ((continuous_slitPush σ).comp continuous_snd))).continuousAt
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp [tubePush, (T.injective_circleMap 0).extend_apply]
  · set K := T.circleMap 0 '' (univ ×ˢ slitBoxClosed)
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hK : IsCompact K :=
      (isCompact_univ.prod isCompact_slitBoxClosed).image (T.continuous_circleMap 0)
    refine continuousAt_id.congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => h ⟨p, e⟩] with y hy
    refine (tubePush_of_notMem T σ ?_).symm
    rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact hy ⟨((t : AddCircle (2 * Real.pi)), w), ⟨mem_univ _, slitBox_subset hw⟩,
      T.circleMap_coe 0 t w⟩

end TopologicalFour.SolvableAlgebraic
