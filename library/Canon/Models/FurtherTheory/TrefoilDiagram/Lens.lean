/-
The two small regions of the diagram of the trefoil as embedded lenses.
-/
import Canon.Models.FurtherTheory.TrefoilDiagram.Diagram
import Canon.Models.FloerAnalysis.SineBigonShape

/-!
# The two lenses

For `s = ±1` put `p = -s x` and `q = s y`.  The lens of `s` is bounded by the two graphs
`q = 4/3 sin p` and `p = 4/3 sin q` over `[0, σ]`.  At the height `z.im` of the disc we join
their points over `u = σ (1 + z.im) / 2` by a segment on which `p + q` is constant.

## Main definitions

* `FurtherTheory.TrefoilDiagram.lens`: the parametrisation of the lens by the closed disc.
* `FurtherTheory.TrefoilDiagram.lensDisk`, `FurtherTheory.TrefoilDiagram.lensClass`: its disc and
  class, from the middle crossing to the outer one.

## Main results

* `FurtherTheory.TrefoilDiagram.injOn_lens`: it is embedded.
* `FurtherTheory.TrefoilDiagram.exists_domain_lens`: its domain is one on it and zero outside.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff Real

/-- The parameter of a level of the lens. -/
def lensBase (z : ℂ) : ℝ := sigma * ((1 + z.im) / 2)

/-- The width of the lens at a level. -/
def lensWidth (z : ℂ) : ℝ := 4 / 3 * Real.sin (lensBase z) - lensBase z

/-- The coordinate `p = -s x` of the lens. -/
def lensP (z : ℂ) : ℝ := lensBase z + SineBigon.share z * lensWidth z

/-- The coordinate `q = s y` of the lens. -/
def lensQ (z : ℂ) : ℝ := lensBase z + (1 - SineBigon.share z) * lensWidth z

/-- The lift of the lens to the plane of centred coordinates. -/
def planeLens (s : ℝ) (z : ℂ) : ℂ := ((-(s * lensP z) : ℝ) : ℂ) + ((s * lensQ z : ℝ) : ℂ) * I

/-- The parametrisation of the lens. -/
def lens (s : ℝ) (z : ℂ) : AngleTorus := pt (-(s * lensP z)) (s * lensQ z)

/-- The lens is the projection of its lift. -/
theorem lens_eq_proj (s : ℝ) (z : ℂ) :
    lens s z = AngleTorus.proj (planeLens s z + ((π : ℂ) + (π : ℂ) * I)) := by
  rw [lens, pt_eq_proj, planeLens]
  congr 1
  push_cast
  ring

/-- Up to the fixed point `4/3 sin x` increases. -/
theorem four_thirds_sin_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ sigma) :
    4 / 3 * Real.sin x ≤ 4 / 3 * Real.sin y :=
  mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (hy.trans sigma_mem.2.le) hxy) (by norm_num)

/-- The base lies in `[0, σ]`. -/
theorem lensBase_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : lensBase z ∈ Icc 0 sigma := by
  obtain ⟨h1, h2⟩ := SineBigon.im_mem hz
  have := sigma_pos
  constructor <;> unfold lensBase <;> nlinarith

/-- The width is not negative. -/
theorem lensWidth_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ lensWidth z := by
  obtain ⟨h1, h2⟩ := lensBase_mem hz
  unfold lensWidth
  rcases h1.eq_or_lt with h | h
  · simp [← h]
  rcases h2.eq_or_lt with h' | h'
  · simp [h', four_thirds_sin_sigma]
  · linarith [lt_four_thirds_sin ⟨h, h'⟩]

/-- Both coordinates lie between the base and the top of the level. -/
theorem lens_bounds {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (lensBase z ≤ lensP z ∧ lensP z ≤ 4 / 3 * Real.sin (lensBase z)) ∧
      (lensBase z ≤ lensQ z ∧ lensQ z ≤ 4 / 3 * Real.sin (lensBase z)) ∧
        4 / 3 * Real.sin (lensBase z) ≤ sigma := by
  obtain ⟨h1, h2⟩ := SineBigon.share_mem z
  have hw := lensWidth_nonneg hz
  have hb := lensBase_mem hz
  have htop := (four_thirds_sin_mono hb.1 hb.2 le_rfl).trans_eq four_thirds_sin_sigma
  have e := mul_le_mul_of_nonneg_right h2 hw
  have e' := mul_nonneg h1 hw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, htop⟩ <;> simp only [lensP, lensQ, lensWidth] at * <;> linarith

/-- The coordinates of the lens lie in `[0, σ]`. -/
theorem lens_mem_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) : lensP z ∈ Icc 0 sigma ∧ lensQ z ∈ Icc 0 sigma := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := lens_bounds hz
  have h0 := (lensBase_mem hz).1
  exact ⟨⟨h0.trans h1, h2.trans h5⟩, h0.trans h3, h4.trans h5⟩

/-- The coordinates of a point of the lens are less than a quarter turn. -/
theorem abs_coord_lt {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |s * lensP z| < π / 2 ∧ |s * lensQ z| < π / 2 := by
  obtain ⟨h1, h2⟩ := lens_mem_Icc hz
  have h := sigma_mem.2
  rw [abs_mul, abs_mul, hs, one_mul, one_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  exact ⟨h1.2.trans_lt h, h2.2.trans_lt h⟩

/-- The lift stays in the square of side less than a turn. -/
theorem planeLens_mem {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(planeLens s z).re| < π / 2 ∧ |(planeLens s z).im| < π / 2 := by
  simpa [planeLens] using abs_coord_lt hs hz

/-- Centred coordinates closer than a turn are determined by their point. -/
theorem eq_of_pt_eq {x y x' y' : ℝ} (hx : |x - x'| < 2 * π) (hy : |y - y'| < 2 * π)
    (h : pt x y = pt x' y') : x = x' ∧ y = y' := by
  refine ⟨?_, ?_⟩ <;> by_contra hne
  · exact GenusOneDiagrams.exp_ne_exp (x := π + x) (y := π + x')
      (fun e => hne (by linarith)) (by simpa using hx) (congrArg Prod.fst h)
  · exact GenusOneDiagrams.exp_ne_exp (x := π + y) (y := π + y')
      (fun e => hne (by linarith)) (by simpa using hy) (congrArg Prod.snd h)

/-- A point in the square is on the lens only where the lift is. -/
theorem eq_of_lens_eq {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) {x y : ℝ} (hx : |x| ≤ π)
    (hy : |y| ≤ π) (h : lens s z = pt x y) : -(s * lensP z) = x ∧ s * lensQ z = y := by
  obtain ⟨h1, h2⟩ := abs_coord_lt hs hz
  refine eq_of_pt_eq ?_ ?_ h <;> refine lt_of_le_of_lt (abs_sub _ _) ?_
  · rw [abs_neg]; linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

/-- Away from the corners the share needs no cutting off. -/
theorem share_eq {z : ℂ} (hz : ‖z‖ ≤ 1) (hlt : z.im ^ 2 < 1) :
    SineBigon.share z = (1 - z.re / Real.sqrt (1 - z.im ^ 2)) / 2 := by
  have hs : |z.re| ≤ Real.sqrt (1 - z.im ^ 2) :=
    Real.abs_le_sqrt (by linarith [SineBigon.sq_add_sq_le hz])
  have hpos : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [SineBigon.share, min_eq_right ((div_le_one hpos).2 h2), max_eq_right ((le_div_iff₀ hpos).2
    (by linarith))]

/-- At the corners the width vanishes. -/
theorem lensWidth_eq_zero {z : ℂ} (hlt : z.im ^ 2 = 1) : lensWidth z = 0 := by
  rcases sq_eq_one_iff.1 hlt with h | h <;>
    norm_num [lensWidth, lensBase, h, four_thirds_sin_sigma]

/-- Away from the corners the width is positive. -/
theorem lensWidth_pos {z : ℂ} (hlt : z.im ^ 2 < 1) : 0 < lensWidth z := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one z.im).1 hlt)
  have := sigma_pos
  refine sub_pos.2 (lt_four_thirds_sin ⟨?_, ?_⟩) <;> unfold lensBase <;> nlinarith

/-- The share times the width is continuous. -/
theorem continuousOn_share_mul_lensWidth :
    ContinuousOn (fun z => SineBigon.share z * lensWidth z) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous lensWidth := by unfold lensWidth lensBase; fun_prop
  have h := SineBigon.continuous_share_mul (D := fun p => lensWidth (p.2 : ℂ))
    (hc.comp (continuous_subtype_val.comp _root_.continuous_snd)) fun p hp =>
      lensWidth_eq_zero (by
        rcases SineBigon.eq_corner hp with h | h <;> simp [h])
  exact h.comp (continuous_const (y := (0 : unitInterval)) |>.prodMk continuous_id)

/-- The lift of the lens is continuous. -/
theorem continuousOn_planeLens (s : ℝ) : ContinuousOn (planeLens s) (closedBall 0 1) := by
  have h := continuousOn_share_mul_lensWidth
  have hb : Continuous lensBase := by unfold lensBase; fun_prop
  have hw : Continuous lensWidth := by unfold lensWidth lensBase; fun_prop
  have hP : ContinuousOn lensP (closedBall 0 1) := hb.continuousOn.add h
  have hQ : ContinuousOn lensQ (closedBall 0 1) := by
    refine (hb.continuousOn.add (hw.continuousOn.sub h)).congr fun z _ => ?_
    simp only [lensQ, Pi.add_apply, Pi.sub_apply]
    ring
  unfold planeLens
  fun_prop

/-- The lens is continuous. -/
theorem continuousOn_lens (s : ℝ) : ContinuousOn (lens s) (closedBall 0 1) := by
  rw [show lens s = fun z => AngleTorus.proj (planeLens s z + ((π : ℂ) + (π : ℂ) * I)) from
    funext (lens_eq_proj s)]
  exact AngleTorus.continuous_proj.comp_continuousOn
    ((continuousOn_planeLens s).add continuousOn_const)

/-- The lens is embedded. -/
theorem injOn_lens {s : ℝ} (hs : |s| = 1) : InjOn (lens s) (closedBall 0 1) := by
  intro z hz z' hz' h
  rw [mem_closedBall_zero_iff] at hz hz'
  obtain ⟨g1, g2⟩ := abs_coord_lt hs hz'
  obtain ⟨e1, e2⟩ := eq_of_lens_eq hs hz (x := -(s * lensP z')) (y := s * lensQ z')
    (by rw [abs_neg]; linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hP : lensP z = lensP z' := mul_left_cancel₀ hs0 (neg_injective e1)
  have hQ : lensQ z = lensQ z' := mul_left_cancel₀ hs0 e2
  have hsum : lensBase z + 4 / 3 * Real.sin (lensBase z) =
      lensBase z' + 4 / 3 * Real.sin (lensBase z') := by
    simp only [lensP, lensQ, lensWidth] at hP hQ
    linarith
  have hb : lensBase z = lensBase z' := by
    rcases le_total (lensBase z) (lensBase z') with hle | hle
    · linarith [four_thirds_sin_mono (lensBase_mem hz).1 hle (lensBase_mem hz').2]
    · linarith [four_thirds_sin_mono (lensBase_mem hz').1 hle (lensBase_mem hz).2]
  have him : z.im = z'.im := by
    simp only [lensBase] at hb
    have := mul_left_cancel₀ sigma_pos.ne' hb
    linarith
  refine Complex.ext ?_ him
  have h1 := SineBigon.sq_add_sq_le hz
  have h1' := SineBigon.sq_add_sq_le hz'
  by_cases hlt : z.im ^ 2 < 1
  · have hw : lensWidth z = lensWidth z' := by simp [lensWidth, hb]
    simp only [lensP, hb, hw] at hP
    have hsh := mul_right_cancel₀ (lensWidth_pos (him ▸ hlt : z'.im ^ 2 < 1)).ne'
      (add_left_cancel hP)
    rw [share_eq hz hlt, share_eq hz' (him ▸ hlt), him] at hsh
    have hp : 0 < Real.sqrt (1 - z'.im ^ 2) := Real.sqrt_pos.2 (by rw [← him]; linarith)
    field_simp at hsh
    linarith
  · rw [← him] at h1'
    rw [show z.re = 0 by nlinarith, show z'.re = 0 by nlinarith]

/-- The lens starts at the middle crossing. -/
theorem lens_neg_I (s : ℝ) : lens s (-I) = crossing 1 := by
  simp [lens, lensP, lensQ, lensWidth, lensBase, crossing, cornerCoord]

/-- The lens ends at an outer crossing. -/
theorem lens_I (s : ℝ) : lens s I = pt (-(s * sigma)) (s * sigma) := by
  simp [lens, lensP, lensQ, lensWidth, lensBase, four_thirds_sin_sigma]

/-- The positive lens ends at the first crossing. -/
theorem lens_one_I : lens 1 I = crossing 0 := by simp [lens_I, crossing, cornerCoord]

/-- The negative lens ends at the last crossing. -/
theorem lens_neg_one_I : lens (-1) I = crossing 2 := by simp [lens_I, crossing, cornerCoord]

/-- On the boundary off the middle the share vanishes or is one, and at the middle the width
vanishes. -/
theorem share_mul_lensWidth_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → SineBigon.share z * lensWidth z = 0) ∧
      (z.re ≤ 0 → SineBigon.share z * lensWidth z = lensWidth z) := by
  by_cases h0 : z.re = 0
  · have h := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply, h0] at h
    simp [lensWidth_eq_zero (z := z) (by linarith)]
  · rw [SineBigon.share_of_norm_eq_one hz h0]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [h.lt_of_ne (Ne.symm h0)]
    · simp [not_lt.2 h]

/-- On the arc of non-negative real part the lens follows the lower wave. -/
theorem lens_mem_lower {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re)
    (k : Fin 1) : lens s z ∈ range (lowerCurve k) := by
  have h := (share_mul_lensWidth_of_norm_eq_one hz).1 hre
  refine pt_mem_range_lowerCurve_iff.2 ⟨0, ?_⟩
  simp only [lensP, lensQ, lensWidth, sub_mul, one_mul, h, Real.sin_neg] at h ⊢
  rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> simp

/-- On the arc of non-positive real part the lens follows the upper wave. -/
theorem lens_mem_upper {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0)
    (k : Fin 1) : lens s z ∈ range (upperCurve k) := by
  have h := (share_mul_lensWidth_of_norm_eq_one hz).2 hre
  refine pt_mem_range_upperCurve_iff.2 ⟨0, ?_⟩
  simp only [lensP, lensQ, lensWidth, sub_mul, one_mul, h] at h ⊢
  rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> simp

/-- A point of the lens is on the lower wave only on the first arc. -/
theorem re_nonneg_of_lens_mem_lower {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) {k : Fin 1}
    (h : lens s z ∈ range (lowerCurve k)) : ‖z‖ = 1 ∧ 0 ≤ z.re := by
  obtain ⟨⟨b1, b2⟩, ⟨-, b4⟩, b5⟩ := lens_bounds hz
  obtain ⟨g1, g2⟩ := abs_coord_lt hs hz
  have e := (pt_mem_range_lowerCurve_iff_of_abs_le (by linarith [Real.pi_pos])).1 h
  have hq : lensQ z = 4 / 3 * Real.sin (lensP z) := by
    rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> simp at e <;> linarith
  have hmono := four_thirds_sin_mono (lensBase_mem hz).1 b1 (b2.trans b5)
  have hzero : SineBigon.share z * lensWidth z = 0 := by
    have : lensQ z = 4 / 3 * Real.sin (lensBase z) := by linarith
    simp only [lensQ, lensWidth] at this ⊢
    linarith
  have hle := SineBigon.sq_add_sq_le hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 ∧ 0 ≤ z.re := by
    by_cases hlt : z.im ^ 2 < 1
    · have h1 := (mul_eq_zero.1 hzero).resolve_right (lensWidth_pos hlt).ne'
      have hp : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
      rw [share_eq hz hlt, div_eq_zero_iff, or_iff_left two_ne_zero, sub_eq_zero, eq_comm,
        div_eq_one_iff_eq hp.ne'] at h1
      exact ⟨by rw [h1, Real.sq_sqrt (by linarith)]; ring, h1 ▸ hp.le⟩
    · constructor <;> nlinarith
  exact ⟨by rw [Complex.norm_def, Complex.normSq_apply,
    show z.re * z.re + z.im * z.im = 1 by linarith [hn.1], Real.sqrt_one], hn.2⟩

/-- A point of the lens is on the upper wave only on the second arc. -/
theorem re_nonpos_of_lens_mem_upper {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) {k : Fin 1}
    (h : lens s z ∈ range (upperCurve k)) : ‖z‖ = 1 ∧ z.re ≤ 0 := by
  obtain ⟨⟨-, b2⟩, ⟨b3, b4⟩, b5⟩ := lens_bounds hz
  obtain ⟨g1, g2⟩ := abs_coord_lt hs hz
  have e := (pt_mem_range_upperCurve_iff_of_abs_le (by rw [abs_neg]; linarith [Real.pi_pos])).1 h
  have hp' : lensP z = 4 / 3 * Real.sin (lensQ z) := by
    rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> simp at e <;> linarith
  have hmono := four_thirds_sin_mono (lensBase_mem hz).1 b3 (b4.trans b5)
  have hzero : (1 - SineBigon.share z) * lensWidth z = 0 := by
    have : lensP z = 4 / 3 * Real.sin (lensBase z) := by linarith
    simp only [lensP, lensWidth] at this ⊢
    linarith
  have hle := SineBigon.sq_add_sq_le hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 ∧ z.re ≤ 0 := by
    by_cases hlt : z.im ^ 2 < 1
    · have h1 := (mul_eq_zero.1 hzero).resolve_right (lensWidth_pos hlt).ne'
      have hp : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
      rw [share_eq hz hlt] at h1
      have h2 : z.re / Real.sqrt (1 - z.im ^ 2) = -1 := by linarith
      rw [div_eq_iff hp.ne'] at h2
      exact ⟨by rw [h2, mul_pow, Real.sq_sqrt (by linarith)]; ring, by linarith⟩
    · constructor <;> nlinarith
  exact ⟨by rw [Complex.norm_def, Complex.normSq_apply,
    show z.re * z.re + z.im * z.im = 1 by linarith [hn.1], Real.sqrt_one], hn.2⟩

/-- The open lens is off both waves. -/
theorem lens_mem_offCurves {s : ℝ} (hs : |s| = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    lens s z ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve) := by
  rintro (h | h)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hz.ne (re_nonneg_of_lens_mem_lower hs hz.le hk).1
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hz.ne (re_nonpos_of_lens_mem_upper hs hz.le hk).1

/-- The point `(-s π / 5, s π / 5)` lies in the open lens. -/
theorem basepoint_mem_lens (s : ℝ) : pt (-(s * (π / 5))) (s * (π / 5)) ∈ lens s '' ball 0 1 := by
  have hπ := Real.pi_pos
  obtain ⟨hs1, hs2⟩ := sigma_mem
  obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo sigma_pos.le
    (continuous_id.add (continuous_const.mul Real.continuous_sin)).continuousOn
    (show 2 * π / 5 ∈ Ioo ((0 : ℝ) + 4 / 3 * Real.sin 0) (sigma + 4 / 3 * Real.sin sigma) from
      ⟨by rw [Real.sin_zero]; linarith, by rw [four_thirds_sin_sigma]; linarith⟩)
  simp only [Pi.add_apply, Pi.mul_apply, id] at hue
  refine ⟨((2 * (u / sigma) - 1 : ℝ) : ℂ) * I, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    have h1 : 0 < u / sigma := div_pos hu.1 sigma_pos
    have h2 : u / sigma < 1 := (div_lt_one sigma_pos).2 hu.2
    constructor <;> linarith
  · have hb : lensBase (((2 * (u / sigma) - 1 : ℝ) : ℂ) * I) = u := by
      simp [lensBase]
      field_simp [sigma_pos.ne']
    have hsh : SineBigon.share (((2 * (u / sigma) - 1 : ℝ) : ℂ) * I) = 1 / 2 := by
      simp [SineBigon.share]
    simp only [lens, lensP, lensQ, lensWidth, hb, hsh]
    rw [show u + 1 / 2 * (4 / 3 * Real.sin u - u) = π / 5 by linarith,
      show u + (1 - 1 / 2) * (4 / 3 * Real.sin u - u) = π / 5 by linarith]

/-- The first basepoint lies in the positive lens. -/
theorem wPoint_mem_lens : wPoint ∈ lens 1 '' ball 0 1 := by
  simpa [wPoint] using basepoint_mem_lens 1

/-- The second basepoint lies in the negative lens. -/
theorem zPoint_mem_lens : zPoint ∈ lens (-1) '' ball 0 1 := by
  simpa [zPoint] using basepoint_mem_lens (-1)

/-- The first basepoint is outside the closed negative lens. -/
theorem wPoint_notMem_lens : wPoint ∉ lens (-1) '' closedBall 0 1 := by
  rintro ⟨z, hz, h⟩
  rw [mem_closedBall_zero_iff] at hz
  have hπ := Real.pi_pos
  have e := (eq_of_lens_eq (by norm_num) hz (x := -(π / 5)) (y := π / 5)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) h).1
  linarith [(lens_mem_Icc hz).1.1]

/-- The second basepoint is outside the closed positive lens. -/
theorem zPoint_notMem_lens : zPoint ∉ lens 1 '' closedBall 0 1 := by
  rintro ⟨z, hz, h⟩
  rw [mem_closedBall_zero_iff] at hz
  have hπ := Real.pi_pos
  have e := (eq_of_lens_eq (by norm_num) hz (x := π / 5) (y := -(π / 5))
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) h).1
  linarith [(lens_mem_Icc hz).1.1]

/-- The centre of the outer region is outside both closed lenses. -/
theorem outerPoint_notMem_lens {s : ℝ} (hs : |s| = 1) :
    outerPoint ∉ lens s '' closedBall 0 1 := by
  rintro ⟨z, hz, h⟩
  rw [mem_closedBall_zero_iff] at hz
  obtain ⟨g1, g2⟩ := abs_coord_lt hs hz
  have hπ := Real.pi_pos
  have e := (eq_of_lens_eq hs hz (x := π) (y := π) (abs_of_pos hπ).le (abs_of_pos hπ).le h).2
  rw [e, abs_of_pos hπ] at g2
  linarith

/-! ### The class of a lens -/

/-- The lens as a disc in the first symmetric product. -/
def lensDisk (s : ℝ) : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
  ⟨fun z => single (lens s z), SymmetricProductSpace.isQuotientMap_mk.continuous.comp
    (continuous_pi fun _ => (continuousOn_lens s).domRestrict)⟩

/-- The lens is a disc from the middle crossing to an outer one. -/
theorem isWhitneyDisk_lensDisk {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j) :
    IsWhitneyDisk (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen 1).1 (gen j).1 (lensDisk s) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · show single (lens s z) = _
    rw [hz, lens_neg_I, coe_gen]
  · show single (lens s z) = _
    rw [hz, hj, coe_gen]
  · exact SineBigon.single_mem_torus_iff.2 (lens_mem_lower hs h1 h2 0)
  · exact SineBigon.single_mem_torus_iff.2 (lens_mem_upper hs h1 h2 0)

/-- The class of a lens. -/
def lensClass {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j) :
    WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen 1).1 (gen j).1 :=
  Quot.mk _ ⟨lensDisk s, isWhitneyDisk_lensDisk hs hj⟩

/-- The derivative of the lift at the centre. -/
theorem hasFDerivAt_planeLens (s : ℝ) :
    HasFDerivAt (planeLens s)
      (Complex.reCLM.smulRight (((s * lensWidth 0 / 2 : ℝ) : ℂ) * (1 + I)) +
        Complex.imCLM.smulRight
          (((s * (sigma / 4 * (1 + 4 / 3 * Real.cos (sigma / 2))) : ℝ) : ℂ) * (-1 + I))) 0 := by
  have hre : HasFDerivAt Complex.re Complex.reCLM 0 := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM 0 := Complex.imCLM.hasFDerivAt
  have hb : HasFDerivAt lensBase ((sigma * 2⁻¹) • Complex.imCLM) 0 := by
    have h := ((him.const_add 1).mul_const (2 : ℝ)⁻¹).const_mul sigma
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp
      ring
    · simp [lensBase, div_eq_mul_inv]
  have hb0 : lensBase 0 = sigma / 2 := by simp [lensBase]; ring
  have hw : HasFDerivAt lensWidth
      (((4 / 3 * Real.cos (sigma / 2) - 1) * (sigma * 2⁻¹)) • Complex.imCLM) 0 := by
    have h := (hb.sin.const_mul (4 / 3)).sub hb
    rw [hb0] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have hR : DifferentiableAt ℝ (fun z : ℂ => (Real.sqrt (1 - z.im ^ 2))⁻¹) 0 :=
    ((differentiableAt_const _).sub (him.differentiableAt.pow 2)).sqrt (by simp) |>.inv (by simp)
  have hsh : HasFDerivAt SineBigon.share (-(1 / 2 : ℝ) • Complex.reCLM) 0 := by
    have hq : HasFDerivAt (fun z : ℂ => (1 - z.re / Real.sqrt (1 - z.im ^ 2)) / 2)
        (-(1 / 2 : ℝ) • Complex.reCLM) 0 := by
      have h := ((hre.mul hR.hasFDerivAt).const_sub 1).mul_const (2 : ℝ)⁻¹
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp
      · simp [div_eq_mul_inv]
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
    have hz' := mem_ball_zero_iff.1 hz
    exact share_eq hz'.le (by nlinarith [SineBigon.im_sq_lt hz'])
  have hs0 : SineBigon.share 0 = 1 / 2 := by simp [SineBigon.share]
  have hP := hb.add (hsh.mul hw)
  have hQ := hb.add ((hsh.const_sub 1).mul hw)
  have h := (Complex.ofRealCLM.hasFDerivAt.comp 0 (hP.const_mul s).neg).add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 (hQ.const_mul s)).mul_const I)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  apply Complex.ext <;> simp [hs0] <;> ring

/-- The lens disc at a point of the disc. -/
theorem diskExtension_lensDisk (s : ℝ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (lensDisk s) z = single (lens s z) := by
  rw [diskExtension, dif_pos hz]
  rfl

/-- **The lens covers its centre once, positively.** -/
theorem hasMultiplicity_lensDisk_one {s : ℝ} (hs : |s| = 1) :
    HasMultiplicity SymmetricProductSpace.mk (lens s 0) (lensDisk s) 1 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨{0}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton, diskExtension_lensDisk s hz]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      exact injOn_lens hs hz h0 (by rw [← congrFun (TorusModel.mk_injective hp) k, hk])
    · rintro rfl
      exact ⟨_, rfl, 0, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨by simp, fun p hp => ?_, lens s,
      Complex.reCLM.smulRight (((s * lensWidth 0 / 2 : ℝ) : ℂ) * (1 + I)) +
        Complex.imCLM.smulRight
          (((s * (sigma / 4 * (1 + 4 / 3 * Real.cos (sigma / 2))) : ℝ) : ℂ) * (-1 + I)),
      rfl, ?_, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [diskExtension_lensDisk s h0] at hp
      exact ⟨0, congrFun (TorusModel.mk_injective hp) 0, fun _ _ => Subsingleton.elim _ _⟩
    · exact ((continuousOn_lens s).mono ball_subset_closedBall).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
      exact ⟨_, (diskExtension_lensDisk s (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (lens s 0)
        (planeLens s 0 + ((π : ℂ) + (π : ℂ) * I))
        (lens_eq_proj s 0 ▸ mem_chart_source ℂ (lens s 0))
      have hd := (hasFDerivAt_planeLens s).add_const ((π : ℂ) + (π : ℂ) * I)
      refine (hd.add_const c).congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually hc] with z hz
      rw [← hz, lens_eq_proj s z]
    · rw [Int.cast_one, one_mul, ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      have hw := lensWidth_pos (z := 0) (by simp)
      have hc : 0 < 1 + 4 / 3 * Real.cos (sigma / 2) := by
        have := Real.cos_nonneg_of_mem_Icc (x := sigma / 2)
          ⟨by linarith [sigma_pos, Real.pi_pos], by linarith [sigma_mem.2, sigma_pos]⟩
        linarith
      have := mul_pos hw (mul_pos sigma_pos hc)
      generalize Real.cos (sigma / 2) = C at *
      rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;>
        simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI] <;> nlinarith

/-- The lens avoids the points outside it. -/
theorem hasMultiplicity_lensDisk_zero (s : ℝ) {q : AngleTorus}
    (hq : q ∉ lens s '' closedBall 0 1) :
    HasMultiplicity SymmetricProductSpace.mk q (lensDisk s) 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
  rintro ⟨p, hp, k, hk⟩
  rw [diskExtension_lensDisk s hz] at hp
  exact hq ⟨z, hz, by rw [← hk, ← congrFun (TorusModel.mk_injective hp) k]⟩

/-- **The domain of a lens** is one on it and zero outside. -/
theorem exists_domain_lens {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j) :
    ∃ f : AngleTorus → ℤ,
      IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) (lensClass hs hj) f ∧
      (∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve),
        q ∈ lens s '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve),
        q ∉ lens s '' closedBall 0 1 → f q = 0 := by
  obtain ⟨f, hf⟩ := exists_isDomain (lensClass hs hj)
  refine ⟨f, hf, fun q hq hqs => ?_, fun q hq hqs => ?_⟩
  · have h1 : f (lens s 0) = 1 := ((hf _ (lens_mem_offCurves hs (by simp)) 1).1
      ⟨lensDisk s, isWhitneyDisk_lensDisk hs hj, rfl, hasMultiplicity_lensDisk_one hs⟩).symm
    rw [← h1]
    refine hf.eq_of_mem_connectedComponentIn
      (fun k => diagram.isClosed_circles k |>.1) (fun k => diagram.isClosed_circles k |>.2)
      (lens_mem_offCurves hs (by simp)) ?_
    exact ((convex_ball (0 : ℂ) 1).isPreconnected.image (lens s)
      ((continuousOn_lens s).mono ball_subset_closedBall)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_ball_self one_pos))
      (by rintro _ ⟨z, hz, rfl⟩; exact lens_mem_offCurves hs (mem_ball_zero_iff.1 hz)) hqs
  · exact ((hf q hq 0).1
      ⟨lensDisk s, isWhitneyDisk_lensDisk hs hj, rfl, hasMultiplicity_lensDisk_zero s hqs⟩).symm

end FurtherTheory.TrefoilDiagram
