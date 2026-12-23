/-
Two sine waves on the torus of two angles that cross in three points.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# The waves of the diagram of the trefoil

On the torus of two angles `θ₁`, `θ₂` we use the centred coordinates `x = θ₁ - π`, `y = θ₂ - π`.
The lower curve is the wave `y = -4/3 sin x`, a meridian after an isotopy, and the upper curve is
the wave `x = -4/3 sin y`, a longitude after an isotopy.  They cross in three points `(0, 0)`,
`(-σ, σ)` and `(σ, -σ)`, where `σ` in `(π / 3, π / 2)` is the positive fixed point of `4/3 sin`.

## Main definitions

* `FurtherTheory.TrefoilDiagram.pt`: the point with given centred coordinates.
* `FurtherTheory.TrefoilDiagram.lowerCurve`, `FurtherTheory.TrefoilDiagram.upperCurve`: the two
  waves.
* `FurtherTheory.TrefoilDiagram.crossing`: their three crossings.

## Main results

* `FurtherTheory.TrefoilDiagram.exists_eq_crossing`: they are all the common points.
* `FurtherTheory.TrefoilDiagram.frame_crossing`: at the middle crossing the velocities of the
  waves form a negative frame, at the two others a positive one.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff Real

/-- The point of the torus with the centred coordinates `x` and `y`. -/
def pt (x y : ℝ) : AngleTorus := AngleTorus.mk (Circle.exp (π + x)) (Circle.exp (π + y))

/-- The lower wave `y = -4/3 sin x`. -/
def lowerCurve : Fin 1 → Circle → AngleTorus := fun _ u =>
  AngleTorus.mk u (Circle.exp (π + 4 / 3 * (u : ℂ).im))

/-- The upper wave `x = -4/3 sin y`. -/
def upperCurve : Fin 1 → Circle → AngleTorus := fun _ u =>
  AngleTorus.mk (Circle.exp (π + 4 / 3 * (u : ℂ).im)) u

/-- The sine of the angle `π + x` is `-sin x`. -/
theorem im_exp_pi_add (x : ℝ) : ((Circle.exp (π + x) : Circle) : ℂ).im = -Real.sin x := by
  rw [Circle.coe_exp, exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]

/-- The lower wave in centred coordinates. -/
theorem lowerCurve_exp (i : Fin 1) (x : ℝ) :
    lowerCurve i (Circle.exp (π + x)) = pt x (-(4 / 3 * Real.sin x)) := by
  simp only [lowerCurve, pt, im_exp_pi_add, mul_neg]

/-- The upper wave in centred coordinates. -/
theorem upperCurve_exp (i : Fin 1) (y : ℝ) :
    upperCurve i (Circle.exp (π + y)) = pt (-(4 / 3 * Real.sin y)) y := by
  simp only [upperCurve, pt, im_exp_pi_add, mul_neg]

/-- A point is given by its centred coordinates up to whole turns. -/
theorem pt_eq_iff {x y x' y' : ℝ} :
    pt x y = pt x' y' ↔
      (∃ m : ℤ, x = x' + m * (2 * π)) ∧ ∃ n : ℤ, y = y' + n * (2 * π) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨m, by linarith⟩) (Circle.exp_eq_exp.2 ⟨n, by linarith⟩)

/-- Every point has centred coordinates in `(-π, π]`. -/
theorem exists_eq_pt (q : AngleTorus) :
    ∃ x ∈ Ioc (-π) π, ∃ y ∈ Ioc (-π) π, q = pt x y := by
  refine ⟨((q.1 / Circle.exp π : Circle) : ℂ).arg, arg_mem_Ioc _,
    ((q.2 / Circle.exp π : Circle) : ℂ).arg, arg_mem_Ioc _, Prod.ext ?_ ?_⟩ <;>
  simp only [pt, AngleTorus.mk, Circle.exp_add, Circle.exp_arg, mul_div_cancel]

/-- A point is the projection of its coordinates. -/
theorem pt_eq_proj (x y : ℝ) :
    pt x y = AngleTorus.proj (((π + x : ℝ) : ℂ) + ((π + y : ℝ) : ℂ) * I) :=
  (AngleTorus.proj_ofReal_add _ _).symm

/-- The point depends continuously on its coordinates. -/
theorem continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 :=
  AngleTorus.continuous_mk (Circle.exp.continuous.comp (by fun_prop))
    (Circle.exp.continuous.comp (by fun_prop))

/-- The points of the lower wave. -/
theorem pt_mem_range_lowerCurve_iff {i : Fin 1} {x y : ℝ} :
    pt x y ∈ range (lowerCurve i) ↔ ∃ n : ℤ, y + 4 / 3 * Real.sin x = n * (2 * π) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [← add_sub_cancel π t, lowerCurve_exp, pt_eq_iff] at hu
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hu
    rw [hm, Real.sin_add_int_mul_two_pi] at hn
    exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, (lowerCurve_exp i x).trans (pt_eq_iff.2 ⟨⟨0, by simp⟩, -n, by push_cast; linarith⟩)⟩

/-- The points of the upper wave. -/
theorem pt_mem_range_upperCurve_iff {i : Fin 1} {x y : ℝ} :
    pt x y ∈ range (upperCurve i) ↔ ∃ n : ℤ, x + 4 / 3 * Real.sin y = n * (2 * π) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [← add_sub_cancel π t, upperCurve_exp, pt_eq_iff] at hu
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hu
    rw [hn, Real.sin_add_int_mul_two_pi] at hm
    exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, (upperCurve_exp i y).trans (pt_eq_iff.2 ⟨⟨-n, by push_cast; linarith⟩, 0, by simp⟩)⟩

/-- A point with `y + 4/3 sin x` strictly between two consecutive whole turns is off the lower
wave. -/
theorem pt_notMem_range_lowerCurve {i : Fin 1} {x y : ℝ} (n : ℤ)
    (h : y + 4 / 3 * Real.sin x ∈ Ioo (n * (2 * π)) (n * (2 * π) + 2 * π)) :
    pt x y ∉ range (lowerCurve i) := fun hm => by
  obtain ⟨m, hm⟩ := pt_mem_range_lowerCurve_iff.1 hm
  rw [hm] at h
  have h1 : (n : ℝ) < m := lt_of_mul_lt_mul_right h.1 Real.two_pi_pos.le
  have h2 : (m : ℝ) < n + 1 :=
    lt_of_mul_lt_mul_right (by linarith [h.2]) Real.two_pi_pos.le
  norm_cast at h1 h2
  omega

/-- A point with `x + 4/3 sin y` strictly between two consecutive whole turns is off the upper
wave. -/
theorem pt_notMem_range_upperCurve {i : Fin 1} {x y : ℝ} (n : ℤ)
    (h : x + 4 / 3 * Real.sin y ∈ Ioo (n * (2 * π)) (n * (2 * π) + 2 * π)) :
    pt x y ∉ range (upperCurve i) := fun hm => by
  obtain ⟨m, hm⟩ := pt_mem_range_upperCurve_iff.1 hm
  rw [hm] at h
  have h1 : (n : ℝ) < m := lt_of_mul_lt_mul_right h.1 Real.two_pi_pos.le
  have h2 : (m : ℝ) < n + 1 :=
    lt_of_mul_lt_mul_right (by linarith [h.2]) Real.two_pi_pos.le
  norm_cast at h1 h2
  omega

/-- A sine times `4/3` is smaller than `π` in absolute value. -/
theorem abs_four_thirds_sin_lt (x : ℝ) : |4 / 3 * Real.sin x| < π := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  linarith [Real.abs_sin_le_one x, Real.pi_gt_three]

/-- In the square `[-π, π]²` the lower wave is the graph `y = -4/3 sin x`. -/
theorem pt_mem_range_lowerCurve_iff_of_abs_le {i : Fin 1} {x y : ℝ} (hy : |y| ≤ π) :
    pt x y ∈ range (lowerCurve i) ↔ y = -(4 / 3 * Real.sin x) := by
  rw [pt_mem_range_lowerCurve_iff]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  have h : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hn, abs_of_pos Real.two_pi_pos]
    exact (abs_add_le _ _).trans_lt (by linarith [abs_four_thirds_sin_lt x])
  have h' : |n| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h Real.two_pi_pos.le
  rw [Int.abs_lt_one_iff.1 h', Int.cast_zero, zero_mul] at hn
  linarith

/-- In the square `[-π, π]²` the upper wave is the graph `x = -4/3 sin y`. -/
theorem pt_mem_range_upperCurve_iff_of_abs_le {i : Fin 1} {x y : ℝ} (hx : |x| ≤ π) :
    pt x y ∈ range (upperCurve i) ↔ x = -(4 / 3 * Real.sin y) := by
  rw [pt_mem_range_upperCurve_iff]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  have h : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hn, abs_of_pos Real.two_pi_pos]
    exact (abs_add_le _ _).trans_lt (by linarith [abs_four_thirds_sin_lt y])
  have h' : |n| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h Real.two_pi_pos.le
  rw [Int.abs_lt_one_iff.1 h', Int.cast_zero, zero_mul] at hn
  linarith

/-! ### The fixed point of the amplitude -/

/-- The function `x ↦ 4/3 sin x` has a fixed point between `π / 3` and `π / 2`. -/
theorem exists_fixed : ∃ s ∈ Ioo (π / 3) (π / 2), 4 / 3 * Real.sin s = s := by
  have hπ := Real.pi_pos
  have h1 : π / 3 < 4 / 3 * Real.sin (π / 3) := by
    rw [Real.sin_pi_div_three]
    have h3 : (1.7 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith [Real.pi_lt_d2]
  have h2 : 4 / 3 * Real.sin (π / 2) < π / 2 := by
    rw [Real.sin_pi_div_two]
    linarith [Real.pi_gt_three]
  obtain ⟨s, hs, h0⟩ := intermediate_value_Ioo' (by linarith : π / 3 ≤ π / 2)
    ((continuous_const.mul Real.continuous_sin).sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Ioo (4 / 3 * Real.sin (π / 2) - π / 2) (4 / 3 * Real.sin (π / 3) - π / 3) from
      ⟨by linarith, by linarith⟩)
  exact ⟨s, hs, sub_eq_zero.1 h0⟩

/-- The coordinate of the outer crossings: the fixed point of `x ↦ 4/3 sin x` between `π / 3`
and `π / 2`. -/
def sigma : ℝ := exists_fixed.choose

/-- The bounds on the coordinate of the outer crossings. -/
theorem sigma_mem : sigma ∈ Ioo (π / 3) (π / 2) := exists_fixed.choose_spec.1

/-- The coordinate of the outer crossings is positive. -/
theorem sigma_pos : 0 < sigma := by linarith [sigma_mem.1, Real.pi_pos]

/-- The equation of the outer crossings. -/
theorem four_thirds_sin_sigma : 4 / 3 * Real.sin sigma = sigma := exists_fixed.choose_spec.2

/-- Between `0` and the fixed point, `4/3 sin x` is above `x`. -/
theorem lt_four_thirds_sin {x : ℝ} (hx : x ∈ Ioo 0 sigma) : x < 4 / 3 * Real.sin x := by
  have hπ := Real.pi_pos
  have hs := sigma_mem
  have h := strictConcaveOn_sin_Icc.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hπ.le⟩)
    (show sigma ∈ Icc 0 π from ⟨sigma_pos.le, by linarith [hs.2]⟩) sigma_pos.ne
    (show 0 < 1 - x / sigma by rw [sub_pos, div_lt_one sigma_pos]; exact hx.2)
    (div_pos hx.1 sigma_pos) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  rw [div_mul_cancel₀ _ sigma_pos.ne'] at h
  have e : 4 / 3 * (x / sigma * Real.sin sigma) = x := by
    rw [mul_left_comm, four_thirds_sin_sigma, div_mul_cancel₀ _ sigma_pos.ne']
  linarith

/-- Beyond the fixed point, up to `π`, `4/3 sin x` is below `x`. -/
theorem four_thirds_sin_lt {x : ℝ} (hx : x ∈ Ioc sigma π) : 4 / 3 * Real.sin x < x := by
  have hπ := Real.pi_pos
  have h0 : 0 < x := sigma_pos.trans hx.1
  have h := strictConcaveOn_sin_Icc.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hπ.le⟩)
    (show x ∈ Icc 0 π from ⟨h0.le, hx.2⟩) h0.ne
    (show 0 < 1 - sigma / x by rw [sub_pos, div_lt_one h0]; exact hx.1)
    (div_pos sigma_pos h0) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  rw [div_mul_cancel₀ _ h0.ne'] at h
  have h' : sigma / x * (4 / 3 * Real.sin x) < sigma / x * x := by
    rw [div_mul_cancel₀ _ h0.ne']
    calc sigma / x * (4 / 3 * Real.sin x) = 4 / 3 * (sigma / x * Real.sin x) := by ring
      _ < 4 / 3 * Real.sin sigma := by linarith
      _ = sigma := four_thirds_sin_sigma
  exact lt_of_mul_lt_mul_left h' (div_pos sigma_pos h0).le

/-- The solutions of `x = 4/3 sin (4/3 sin x)` in `(0, π]`: only the fixed point. -/
theorem eq_sigma_of_fixed {x : ℝ} (hx : x ∈ Ioc 0 π)
    (h : x = 4 / 3 * Real.sin (4 / 3 * Real.sin x)) : x = sigma := by
  have hs := sigma_mem
  have hπ := Real.pi_gt_three
  rcases lt_trichotomy x sigma with hlt | heq | hgt
  · have h1 := lt_four_thirds_sin ⟨hx.1, hlt⟩
    have h2 : 4 / 3 * Real.sin x < sigma := by
      linarith [four_thirds_sin_sigma, Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hx.1] : -(π / 2) ≤ x) hs.2.le hlt]
    linarith [lt_four_thirds_sin ⟨hx.1.trans h1, h2⟩]
  · exact heq
  · have h1 := four_thirds_sin_lt ⟨hgt, hx.2⟩
    have h0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2
    rcases le_or_gt (4 / 3 * Real.sin x) sigma with h2 | h2
    · have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith : -(π / 2) ≤ 4 / 3 * Real.sin x) hs.2.le h2
      linarith [four_thirds_sin_sigma]
    · linarith [four_thirds_sin_lt (x := 4 / 3 * Real.sin x) ⟨h2, by linarith [hx.2]⟩]

/-! ### The crossings -/

/-- The first coordinates of the three crossings. -/
def cornerCoord : Fin 3 → ℝ := ![-sigma, 0, sigma]

/-- The three crossings of the waves: `(-σ, σ)`, `(0, 0)` and `(σ, -σ)`. -/
def crossing (i : Fin 3) : AngleTorus := pt (cornerCoord i) (-cornerCoord i)

/-- At every crossing `4/3 sin` fixes the coordinate. -/
theorem four_thirds_sin_cornerCoord (i : Fin 3) :
    4 / 3 * Real.sin (cornerCoord i) = cornerCoord i := by
  fin_cases i <;> simp [cornerCoord, four_thirds_sin_sigma]

/-- The coordinates of the crossings lie in `[-σ, σ]`. -/
theorem abs_cornerCoord_le (i : Fin 3) : |cornerCoord i| ≤ sigma := by
  fin_cases i <;> simp [cornerCoord, abs_of_pos sigma_pos, sigma_pos.le]

/-- The coordinates of the crossings are less than `π / 2` in absolute value. -/
theorem abs_cornerCoord_lt (i : Fin 3) : |cornerCoord i| < π / 2 :=
  (abs_cornerCoord_le i).trans_lt sigma_mem.2

/-- The three crossings are on the lower wave. -/
theorem crossing_mem_lower (i : Fin 3) (k : Fin 1) : crossing i ∈ range (lowerCurve k) :=
  pt_mem_range_lowerCurve_iff.2 ⟨0, by simp [four_thirds_sin_cornerCoord]⟩

/-- The three crossings are on the upper wave. -/
theorem crossing_mem_upper (i : Fin 3) (k : Fin 1) : crossing i ∈ range (upperCurve k) :=
  pt_mem_range_upperCurve_iff.2 ⟨0, by simp [four_thirds_sin_cornerCoord]⟩

/-- The three crossings differ. -/
theorem crossing_injective : Function.Injective crossing := by
  intro i j h
  obtain ⟨⟨m, hm⟩, -⟩ := pt_eq_iff.1 h
  have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul,
      show (m : ℝ) * (2 * π) = cornerCoord i - cornerCoord j by linarith,
      abs_of_pos Real.two_pi_pos]
    exact (abs_sub _ _).trans_lt
      (by linarith [abs_cornerCoord_lt i, abs_cornerCoord_lt j, Real.pi_pos])
  have h' : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  rw [Int.abs_lt_one_iff.1 h', Int.cast_zero, zero_mul, add_zero] at hm
  have := sigma_pos
  fin_cases i <;> fin_cases j <;> simp [cornerCoord] at hm ⊢ <;> linarith

/-- **The waves meet only in the three crossings.** -/
theorem exists_eq_crossing {q : AngleTorus} {k l : Fin 1} (ha : q ∈ range (lowerCurve k))
    (hb : q ∈ range (upperCurve l)) : ∃ i, q = crossing i := by
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_pt q
  have hy' : |y| ≤ π := abs_le.2 ⟨hy.1.le, hy.2⟩
  have hx' : |x| ≤ π := abs_le.2 ⟨hx.1.le, hx.2⟩
  have e1 := (pt_mem_range_lowerCurve_iff_of_abs_le hy').1 ha
  have e2 := (pt_mem_range_upperCurve_iff_of_abs_le hx').1 hb
  rw [e1, Real.sin_neg, mul_neg, neg_neg] at e2
  have hfix : 4 / 3 * Real.sin x = x ∧ (x = -sigma ∨ x = 0 ∨ x = sigma) := by
    rcases lt_trichotomy x 0 with h | h | h
    · have h' := eq_sigma_of_fixed (x := -x) ⟨by linarith, by linarith [hx.1]⟩
        (by rw [Real.sin_neg, mul_neg, Real.sin_neg, mul_neg, ← e2])
      have hx : x = -sigma := by linarith
      exact ⟨by rw [hx, Real.sin_neg, mul_neg, four_thirds_sin_sigma], Or.inl hx⟩
    · exact ⟨by rw [h, Real.sin_zero, mul_zero], Or.inr (Or.inl h)⟩
    · have h' := eq_sigma_of_fixed ⟨h, hx.2⟩ e2
      exact ⟨by rw [h', four_thirds_sin_sigma], Or.inr (Or.inr h')⟩
  rw [e1, hfix.1]
  rcases hfix.2 with h | h | h
  · exact ⟨0, by simp [crossing, cornerCoord, h]⟩
  · exact ⟨1, by simp [crossing, cornerCoord, h]⟩
  · exact ⟨2, by simp [crossing, cornerCoord, h]⟩

/-! ### Velocities -/

/-- The velocity of the lower wave. -/
theorem velocity_lowerCurve (i : Fin 1) (x : ℝ) :
    velocity (lowerCurve i) (Circle.exp (π + x)) =
      1 + ((-(4 / 3 * Real.cos x) : ℝ) : ℂ) * I := by
  have hd : HasDerivAt (fun θ : ℝ => ((π + (x + θ) : ℝ) : ℂ) +
      ((π + -(4 / 3 * Real.sin (x + θ)) : ℝ) : ℂ) * I)
      (1 + ((-(4 / 3 * Real.cos x) : ℝ) : ℂ) * I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => x + θ) 1 0 := (hasDerivAt_id 0).const_add x
    have h2 : HasDerivAt (fun θ : ℝ => π + -(4 / 3 * Real.sin (x + θ)))
        (-(4 / 3 * Real.cos x)) 0 := by
      simpa using ((h1.sin.const_mul (4 / 3 : ℝ)).neg).const_add π
    simpa [Pi.add_def] using (h1.const_add π).ofReal_comp.add (h2.ofReal_comp.mul_const I)
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := lowerCurve i) (s := Circle.exp (π + x))
    (fun θ => by rw [← Circle.exp_add, add_assoc, lowerCurve_exp, pt_eq_proj]) hd
  unfold velocity
  simpa using h

/-- The velocity of the upper wave. -/
theorem velocity_upperCurve (i : Fin 1) (y : ℝ) :
    velocity (upperCurve i) (Circle.exp (π + y)) =
      ((-(4 / 3 * Real.cos y) : ℝ) : ℂ) + I := by
  have hd : HasDerivAt (fun θ : ℝ => ((π + -(4 / 3 * Real.sin (y + θ)) : ℝ) : ℂ) +
      ((π + (y + θ) : ℝ) : ℂ) * I) (((-(4 / 3 * Real.cos y) : ℝ) : ℂ) + I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => y + θ) 1 0 := (hasDerivAt_id 0).const_add y
    have h2 : HasDerivAt (fun θ : ℝ => π + -(4 / 3 * Real.sin (y + θ)))
        (-(4 / 3 * Real.cos y)) 0 := by
      simpa using ((h1.sin.const_mul (4 / 3 : ℝ)).neg).const_add π
    simpa [Pi.add_def] using h2.ofReal_comp.add ((h1.const_add π).ofReal_comp.mul_const I)
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := upperCurve i) (s := Circle.exp (π + y))
    (fun θ => by rw [← Circle.exp_add, add_assoc, upperCurve_exp, pt_eq_proj]) hd
  unfold velocity
  simpa using h

/-- The velocities at the point of the parameters `π + x`, `π + y` form a frame of determinant
`1 - 16/9 cos x cos y`. -/
theorem im_conj_velocity_mul (i j : Fin 1) (x y : ℝ) :
    ((starRingEnd ℂ) (velocity (lowerCurve i) (Circle.exp (π + x))) *
      velocity (upperCurve j) (Circle.exp (π + y))).im =
      1 - 16 / 9 * (Real.cos x * Real.cos y) := by
  rw [velocity_lowerCurve, velocity_upperCurve]
  simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, add_re, add_im, one_re, one_im,
    mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
  ring

/-- **The frames at the crossings.**  The determinant is negative at the middle crossing and
positive at the two others. -/
theorem frame_crossing (i : Fin 3) :
    0 < (![1, -1, 1] i : ℝ) *
      (1 - 16 / 9 * (Real.cos (cornerCoord i) * Real.cos (cornerCoord i))) := by
  have hs := sigma_mem
  have hπ := Real.pi_pos
  have h : 0 ≤ Real.cos sigma ∧ Real.cos sigma < 1 / 2 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [sigma_pos], hs.2.le⟩, by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hs.2]) hs.1⟩
  fin_cases i <;> simp [cornerCoord] <;> nlinarith

/-- A parameter is of the form `π + x`. -/
theorem exists_exp_eq (s : Circle) : ∃ x, Circle.exp (π + x) = s :=
  ⟨((s / Circle.exp π : Circle) : ℂ).arg, by rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]⟩

/-- **The waves are transverse.** -/
theorem transverse (i j : Fin 1) {s t : Circle} (h : lowerCurve i s = upperCurve j t) :
    ((starRingEnd ℂ) (velocity (lowerCurve i) s) * velocity (upperCurve j) t).im ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_eq_crossing (q := lowerCurve i s) ⟨s, rfl⟩ ⟨t, h.symm⟩
  have hs : s = Circle.exp (π + cornerCoord k) := congrArg Prod.fst hk
  have ht : t = Circle.exp (π + -cornerCoord k) := congrArg Prod.snd (h.symm.trans hk)
  rw [hs, ht, im_conj_velocity_mul, Real.cos_neg]
  intro h0
  have := frame_crossing k
  rw [h0, mul_zero] at this
  exact lt_irrefl 0 this

/-- The lower wave is smooth in the angle. -/
theorem contMDiff_lowerCurve (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ => lowerCurve i (Circle.exp θ) := by
  refine AngleTorus.contMDiff_of_eq_proj (c := lowerCurve i)
    (φ := fun θ : ℝ => (θ : ℂ) + ((π + 4 / 3 * Real.sin θ : ℝ) : ℂ) * I) (fun θ => ?_) ?_
  · rw [AngleTorus.proj_ofReal_add]
    simp [lowerCurve, Circle.coe_exp, exp_ofReal_mul_I_im]
  · exact ofRealCLM.contDiff.add ((ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))).mul contDiff_const)

/-- The upper wave is smooth in the angle. -/
theorem contMDiff_upperCurve (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ => upperCurve i (Circle.exp θ) := by
  refine AngleTorus.contMDiff_of_eq_proj (c := upperCurve i)
    (φ := fun θ : ℝ => ((π + 4 / 3 * Real.sin θ : ℝ) : ℂ) + (θ : ℂ) * I) (fun θ => ?_) ?_
  · rw [AngleTorus.proj_ofReal_add]
    simp [upperCurve, Circle.coe_exp, exp_ofReal_mul_I_im]
  · exact (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))).add
      (ofRealCLM.contDiff.mul contDiff_const)

/-- The velocity of the lower wave does not vanish. -/
theorem velocity_lowerCurve_ne_zero (i : Fin 1) (s : Circle) :
    velocity (lowerCurve i) s ≠ 0 := by
  obtain ⟨x, rfl⟩ := exists_exp_eq s
  rw [velocity_lowerCurve]
  exact fun h => by simpa using congrArg Complex.re h

/-- The velocity of the upper wave does not vanish. -/
theorem velocity_upperCurve_ne_zero (i : Fin 1) (s : Circle) :
    velocity (upperCurve i) s ≠ 0 := by
  obtain ⟨x, rfl⟩ := exists_exp_eq s
  rw [velocity_upperCurve]
  exact fun h => by simpa using congrArg Complex.im h

end FurtherTheory.TrefoilDiagram
