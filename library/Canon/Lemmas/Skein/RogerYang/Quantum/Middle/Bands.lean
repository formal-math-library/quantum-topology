/-
Standing bands over plane curves for the congruence of three strands at a puncture.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.RogerYang.Quantum.Models

/-!
# Bands around the middle strand

The pictures in the congruence of the resolutions of three strands at a puncture are standing
bands of half-width `1 / 4` over plane curves, with three profiles: the two coefficients of a
rounded corner, the plateau of the common position of the crossing, and the step of its heights.
All the crossings happen over the point with first coordinate `-1 / 8`, in the scale `1 / 128`.

## Main definitions

* `Skein.RogerYang.Quantum.Middle.band`: a standing band over a curve.
* `Skein.RogerYang.Quantum.Middle.upperHeight`, `lowerHeight`: the heights of the joins of the
  upper and of the lower two strands.
* `Skein.RogerYang.Quantum.Middle.turnIn`, `turnOut`: the coefficients of a rounded corner.
* `Skein.RogerYang.Quantum.Middle.bump`, `step`, `levelCut`: the profiles.
* `Skein.RogerYang.Quantum.Middle.loose`, `joinedLow`, `joinedAround`: the contents of the ball.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

/-- The standing band over the curve `t ↦ (x t, y t, z t)`, `t ∈ T`. -/
def band (T : Set ℝ) (x y z : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun q : ℝ × ℝ => !₂[x q.1, y q.1, z q.1 + q.2]) '' (T ×ˢ Icc (-(1 / 4)) (1 / 4))

theorem mem_band {T : Set ℝ} {x y z : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ band T x y z ↔ ∃ t ∈ T, p 0 = x t ∧ p 1 = y t ∧ |p 2 - z t| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩
    exact ⟨t, ht, by simp, by simp, by simpa using abs_le.2 hσ⟩
  · rintro ⟨t, ht, h0, h1, h2⟩
    refine ⟨(t, p 2 - z t), ⟨ht, abs_le.1 h2⟩, ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1]

/-- Bands over curves which agree are equal. -/
theorem band_congr {T : Set ℝ} {x x' y y' z z' : ℝ → ℝ}
    (h : ∀ t ∈ T, x t = x' t ∧ y t = y' t ∧ z t = z' t) : band T x y z = band T x' y' z' :=
  image_congr fun q hq => by
    obtain ⟨h0, h1, h2⟩ := h q.1 hq.1
    rw [h0, h1, h2]

/-- A map which moves each point of a band to the point with the same parameters on another band
carries the one band onto the other. -/
theorem image_band {T : Set ℝ} {x x' y y' z z' : ℝ → ℝ}
    {D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t ∈ T, ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      D !₂[x t, y t, z t + σ] = !₂[x' t, y' t, z' t + σ]) :
    D '' band T x y z = band T x' y' z' := by
  rw [band, image_image]
  exact image_congr fun q hq => h q.1 hq.1 q.2 hq.2

/-- The height of the join of the upper two strands. -/
def upperHeight (x : ℝ) : ℝ :=
  2 - 2 * Real.smoothTransition ((x + 1) / 2)

/-- The height of the join of the lower two strands. -/
def lowerHeight (x : ℝ) : ℝ :=
  -(2 * Real.smoothTransition ((1 - x) / 2))

/-- The coefficient of the incoming half-axis of a rounded corner, with a minus sign. -/
def turnIn (t : ℝ) : ℝ :=
  (t - smoothAbs t) / 2

/-- The coefficient of the outgoing half-axis of a rounded corner. -/
def turnOut (t : ℝ) : ℝ :=
  (t + smoothAbs t) / 2

/-- The plateau `1` on `[-1 / 2, 1 / 2]`, `0` off `(-1, 1)`. -/
def bump (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * (x * x))

/-- The step `1` left of `-3 / 4`, `0` right of `-1 / 2`. -/
def step (x : ℝ) : ℝ :=
  Real.smoothTransition (-4 * x - 2)

/-- The cut-off `1` on `[-5 / 2, 5 / 2]`, `0` off `(-3, 3)`. -/
def levelCut (z : ℝ) : ℝ :=
  Real.smoothTransition (2 * (3 - z)) * Real.smoothTransition (2 * (3 + z))

/-- The first coordinate of the corner coordinate `t`: `-1 / 8 + t / 128`. -/
def cornerTime (x : ℝ) : ℝ :=
  128 * x + 16

/-- The content of the ball of a link that joins the upper two strands on the south side. -/
def loose : Set (EuclideanSpace ℝ (Fin 3)) :=
  band (Icc (-3) 3) id (fun x => -hill x) upperHeight ∪
    band (Icc (-3) 0) id (fun _ => 0) fun _ => -2

/-- The content of the ball of a link that joins the lower two strands on the south side. -/
def joinedLow : Set (EuclideanSpace ℝ (Fin 3)) :=
  band (Icc (-3) 0) id (fun _ => 0) (fun _ => 2) ∪
    band (Icc (-3) 3) id (fun x => -hill x) lowerHeight

/-- The first coordinate of the join of the highest and the lowest strand. -/
def aroundX (t : ℝ) : ℝ :=
  -(1 / 8) - smoothAbs t / 128

/-- The content of the ball of a link that joins the highest and the lowest strand on the west
and runs straight into the puncture between them. -/
def joinedAround : Set (EuclideanSpace ℝ (Fin 3)) :=
  band (Icc (-368) 368) aroundX (fun t => bump (aroundX t) * (t / 256))
      (fun t => (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t))) ∪
    band (Icc 0 3) id (fun _ => 0) fun _ => 0

theorem contDiff_upperHeight : ContDiff ℝ ∞ upperHeight :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem contDiff_lowerHeight : ContDiff ℝ ∞ lowerHeight :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).neg

theorem contDiff_turnIn : ContDiff ℝ ∞ turnIn :=
  (contDiff_id.sub contDiff_smoothAbs).div_const 2

theorem contDiff_turnOut : ContDiff ℝ ∞ turnOut :=
  (contDiff_id.add contDiff_smoothAbs).div_const 2

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_levelCut : ContDiff ℝ ∞ levelCut :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_cornerTime : ContDiff ℝ ∞ cornerTime :=
  (contDiff_const.mul contDiff_id).add contDiff_const

theorem upperHeight_mem (x : ℝ) : upperHeight x ∈ Icc (0 : ℝ) 2 := by
  have h0 := Real.smoothTransition.nonneg ((x + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((x + 1) / 2)
  constructor <;> simp only [upperHeight] <;> linarith

theorem upperHeight_of_le {x : ℝ} (h : x ≤ -1) : upperHeight x = 2 := by
  rw [upperHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem upperHeight_of_ge {x : ℝ} (h : 1 ≤ x) : upperHeight x = 0 := by
  rw [upperHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem lowerHeight_mem (x : ℝ) : lowerHeight x ∈ Icc (-2 : ℝ) 0 := by
  have h0 := Real.smoothTransition.nonneg ((1 - x) / 2)
  have h1 := Real.smoothTransition.le_one ((1 - x) / 2)
  constructor <;> simp only [lowerHeight] <;> linarith

theorem lowerHeight_of_le {x : ℝ} (h : x ≤ -1) : lowerHeight x = -2 := by
  rw [lowerHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem lowerHeight_of_ge {x : ℝ} (h : 1 ≤ x) : lowerHeight x = 0 := by
  rw [lowerHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem turnOut_sub_turnIn (t : ℝ) : turnOut t - turnIn t = smoothAbs t := by
  simp only [turnIn, turnOut]
  ring

theorem turnOut_add_turnIn (t : ℝ) : turnOut t + turnIn t = t := by
  simp only [turnIn, turnOut]
  ring

theorem turnIn_nonpos (t : ℝ) : turnIn t ≤ 0 := by
  rw [turnIn]
  linarith [le_abs_self t, abs_le_smoothAbs t]

theorem turnOut_nonneg (t : ℝ) : 0 ≤ turnOut t := by
  rw [turnOut]
  linarith [neg_abs_le t, abs_le_smoothAbs t]

theorem turnOut_of_le {t : ℝ} (h : t ≤ -(3 / 2)) : turnOut t = 0 := by
  rw [turnOut, smoothAbs_eq_abs_of_le (le_abs.2 (Or.inr (by linarith))),
    abs_of_nonpos (by linarith)]
  ring

theorem turnIn_of_le {t : ℝ} (h : t ≤ -(3 / 2)) : turnIn t = t := by
  linarith [turnOut_add_turnIn t, turnOut_of_le h]

theorem turnIn_of_ge {t : ℝ} (h : 3 / 2 ≤ t) : turnIn t = 0 := by
  rw [turnIn, smoothAbs_eq_abs_of_le (le_abs.2 (Or.inl h)), abs_of_nonneg (by linarith)]
  ring

theorem turnOut_of_ge {t : ℝ} (h : 3 / 2 ≤ t) : turnOut t = t := by
  linarith [turnOut_add_turnIn t, turnIn_of_ge h]

theorem turnIn_neg (t : ℝ) : turnIn (-t) = -turnOut t := by
  simp only [turnIn, turnOut, smoothAbs_neg]
  ring

theorem turnOut_neg (t : ℝ) : turnOut (-t) = -turnIn t := by
  simp only [turnIn, turnOut, smoothAbs_neg]
  ring

theorem bump_mem (x : ℝ) : bump x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem bump_of_abs_le {x : ℝ} (h : |x| ≤ 1 / 2) : bump x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

theorem bump_of_le_abs {x : ℝ} (h : 3 / 4 ≤ |x|) : bump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

theorem step_mem (x : ℝ) : step x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_of_le {x : ℝ} (h : x ≤ -(3 / 4)) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_of_ge {x : ℝ} (h : -(1 / 2) ≤ x) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem levelCut_of_mem {z : ℝ} (h : z ∈ Icc (-(5 / 2) : ℝ) (5 / 2)) : levelCut z = 1 := by
  rw [levelCut, Real.smoothTransition.one_of_one_le (by linarith [h.2]),
    Real.smoothTransition.one_of_one_le (by linarith [h.1]), mul_one]

theorem levelCut_of_le_abs {z : ℝ} (h : 3 ≤ |z|) : levelCut z = 0 := by
  rcases le_abs.1 h with h | h
  · rw [levelCut, Real.smoothTransition.zero_of_nonpos (x := 2 * (3 - z)) (by linarith), zero_mul]
  · rw [levelCut, Real.smoothTransition.zero_of_nonpos (x := 2 * (3 + z)) (by linarith), mul_zero]

end Skein.RogerYang.Quantum.Middle
