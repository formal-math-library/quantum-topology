/-
A smooth map of the cube onto the ball, and tangles in a box as tangles in a ball.
-/
import Canon.Knot.BallTangle
import Canon.Lemmas.Tangle.SkeletonLink

/-!
# The cube and the ball

The map `p ↦ p / √(‖p‖² + g(x) g(y) g(z))`, where `p = (x, y, z)` and `g(x) = (1 - x²) / (1 + x²)`,
is smooth on all of space. It takes the cube `[-1, 1]³` bijectively onto the ball of radius one, and
the faces of the cube onto the sphere. Away from the edges of the cube it is an immersion.

* `SharedLemmasB.bijOn_cubeToBall`: the map is a bijection of the cube onto the ball.
* `SharedLemmasB.bijOn_boxToBall`: after a rescaling, it takes the box of a tangle onto the ball.
* `SharedLemmasB.toBallTangle`: a tangle in a box whose arcs cross the top and the bottom face
  transversally is carried by this map to a tangle in the ball.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace SharedLemmasB

variable {p q : EuclideanSpace ℝ (Fin 3)}

/-- The function `(1 - x²) / (1 + x²)`: positive between `-1` and `1`, and zero at both. -/
def gap (x : ℝ) : ℝ := (1 - x ^ 2) / (1 + x ^ 2)

/-- The function `gap` is positive between `-1` and `1`. -/
theorem gap_pos {x : ℝ} (h : |x| < 1) : 0 < gap x :=
  div_pos (by nlinarith [sq_lt_one_iff_abs_lt_one x |>.2 h]) (by positivity)

/-- The function `gap` is not negative on `[-1, 1]`. -/
theorem gap_nonneg {x : ℝ} (h : |x| ≤ 1) : 0 ≤ gap x :=
  div_nonneg (by nlinarith [sq_le_one_iff_abs_le_one x |>.2 h]) (by positivity)

/-- The function `gap` vanishes at `-1` and at `1`. -/
theorem gap_eq_zero {x : ℝ} (h : |x| = 1) : gap x = 0 := by
  rw [gap, ← sq_abs, h]
  simp

/-- The values of `gap` lie between `-1` and `1`. -/
theorem abs_gap_le_one (x : ℝ) : |gap x| ≤ 1 := by
  rw [gap, abs_div, div_le_one (by positivity), abs_of_pos (by positivity : 0 < 1 + x ^ 2), abs_le]
  constructor <;> nlinarith [sq_nonneg x]

/-- The function decreases with the distance from zero. -/
theorem gap_anti {x y : ℝ} (h : |x| ≤ |y|) : gap y ≤ gap x := by
  have h2 := sq_le_sq.2 h
  rw [gap, gap, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The derivative of `gap` is `-4x / (1 + x²)²`. -/
theorem hasDerivAt_gap (x : ℝ) : HasDerivAt gap (-(4 * x) / (1 + x ^ 2) ^ 2) x := by
  have h := ((hasDerivAt_pow 2 x).const_sub 1).div ((hasDerivAt_pow 2 x).const_add 1)
    (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  refine h.congr_deriv ?_
  congr 1
  simp
  ring

/-- The function `gap` is smooth. -/
theorem contDiff_gap : ContDiff ℝ ∞ gap :=
  (contDiff_const.sub (contDiff_id.pow 2)).div (contDiff_const.add (contDiff_id.pow 2))
    fun x => by positivity

/-- The product of the three values of `gap` at the coordinates of a point: positive in the open
cube, and zero on its boundary. -/
def cubeGap (p : EuclideanSpace ℝ (Fin 3)) : ℝ := gap (p 0) * gap (p 1) * gap (p 2)

/-- The function `cubeGap` is positive in the open cube. -/
theorem cubeGap_pos (h : ∀ i, |p i| < 1) : 0 < cubeGap p :=
  mul_pos (mul_pos (gap_pos (h 0)) (gap_pos (h 1))) (gap_pos (h 2))

/-- The function `cubeGap` is not negative on the cube. -/
theorem cubeGap_nonneg (h : ∀ i, |p i| ≤ 1) : 0 ≤ cubeGap p :=
  mul_nonneg (mul_nonneg (gap_nonneg (h 0)) (gap_nonneg (h 1))) (gap_nonneg (h 2))

/-- The function `cubeGap` vanishes at points with a coordinate `-1` or `1`. -/
theorem cubeGap_eq_zero {i : Fin 3} (h : |p i| = 1) : cubeGap p = 0 := by
  unfold cubeGap
  fin_cases i
  · rw [show gap (p 0) = 0 from gap_eq_zero h, zero_mul, zero_mul]
  · rw [show gap (p 1) = 0 from gap_eq_zero h, mul_zero, zero_mul]
  · rw [show gap (p 2) = 0 from gap_eq_zero h, mul_zero]

/-- The square of the number by which a point is divided. -/
def cubeScale (p : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖p‖ ^ 2 + cubeGap p

/-- The square of the norm is the sum of the squares of the three coordinates. -/
theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The square of a coordinate is at most the square of the norm. -/
theorem sq_apply_le (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : p i ^ 2 ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- The number by whose square root a point is divided is positive. -/
theorem cubeScale_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < cubeScale p := by
  rw [cubeScale]
  by_cases h : ∀ i, |p i| < 1
  · have := cubeGap_pos h
    positivity
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hp := sq_apply_le p i
    rw [← sq_abs] at hp
    rcases hi.eq_or_lt with h1 | h1
    · rw [cubeGap_eq_zero h1.symm, add_zero]
      nlinarith
    · have h2 : |cubeGap p| ≤ 1 := by
        rw [cubeGap, abs_mul, abs_mul]
        exact mul_le_one₀ (mul_le_one₀ (abs_gap_le_one _) (abs_nonneg _) (abs_gap_le_one _))
          (abs_nonneg _) (abs_gap_le_one _)
      nlinarith [neg_abs_le (cubeGap p)]

/-- The map of the cube `[-1, 1]³` onto the ball of radius one. -/
def cubeToBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (√(cubeScale p))⁻¹ • p

/-- The coordinates of a point are smooth functions. -/
theorem contDiff_apply_euclidean (i : Fin 3) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  (contDiff_euclidean.1 contDiff_id) i

/-- The function `cubeScale` is smooth. -/
theorem contDiff_cubeScale : ContDiff ℝ ∞ cubeScale :=
  (contDiff_id.norm_sq ℝ).add (((contDiff_gap.comp (contDiff_apply_euclidean 0)).mul
    (contDiff_gap.comp (contDiff_apply_euclidean 1))).mul
      (contDiff_gap.comp (contDiff_apply_euclidean 2)))

/-- The map of the cube onto the ball is smooth on all of space. -/
theorem contDiff_cubeToBall : ContDiff ℝ ∞ cubeToBall :=
  ((contDiff_cubeScale.sqrt fun p => (cubeScale_pos p).ne').inv fun p =>
    (Real.sqrt_pos.2 (cubeScale_pos p)).ne').smul contDiff_id

/-- The image of a point, scaled back. -/
theorem sqrt_smul_cubeToBall (p : EuclideanSpace ℝ (Fin 3)) :
    √(cubeScale p) • cubeToBall p = p := by
  rw [cubeToBall, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (cubeScale_pos p)).ne', one_smul]

/-- The distance of the image from the centre. -/
theorem norm_cubeToBall_sq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖cubeToBall p‖ ^ 2 = 1 - cubeGap p / cubeScale p := by
  have h := cubeScale_pos p
  rw [cubeToBall, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h.le, eq_sub_iff_add_eq, inv_mul_eq_div, ← add_div]
  exact div_self h.ne'

/-- Points inside the cube go into the open ball. -/
theorem cubeToBall_mem_ball (h : ∀ i, |p i| < 1) : cubeToBall p ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_cubeToBall_sq]
  exact sub_lt_self _ (div_pos (cubeGap_pos h) (cubeScale_pos p))

/-- Points of the boundary of the cube go onto the sphere. -/
theorem cubeToBall_mem_sphere {i : Fin 3} (h : |p i| = 1) :
    cubeToBall p ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    norm_cubeToBall_sq, cubeGap_eq_zero h, zero_div, sub_zero]

/-- The cube `[-1, 1]³`. -/
def cube : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i| ≤ 1}

/-- On a ray from the centre the image moves outwards as long as the point stays in the cube. -/
theorem eq_one_of_cubeToBall_smul {c : ℝ} (hc : 1 ≤ c) (hp : p ≠ 0) (h : c • p ∈ cube)
    (he : cubeToBall (c • p) = cubeToBall p) : c = 1 := by
  have hpc : ∀ i, |p i| ≤ |(c • p) i| := fun i => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < c)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have hpC : p ∈ cube := fun i => (hpc i).trans (h i)
  have hn : 0 < ‖p‖ ^ 2 := by positivity
  have h1 := norm_cubeToBall_sq p
  rw [← he, norm_cubeToBall_sq, sub_right_inj, div_eq_div_iff (cubeScale_pos _).ne'
    (cubeScale_pos _).ne', cubeScale, cubeScale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  have hle : cubeGap (c • p) ≤ cubeGap p := by
    have h0 := fun i => gap_anti (hpc i)
    have hq := fun i => gap_nonneg (h i)
    exact mul_le_mul (mul_le_mul (h0 0) (h0 1) (hq 1) ((hq 0).trans (h0 0))) (h0 2) (hq 2)
      (mul_nonneg ((hq 0).trans (h0 0)) ((hq 1).trans (h0 1)))
  have h2 : cubeGap (c • p) = c ^ 2 * cubeGap p := by
    refine mul_right_cancel₀ hn.ne' ?_
    linear_combination h1
  by_cases h0 : cubeGap p = 0
  · obtain ⟨i, hi⟩ : ∃ i, |p i| = 1 := by
      by_contra hne
      push Not at hne
      exact (cubeGap_pos fun i => (hpC i).lt_of_ne (hne i)).ne' h0
    have := h i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hi, mul_one,
      abs_of_pos (by linarith : 0 < c)] at this
    exact le_antisymm this hc
  · have hpos := (cubeGap_nonneg hpC).lt_of_ne' h0
    have : c ^ 2 ≤ 1 := le_of_mul_le_mul_right (by linarith) hpos
    nlinarith

/-- The map is injective on the cube. -/
theorem injOn_cubeToBall : InjOn cubeToBall cube := by
  have key : ∀ {p q}, p ∈ cube → q ∈ cube → cubeToBall p = cubeToBall q →
      √(cubeScale p) ≤ √(cubeScale q) → p = q := fun {p q} hp hq h hle => by
    have hsp := Real.sqrt_pos.2 (cubeScale_pos p)
    have hqp : q = (√(cubeScale q) / √(cubeScale p)) • p := by
      conv_lhs => rw [← sqrt_smul_cubeToBall q, ← h, cubeToBall, smul_smul, ← div_eq_mul_inv]
    by_cases hp0 : p = 0
    · rw [hqp, hp0, smul_zero]
    · have h1 := eq_one_of_cubeToBall_smul ((one_le_div hsp).2 hle) hp0 (hqp ▸ hq)
        (by rw [← hqp, h])
      rw [hqp, h1, one_smul]
  intro p hp q hq h
  rcases le_total √(cubeScale p) √(cubeScale q) with hle | hle
  · exact key hp hq h hle
  · exact (key hq hp h.symm hle).symm

/-- The map takes the cube onto the ball. -/
theorem bijOn_cubeToBall : BijOn cubeToBall cube (closedBall 0 1) := by
  refine ⟨fun p hp => ?_, injOn_cubeToBall, fun q hq => ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_cubeToBall_sq]
    exact sub_le_self _ (div_nonneg (cubeGap_nonneg hp) (cubeScale_pos p).le)
  · by_cases hq0 : q = 0
    · exact ⟨0, fun i => by simp, by rw [hq0, cubeToBall, smul_zero]⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => |q i|
    have hm : 0 < |q i| := by
      refine (abs_nonneg _).lt_of_ne' fun h => hq0 ?_
      ext j
      exact abs_nonpos_iff.1 ((hi j).trans h.le)
    set p := |q i|⁻¹ • q with hp
    have hpj : ∀ j, |p j| = |q i|⁻¹ * |q j| := fun j => by
      rw [hp, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hm)]
    have h1 : ‖cubeToBall p‖ = 1 := mem_sphere_zero_iff_norm.1
      (cubeToBall_mem_sphere (i := i) (by rw [hpj, inv_mul_cancel₀ hm.ne']))
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      (f := fun t => ‖cubeToBall (t • p)‖) (contDiff_cubeToBall.continuous.comp
        (continuous_id.smul continuous_const)).norm.continuousOn
      (show ‖q‖ ∈ Icc _ _ from ⟨by simp [cubeToBall], by
        rw [one_smul, h1]
        exact mem_closedBall_zero_iff.1 hq⟩)
    refine ⟨t • p, fun j => ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hpj, abs_of_nonneg ht.1]
      refine mul_le_one₀ ht.2 (by positivity) ?_
      rw [inv_mul_le_one₀ hm]
      exact hi j
    · have hc : cubeToBall (t • p) = ((√(cubeScale (t • p)))⁻¹ * t * |q i|⁻¹) • q := by
        rw [cubeToBall, hp, smul_smul, smul_smul, mul_assoc]
      have ht0 := ht.1
      have hn : 0 ≤ (√(cubeScale (t • p)))⁻¹ * t * |q i|⁻¹ := by positivity
      have h' : ‖cubeToBall (t • p)‖ = ‖q‖ := h
      rw [hc, norm_smul, Real.norm_of_nonneg hn, mul_eq_right₀ (norm_ne_zero_iff.2 hq0)] at h'
      rw [hc, h', one_smul]

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {P' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}

/-- The coordinates of the velocity of a curve. -/
private theorem hasDerivAt_apply (hP : HasDerivAt P P' t) (i : Fin 3) :
    HasDerivAt (fun s => P s i) (P' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hP

/-- The derivative of `cubeGap` along a curve. -/
private theorem hasDerivAt_cubeGap (hP : HasDerivAt P P' t) :
    HasDerivAt (fun s => cubeGap (P s))
      ((-(4 * P t 0) / (1 + P t 0 ^ 2) ^ 2 * P' 0 * gap (P t 1) +
          gap (P t 0) * (-(4 * P t 1) / (1 + P t 1 ^ 2) ^ 2 * P' 1)) * gap (P t 2) +
        gap (P t 0) * gap (P t 1) * (-(4 * P t 2) / (1 + P t 2 ^ 2) ^ 2 * P' 2)) t :=
  have h : ∀ i, HasDerivAt (fun s => gap (P s i)) (-(4 * P t i) / (1 + P t i ^ 2) ^ 2 * P' i) t :=
    fun i => HasDerivAt.comp (h := fun s => P s i) t (hasDerivAt_gap (P t i))
      (hasDerivAt_apply hP i)
  ((h 0).mul (h 1)).mul (h 2)

/-- The velocity of a curve inside the cube does not vanish on the ball. -/
theorem deriv_cubeToBall_comp_ne_zero (hP : HasDerivAt P P' t)
    (ht : ∀ i, |P t i| < 1) (h0 : P' ≠ 0) : deriv (fun s => cubeToBall (P s)) t ≠ 0 := by
  intro hf0
  have hf : HasDerivAt (fun s => cubeToBall (P s)) 0 t := by
    rw [← hf0]
    exact ((contDiff_cubeToBall.differentiable (by simp)).differentiableAt.comp t
      hP.differentiableAt).hasDerivAt
  have hs := (contDiff_cubeScale.sqrt fun p => (cubeScale_pos p).ne').differentiable (by simp)
  obtain ⟨r', hr⟩ : ∃ r', HasDerivAt (fun s => √(cubeScale (P s))) r' t :=
    ⟨_, (hs.differentiableAt.comp t hP.differentiableAt).hasDerivAt⟩
  set r := √(cubeScale (P t)) with hrt
  have hr0 : 0 < r := Real.sqrt_pos.2 (cubeScale_pos _)
  have e1 : r • P' = r' • P t := by
    have h : HasDerivAt (fun s => √(cubeScale (P s)) • cubeToBall (P s)) _ t := hr.smul hf
    simp only [sqrt_smul_cubeToBall, smul_zero, zero_add] at h
    rw [hP.unique h, smul_comm, sqrt_smul_cubeToBall]
  have e2 : r * inner ℝ (P t) P' = r' * ‖P t‖ ^ 2 := by
    rw [← real_inner_smul_right, e1, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e3 : ∀ i, r * P' i = r' * P t i := fun i => congrArg (fun v => v.ofLp i) e1
  have hsq : ∀ s, √(cubeScale (P s)) * √(cubeScale (P s)) = ‖P s‖ ^ 2 + cubeGap (P s) := fun s =>
    Real.mul_self_sqrt (cubeScale_pos _).le
  have e4 := (hr.mul hr).unique
    ((hP.norm_sq.add (hasDerivAt_cubeGap hP)).congr_of_eventuallyEq (.of_forall hsq))
  have e5 := hsq t
  have hk : ∀ i, r * (-(4 * P t i) / (1 + P t i ^ 2) ^ 2 * P' i) =
      -r' * ((4 * P t i ^ 2) / (1 + P t i ^ 2) ^ 2) := fun i => by
    rw [mul_left_comm, e3]
    ring
  have hg : ∀ i, 0 < gap (P t i) := fun i => gap_pos (ht i)
  set k : Fin 3 → ℝ := fun i => (4 * P t i ^ 2) / (1 + P t i ^ 2) ^ 2 with hkdef
  have hk0 : ∀ i, 0 ≤ k i := fun i => by positivity
  have e6 : r' * (2 * cubeGap (P t) + ((k 0 * gap (P t 1) + gap (P t 0) * k 1) * gap (P t 2) +
      gap (P t 0) * gap (P t 1) * k 2)) = 0 := by
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp only [hkdef]
    linear_combination r * e4 - 2 * r' * e5 + 2 * e2 + gap (P t 1) * gap (P t 2) * h0 +
      gap (P t 0) * gap (P t 2) * h1 + gap (P t 0) * gap (P t 1) * h2
  have hpos : 0 < 2 * cubeGap (P t) + ((k 0 * gap (P t 1) + gap (P t 0) * k 1) * gap (P t 2) +
      gap (P t 0) * gap (P t 1) * k 2) := by
    have := cubeGap_pos ht
    have := hk0 0
    have := hk0 1
    have := hk0 2
    have := hg 0
    have := hg 1
    have := hg 2
    positivity
  rw [(mul_eq_zero.1 e6).resolve_right hpos.ne', zero_smul] at e1
  exact h0 ((smul_eq_zero.1 e1).resolve_left hr0.ne')

/-- The curve is not tangent to the sphere where the curve in the cube crosses the top or bottom
face. -/
theorem inner_deriv_cubeToBall_comp_ne_zero
    (hP : HasDerivAt P P' t) (h0 : |P t 0| < 1) (h1 : |P t 1| < 1) (h2 : |P t 2| = 1)
    (h : P' 2 ≠ 0) : inner ℝ (deriv (fun s => cubeToBall (P s)) t) (cubeToBall (P t)) ≠ 0 := by
  intro h0'
  have hf : HasDerivAt (fun s => cubeToBall (P s)) _ t :=
    ((contDiff_cubeToBall.differentiable (by simp)).differentiableAt.comp t
      hP.differentiableAt).hasDerivAt
  have hD : HasDerivAt (fun s => cubeScale (P s)) _ t :=
    ((contDiff_cubeScale.differentiable (by simp)).differentiableAt.comp t
      hP.differentiableAt).hasDerivAt
  have hD0 := cubeScale_pos (P t)
  have hQ0 : cubeGap (P t) = 0 := cubeGap_eq_zero h2
  have e := hf.norm_sq.unique ((((hasDerivAt_cubeGap hP).div hD hD0.ne').const_sub 1
    ).congr_of_eventuallyEq (.of_forall fun s => norm_cubeToBall_sq (P s)))
  rw [real_inner_comm] at h0'
  simp only [hQ0, gap_eq_zero h2, zero_mul, mul_zero, zero_add, sub_zero] at e
  have e' : gap (P t 0) * gap (P t 1) * (-(4 * P t 2) / (1 + P t 2 ^ 2) ^ 2 * P' 2) *
      cubeScale (P t) / cubeScale (P t) ^ 2 = 0 := by
    rw [← neg_eq_zero, ← e]
    exact mul_eq_zero_of_right _ h0'
  have h3 : P t 2 ≠ 0 := fun h => by simp [h] at h2
  refine absurd e' (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (gap_pos h0).ne'
    (gap_pos h1).ne') (mul_ne_zero (div_ne_zero (neg_ne_zero.2 (mul_ne_zero four_ne_zero h3)) ?_)
      h)) hD0.ne') (pow_ne_zero 2 hD0.ne'))
  positivity

/-- The box `[0, w] × [-1, 1] × [0, h]` rescaled to the cube `[-1, 1]³`. -/
def boxToCube (w h : ℝ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  TangleB.tripleOfEuclid.symm (2 / w * q.1 - 1, q.2.1, 2 / h * q.2.2 - 1)

/-- The three coordinates of a rescaled point of the box. -/
theorem boxToCube_apply (w h : ℝ) (q : ℝ × ℝ × ℝ) :
    boxToCube w h q 0 = 2 / w * q.1 - 1 ∧ boxToCube w h q 1 = q.2.1 ∧
      boxToCube w h q 2 = 2 / h * q.2.2 - 1 := by
  have := TangleB.tripleOfEuclid.apply_symm_apply (2 / w * q.1 - 1, q.2.1, 2 / h * q.2.2 - 1)
  rw [TangleB.tripleOfEuclid_apply, Prod.mk.injEq, Prod.mk.injEq] at this
  exact this

/-- The map of the box `[0, w] × [-1, 1] × [0, h]` onto the ball of radius one. -/
def boxToBall (w h : ℝ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := cubeToBall (boxToCube w h q)

variable {w h : ℝ}

/-- The rescaling of the box is smooth. -/
theorem contDiff_boxToCube (w h : ℝ) : ContDiff ℝ ∞ (boxToCube w h) :=
  TangleB.tripleOfEuclid.symm.contDiff.comp
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub contDiff_const)))

/-- The map of the box onto the ball is smooth. -/
theorem contDiff_boxToBall (w h : ℝ) : ContDiff ℝ ∞ (boxToBall w h) :=
  contDiff_cubeToBall.comp (contDiff_boxToCube w h)

/-- The velocity of a curve in the cube. -/
theorem hasDerivAt_boxToCube {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    HasDerivAt (fun s => boxToCube w h (γ s)) (TangleB.tripleOfEuclid.symm
      (2 / w * (deriv γ t).1, (deriv γ t).2.1, 2 / h * (deriv γ t).2.2)) t := by
  have hd := (hγ.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  have h3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  exact TangleB.tripleOfEuclid.symm.hasFDerivAt.comp_hasDerivAt t
    (((h1.const_mul (2 / w)).sub_const 1).prodMk (h3.prodMk ((h4.const_mul (2 / h)).sub_const 1)))

/-- A number lies between `0` and `w` exactly when the rescaled number lies between `-1`
and `1`. -/
private theorem abs_rescale_le (hw : 0 < w) (x : ℝ) : |2 / w * x - 1| ≤ 1 ↔ 0 ≤ x ∧ x ≤ w := by
  rw [abs_le, div_mul_eq_mul_div]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 0 ≤ 2 * x / w := by linarith
    have h2' : 2 * x / w ≤ 2 := by linarith
    rw [le_div_iff₀ hw] at h1'
    rw [div_le_iff₀ hw] at h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h1' : 0 ≤ 2 * x / w := by positivity
    have h2' : 2 * x / w ≤ 2 := by
      rw [div_le_iff₀ hw]
      linarith
    constructor <;> linarith

private theorem abs_rescale_lt (hw : 0 < w) {x : ℝ} (h1 : 0 < x) (h2 : x < w) :
    |2 / w * x - 1| < 1 := by
  rw [abs_lt, div_mul_eq_mul_div]
  have h1' : 0 < 2 * x / w := by positivity
  have h2' : 2 * x / w < 2 := by
    rw [div_lt_iff₀ hw]
    linarith
  constructor <;> linarith

/-- The map takes the box onto the ball. -/
theorem bijOn_boxToBall (hw : 0 < w) (hh : 0 < h) :
    BijOn (boxToBall w h) (Icc 0 w ×ˢ Icc (-1) 1 ×ˢ Icc 0 h) (closedBall 0 1) := by
  refine bijOn_cubeToBall.comp ⟨fun q hq i => ?_, fun q _ q' _ he => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := boxToCube_apply w h q
    fin_cases i
    · exact h1 ▸ (abs_rescale_le hw _).2 hq.1
    · exact h2 ▸ abs_le.2 hq.2.1
    · exact h3 ▸ (abs_rescale_le hh _).2 hq.2.2
  · have := TangleB.tripleOfEuclid.symm.injective he
    simp only [Prod.mk.injEq, sub_left_inj, mul_eq_mul_left_iff, div_eq_zero_iff, hw.ne', hh.ne',
      OfNat.ofNat_ne_zero, or_self, or_false] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)
  · have e : ∀ {w : ℝ}, 0 < w → ∀ x, 2 / w * ((x + 1) * w / 2) - 1 = x := fun hw x => by
      field_simp
      ring
    refine ⟨((p 0 + 1) * w / 2, p 1, (p 2 + 1) * h / 2), ⟨(abs_rescale_le hw _).1 ?_,
      abs_le.1 (hp 1), (abs_rescale_le hh _).1 ?_⟩, ?_⟩
    · rw [e hw]
      exact hp 0
    · rw [e hh]
      exact hp 2
    · rw [boxToCube, e hw, e hh]
      exact TangleB.tripleOfEuclid.symm_apply_apply p

/-- Points of the open box go to points of the open cube. -/
theorem abs_boxToCube_lt {q : ℝ × ℝ × ℝ} (hq : q ∈ TangleB.openBox w h) (i : Fin 3) :
    |boxToCube w h q i| < 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hq
  obtain ⟨h1, h2, h3⟩ := boxToCube_apply w h q
  fin_cases i
  · exact h1 ▸ abs_rescale_lt (a1.trans a2) a1 a2
  · exact h2 ▸ abs_lt.2 ⟨a3, a4⟩
  · exact h3 ▸ abs_rescale_lt (a5.trans a6) a5 a6

/-- Points of the two end segments go to points that lie inside a horizontal face of the cube. -/
theorem abs_boxToCube_end (hh : 0 < h) {q : ℝ × ℝ × ℝ} (hq : q ∈ TangleB.endLines w h) :
    |boxToCube w h q 0| < 1 ∧ |boxToCube w h q 1| < 1 ∧ |boxToCube w h q 2| = 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := hq
  obtain ⟨h1, h2, h3⟩ := boxToCube_apply w h q
  rw [h1, h2, h3, a3]
  refine ⟨abs_rescale_lt (a1.trans a2) a1 a2, by simp, ?_⟩
  rcases a4 with a4 | a4
  · rw [a4]
    simp
  · rw [a4, div_mul_cancel₀ _ hh.ne']
    norm_num

/-- The velocity of a curve inside the box does not vanish on the ball. -/
theorem deriv_boxToBall_ne_zero (hw : 0 < w) (hh : 0 < h) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {t : ℝ} (hq : γ t ∈ TangleB.openBox w h) (h0 : deriv γ t ≠ 0) :
    deriv (fun s => boxToBall w h (γ s)) t ≠ 0 := by
  refine deriv_cubeToBall_comp_ne_zero (hasDerivAt_boxToCube hγ t) (abs_boxToCube_lt hq)
    fun e => h0 ?_
  rw [ContinuousLinearEquiv.map_eq_zero_iff] at e
  simp only [Prod.mk_eq_zero, mul_eq_zero, div_eq_zero_iff, hw.ne', hh.ne', OfNat.ofNat_ne_zero,
    or_self, false_or] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

/-- The image of a curve that crosses the top or the bottom face is not tangent to the sphere. -/
theorem inner_deriv_boxToBall_ne_zero (hh : 0 < h) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {t : ℝ} (hq : γ t ∈ TangleB.endLines w h) (h0 : (deriv γ t).2.2 ≠ 0) :
    inner ℝ (deriv (fun s => boxToBall w h (γ s)) t) (boxToBall w h (γ t)) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := abs_boxToCube_end hh hq
  refine inner_deriv_cubeToBall_comp_ne_zero (hasDerivAt_boxToCube hγ t) h1 h2 h3 ?_
  have e := TangleB.tripleOfEuclid.apply_symm_apply
    (2 / w * (deriv γ t).1, (deriv γ t).2.1, 2 / h * (deriv γ t).2.2)
  rw [TangleB.tripleOfEuclid_apply, Prod.mk.injEq, Prod.mk.injEq] at e
  rw [e.2.2]
  exact mul_ne_zero (div_ne_zero two_ne_zero hh.ne') h0

variable {a c : ℕ}

/-- The points of an arc of a tangle lie in the box. -/
private theorem arc_mem_box (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arc i t ∈ Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := by
  have hend : ∀ {q}, q ∈ TangleB.endLines T.width T.height →
      q ∈ Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := fun {q} hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have := T.height_pos
    exact ⟨⟨h1.le, h2.le⟩, ⟨by linarith, by linarith⟩, by rcases h4 with h | h <;> linarith,
      by rcases h4 with h | h <;> linarith⟩
  rcases eq_or_ne t 0 with rfl | h0
  · exact hend (T.arc_zero_mem i)
  rcases eq_or_ne t 1 with rfl | h1
  · exact hend (T.arc_one_mem i)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ :=
    T.arc_mem_openBox i t ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
  exact ⟨⟨a1.le, a2.le⟩, ⟨a3.le, a4.le⟩, a5.le, a6.le⟩

/-- The points of a closed component of a tangle lie in the box. -/
private theorem circle_mem_box (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.circle j t ∈ Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := T.circle_mem_openBox j t
  exact ⟨⟨a1.le, a2.le⟩, ⟨a3.le, a4.le⟩, a5.le, a6.le⟩

/-- A tangle in a box whose arcs cross the top and the bottom face transversally, as a tangle in
the ball of radius one: its image under the map of the box onto the ball. -/
def toBallTangle (T : TangleB a c)
    (hT : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    Knot.BallTangle 0 1 where
  arcs := a
  circles := c
  arc i t := boxToBall T.width T.height (T.arc i t)
  circle j t := boxToBall T.width T.height (T.circle j t)
  arc_contDiff i := (contDiff_boxToBall _ _).comp (T.arc_contDiff i)
  circle_contDiff j := (contDiff_boxToBall _ _).comp (T.circle_contDiff j)
  circle_periodic j t := congrArg _ (T.circle_periodic j t)
  arc_deriv_ne_zero i t ht := by
    rcases eq_or_ne t 0 with rfl | h0
    · exact fun e => inner_deriv_boxToBall_ne_zero T.height_pos (T.arc_contDiff i)
        (T.arc_zero_mem i) (hT i).1 (by rw [e, inner_zero_left])
    rcases eq_or_ne t 1 with rfl | h1
    · exact fun e => inner_deriv_boxToBall_ne_zero T.height_pos (T.arc_contDiff i)
        (T.arc_one_mem i) (hT i).2 (by rw [e, inner_zero_left])
    exact deriv_boxToBall_ne_zero T.width_pos T.height_pos (T.arc_contDiff i)
      (T.arc_mem_openBox i t ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩) (T.arc_deriv_ne_zero i t ht)
  circle_deriv_ne_zero j t := deriv_boxToBall_ne_zero T.width_pos T.height_pos
    (T.circle_contDiff j) (T.circle_mem_openBox j t) (T.circle_deriv_ne_zero j t)
  arc_injective i i' t ht t' ht' he := T.arc_injective i i' t ht t' ht'
    ((bijOn_boxToBall T.width_pos T.height_pos).injOn (arc_mem_box T i ht) (arc_mem_box T i' ht')
      he)
  circle_injective j j' t ht t' ht' he := T.circle_injective j j' t ht t' ht'
    ((bijOn_boxToBall T.width_pos T.height_pos).injOn (circle_mem_box T j t)
      (circle_mem_box T j' t') he)
  arc_ne_circle i j t ht t' he := T.arc_ne_circle i j t ht t'
    ((bijOn_boxToBall T.width_pos T.height_pos).injOn (arc_mem_box T i ht) (circle_mem_box T j t')
      he)
  arc_mem_ball i t ht := cubeToBall_mem_ball (abs_boxToCube_lt (T.arc_mem_openBox i t ht))
  circle_mem_ball j t := cubeToBall_mem_ball (abs_boxToCube_lt (T.circle_mem_openBox j t))
  arc_zero_mem_sphere i :=
    cubeToBall_mem_sphere (abs_boxToCube_end T.height_pos (T.arc_zero_mem i)).2.2
  arc_one_mem_sphere i :=
    cubeToBall_mem_sphere (abs_boxToCube_end T.height_pos (T.arc_one_mem i)).2.2
  arc_zero_transverse i := by
    rw [sub_zero]
    exact inner_deriv_boxToBall_ne_zero T.height_pos (T.arc_contDiff i) (T.arc_zero_mem i) (hT i).1
  arc_one_transverse i := by
    rw [sub_zero]
    exact inner_deriv_boxToBall_ne_zero T.height_pos (T.arc_contDiff i) (T.arc_one_mem i) (hT i).2

/-- The points of the tangle in the ball are the images of the points of the tangle in the box. -/
theorem carrier_toBallTangle (T : TangleB a c)
    (hT : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    (toBallTangle T hT).carrier = boxToBall T.width T.height '' T.carrier := by
  rw [TangleB.carrier, image_union, image_iUnion, image_iUnion]
  simp only [image_image, ← range_comp]
  rfl

end SharedLemmasB

end
