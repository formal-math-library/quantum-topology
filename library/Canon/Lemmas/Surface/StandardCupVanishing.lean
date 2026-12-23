/-
The cup product of the angle map and the height map of a hole of the standard surface of genus
two vanishes on spheres and tori.
-/
import Canon.Lemmas.Surface.StandardCup

/-!
# Cup products on the standard surface of genus two

On the standard surface of genus two, `z² = (1 - x² - y²) E₀ E₁` with
`Eᵢ = (x ± 1/2)² + y² - 1/36`, let `u₁, u₂` be the angle maps of the two holes, the directions
of `x + i y ± 1/2`, and `v₁, v₂` the height maps, the directions of `ψᵢ + i z` with
`ψ₀ = E₀ - (1 - x² - y²) E₁` and `ψ₁ = E₁ - (1 - x² - y²) E₀`.  The cup product of two maps
vanishes on cycles when the surface is covered by two open sets on which the one and the other
map have a continuous logarithm; four such covers show that on every cycle of the surface

* `⟨u₁ / u₂, -v₁ v₂⟩ = 0`, `⟨u₁, u₁ / u₂⟩ = 0`, `⟨u₁, v₂⟩ = 0` and `⟨v₁, u₂⟩ = 0`.

On a sphere or a torus `Y` the cup products of any four maps to the circle satisfy the Pfaffian
identity.  For the pull-backs of `u₁`, `v₁`, `u₁ / u₂`, `-v₁ v₂` under a map from `Y` to the
surface it reads `-⟨u₁, v₁⟩² = 0`.

## Main result

* `Surface.sum_circleCup_angleDir_heightDir_eq_zero`: the cup product of the pull-backs of the
  angle map and the height map of the first hole vanishes on the cycles of a sphere or a torus
  that is mapped to the standard surface of genus two.
-/

open AlgebraicTopology CategoryTheory

namespace Surface

/-- Membership in the standard surface of genus two: the points `(x, y, z)` with
`z² = (1 - x² - y²) ((x + 1/2)² + y² - 1/36) ((x - 1/2)² + y² - 1/36)`. -/
theorem mem_standard_two_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 2 ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
      (((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36)) := by
  simp only [standard, Set.mem_ofPred_eq, Fin.prod_univ_two]
  norm_num

/-- First cover condition on the standard surface of genus two: where
`(x + i y + 1/2) conj (x + i y - 1/2)` is a non-positive real number, the opposite of the
product of the height functions of the two holes is not. -/
theorem standardTwo_cover_mul_conj_neg_mul {x y z : ℝ}
    (hz : z ^ 2 = (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))) :
    (0 < (x + 1 / 2) * (x - 1 / 2) + y ^ 2 ∨ y ≠ 0) ∨
      (0 < z ^ 2 - (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) -
            (1 - x ^ 2 - y ^ 2) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) *
          (((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) -
            (1 - x ^ 2 - y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) ∨
        z * ((((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) -
            (1 - x ^ 2 - y ^ 2) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) +
          (((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) -
            (1 - x ^ 2 - y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36))) ≠ 0) := by
  by_cases hy : y = 0
  swap
  · exact Or.inl (Or.inr hy)
  subst hy
  by_cases hx : 0 < (x + 1 / 2) * (x - 1 / 2) + (0 : ℝ) ^ 2
  · exact Or.inl (Or.inl hx)
  right
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  set E₀ : ℝ := (x + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36 with hE₀
  set E₁ : ℝ := (x - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36 with hE₁
  set o : ℝ := 1 - x ^ 2 - (0 : ℝ) ^ 2 with ho
  have ho34 : 3 / 4 ≤ o := by rw [ho]; nlinarith
  have hsum : E₀ + E₁ = 2 * x ^ 2 + 4 / 9 := by rw [hE₀, hE₁]; ring
  by_cases hz0 : z = 0
  · left
    have h1 : o * (E₀ * E₁) = 0 := by rw [← hz, hz0]; ring
    have h2 : E₀ * E₁ = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact h
    have h3 : 0 < E₀ ^ 2 + E₁ ^ 2 := by
      have : 0 < E₀ + E₁ := by rw [hsum]; positivity
      nlinarith [sq_nonneg (E₀ - E₁), sq_nonneg (E₀ + E₁)]
    have h4 : (E₀ - o * E₁) * (E₁ - o * E₀) = -(o * (E₀ ^ 2 + E₁ ^ 2)) := by
      have : (E₀ - o * E₁) * (E₁ - o * E₀) = E₀ * E₁ * (1 + o ^ 2) - o * (E₀ ^ 2 + E₁ ^ 2) := by
        ring
      rw [this, h2]; ring
    rw [h4, hz0]
    have : 0 < o * (E₀ ^ 2 + E₁ ^ 2) := mul_pos (by linarith) h3
    linarith
  · by_cases hs : (E₀ - o * E₁) + (E₁ - o * E₀) = 0
    · left
      have h1 : (E₀ + E₁) * x ^ 2 = 0 := by
        have : (E₀ - o * E₁) + (E₁ - o * E₀) = (E₀ + E₁) * (1 - o) := by ring
        rw [this, ho] at hs
        linarith [hs]
      have h2 : x ^ 2 = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · rw [hsum] at h; nlinarith [sq_nonneg x]
        · exact h
      have hx0 : x = 0 := by simpa using h2
      have hzpos : 0 < z ^ 2 := by positivity
      have h3 : E₀ - o * E₁ = 0 := by rw [hE₀, hE₁, ho, hx0]; norm_num
      rw [h3, zero_mul, sub_zero]
      exact hzpos
    · right
      exact mul_ne_zero hz0 hs

/-- A point with `y = 0` and `x = -1/2` is not on the standard surface of genus two: it lies in
the hole. -/
theorem standardTwo_ne_neg_half {x y z : ℝ}
    (hz : z ^ 2 = (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)))
    (hy : y = 0) : x ≠ -1 / 2 := by
  rintro rfl
  subst hy
  norm_num at hz
  nlinarith [sq_nonneg z]

/-- Second cover condition on the standard surface of genus two: where `x + i y + 1/2` is a
non-positive real number, `(x + i y + 1/2) conj (x + i y - 1/2)` is a positive real number. -/
theorem standardTwo_cover_sub_mul_conj {x y z : ℝ}
    (hz : z ^ 2 = (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))) :
    (0 < x + 1 / 2 ∨ y ≠ 0) ∨ (0 < (x + 1 / 2) * (x - 1 / 2) + y ^ 2 ∨ y ≠ 0) := by
  by_cases hy : y = 0
  swap
  · exact Or.inl (Or.inr hy)
  by_cases hx : 0 < x + 1 / 2
  · exact Or.inl (Or.inl hx)
  have hne := standardTwo_ne_neg_half hz hy
  have hlt : x < -1 / 2 := lt_of_le_of_ne (by linarith) hne
  right; left
  rw [hy]
  nlinarith

/-- Third cover condition on the standard surface of genus two: where `x + i y + 1/2` is a
non-positive real number, the height function of the second hole is not. -/
theorem standardTwo_cover_sub_height {x y z : ℝ}
    (hz : z ^ 2 = (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))) :
    (0 < x + 1 / 2 ∨ y ≠ 0) ∨
      (0 < ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) -
          (1 - x ^ 2 - y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) ∨ z ≠ 0) := by
  by_cases hy : y = 0
  swap
  · exact Or.inl (Or.inr hy)
  by_cases hx : 0 < x + 1 / 2
  · exact Or.inl (Or.inl hx)
  by_cases hz0 : z = 0
  swap
  · exact Or.inr (Or.inr hz0)
  right; left
  subst hy
  have hE₁ : 0 < (x - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36 := by nlinarith
  have h1 : (1 - x ^ 2 - (0 : ℝ) ^ 2) * ((x + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) *
      ((x - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) = 0 := by
    rw [mul_assoc, ← hz, hz0]; ring
  have h2 : (1 - x ^ 2 - (0 : ℝ) ^ 2) * ((x + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · linarith
  rw [h2, sub_zero]
  exact hE₁

/-- Fourth cover condition on the standard surface of genus two: where the height function of
the first hole is a non-positive real number, `1/2 - x - i y` is not. -/
theorem standardTwo_cover_height_neg_sub {x y z : ℝ}
    (hz : z ^ 2 = (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))) :
    (0 < ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) -
          (1 - x ^ 2 - y ^ 2) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) ∨ z ≠ 0) ∨
      (0 < 1 / 2 - x ∨ y ≠ 0) := by
  by_cases hy : y = 0
  swap
  · exact Or.inr (Or.inr hy)
  by_cases hx : 0 < 1 / 2 - x
  · exact Or.inr (Or.inl hx)
  by_cases hz0 : z = 0
  swap
  · exact Or.inl (Or.inr hz0)
  left; left
  subst hy
  have hE₀ : 0 < (x + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36 := by nlinarith
  have h1 : (1 - x ^ 2 - (0 : ℝ) ^ 2) * ((x - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) *
      ((x + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) = 0 := by
    have : (1 - x ^ 2 - (0 : ℝ) ^ 2) * ((x - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) *
      ((x + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) = z ^ 2 := by rw [hz]; ring
    rw [this, hz0]; ring
  have h2 : (1 - x ^ 2 - (0 : ℝ) ^ 2) * ((x - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · linarith
  rw [h2, sub_zero]
  exact hE₀

/-- The angle function of the first hole of the standard surface of genus two is
`x + i y + 1/2`. -/
theorem doubleAngle_two_zero (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 0 q =
      ⟨q 0 + 1 / 2, q 1⟩ := by
  apply Complex.ext <;> simp [ContinuousLog.doubleAngle, ContinuousLog.planeProj]
  norm_num

/-- The angle function of the second hole of the standard surface of genus two is
`x + i y - 1/2`. -/
theorem doubleAngle_two_one (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 1 q =
      ⟨q 0 - 1 / 2, q 1⟩ := by
  apply Complex.ext <;> simp [ContinuousLog.doubleAngle, ContinuousLog.planeProj]
  norm_num

/-- The height function of the first hole of the standard surface of genus two, in
coordinates. -/
theorem doubleHeight_two_zero (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ))
      (fun _ : Fin 2 => 1 / (3 * (((2 : ℕ) : ℝ)))) 0 q =
      ⟨((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) -
        (1 - q 0 ^ 2 - q 1 ^ 2) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36), q 2⟩ := by
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  apply Complex.ext
  · simp [ContinuousLog.doubleHeight, ContinuousLog.holeHeight, ContinuousLog.holeFactor,
      ContinuousLog.outerFactor, ContinuousLog.planeProj, he]
    norm_num
  · simp [ContinuousLog.doubleHeight]

/-- The height function of the second hole of the standard surface of genus two, in
coordinates. -/
theorem doubleHeight_two_one (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ))
      (fun _ : Fin 2 => 1 / (3 * (((2 : ℕ) : ℝ)))) 1 q =
      ⟨((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) -
        (1 - q 0 ^ 2 - q 1 ^ 2) * ((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36), q 2⟩ := by
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  apply Complex.ext
  · simp [ContinuousLog.doubleHeight, ContinuousLog.holeHeight, ContinuousLog.holeFactor,
      ContinuousLog.outerFactor, ContinuousLog.planeProj, he]
    norm_num
  · simp [ContinuousLog.doubleHeight]

/-- On the standard surface of genus two, the cup product of the angle map of the first hole
and the height map of the second hole vanishes on every integer combination of singular
triangles with vanishing boundary: where the angle function `x + i y + 1/2` is a non-positive
real number, the height function of the second hole is a positive real number. -/
theorem sum_circleCup_angleDir_zero_heightDir_one {ι : Type} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin 3), standard 2)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (standard 2))).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 1) (σ i) = 0 := by
  unfold angleDir heightDir
  refine sum_circleCup_circleDir_eq_zero _ _ _ _ _ _ (fun q => ?_) σ m hd
  rw [doubleAngle_two_zero, doubleHeight_two_one, Complex.mem_slitPlane_iff,
    Complex.mem_slitPlane_iff]
  exact standardTwo_cover_sub_height (mem_standard_two_iff.1 q.2)

/-- On the standard surface of genus two, the cup product of the height map of the first hole
and the angle map of the second hole vanishes on every integer combination of singular
triangles with vanishing boundary: where the height function of the first hole is a
non-positive real number, the opposite `1/2 - x - i y` of the angle function of the second hole
is a positive real number. -/
theorem sum_circleCup_heightDir_zero_angleDir_one {ι : Type} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin 3), standard 2)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (standard 2))).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup (heightDir 2 0) (angleDir 2 1) (σ i) = 0 := by
  -- the opposite of the angle function of the second hole
  have hG : Continuous fun q : standard 2 =>
      -ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 1 q.1 :=
    ((ContinuousLog.continuous_doubleAngle _ 1).comp continuous_subtype_val).neg
  have hG0 : ∀ q : standard 2,
      -ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 1 q.1
        ≠ 0 :=
    fun q => neg_ne_zero.2 (ContinuousLog.doubleAngle_ne_zero (isHoleData_standard 2) 1 q.2)
  have h1 : ∑ i, (m i : ℝ) * circleCup (heightDir 2 0) (circleDir _ hG hG0) (σ i) = 0 := by
    unfold heightDir
    refine sum_circleCup_circleDir_eq_zero _ _ _ _ _ _ (fun q => ?_) σ m hd
    rw [doubleAngle_two_one, doubleHeight_two_zero, Complex.mem_slitPlane_iff,
      Complex.mem_slitPlane_iff]
    rcases standardTwo_cover_height_neg_sub (mem_standard_two_iff.1 q.2) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa using h))
  -- it differs from the angle function by the constant `-1 = exp (i π)`
  have hmul : ∀ q : standard 2, circleDir _ hG hG0 q =
      angleDir 2 1 q * (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) q := by
    intro q
    apply Subtype.ext
    rw [Circle.coe_mul, ContinuousMap.const_apply, Circle.coe_exp, coe_circleDir]
    unfold angleDir
    rw [coe_circleDir, norm_neg, Complex.exp_pi_mul_I]
    ring
  have h2 : ∑ i, (m i : ℝ) * circleCup (heightDir 2 0)
      (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) (σ i) = 0 :=
    sum_circleCup_eq_zero_of_log_right _ _ (ContinuousMap.const _ Real.pi) (fun _ => rfl) σ m hd
  have h3 : ∀ i, circleCup (heightDir 2 0) (circleDir _ hG hG0) (σ i) =
      circleCup (heightDir 2 0) (angleDir 2 1) (σ i) +
        circleCup (heightDir 2 0) (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) (σ i) :=
    fun i => circleCup_mul_right _ hmul (σ i)
  have h4 : ∑ i, (m i : ℝ) * circleCup (heightDir 2 0) (circleDir _ hG hG0) (σ i) =
      ∑ i, (m i : ℝ) * circleCup (heightDir 2 0) (angleDir 2 1) (σ i) +
        ∑ i, (m i : ℝ) * circleCup (heightDir 2 0)
          (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) (σ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h3 i]; ring
  rw [h1, h2, add_zero] at h4
  exact h4.symm

/-- The function `(x + i y + 1/2) conj (x + i y - 1/2)` on the standard surface of genus two:
the quotient of the angle functions of the two holes, up to a positive factor. -/
theorem continuous_angleQuot : Continuous fun q : standard 2 =>
    ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 0 q.1 *
      (starRingEnd ℂ) (ContinuousLog.doubleAngle
        (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 1 q.1) :=
  ((ContinuousLog.continuous_doubleAngle _ 0).comp continuous_subtype_val).mul
    (Complex.continuous_conj.comp
      ((ContinuousLog.continuous_doubleAngle _ 1).comp continuous_subtype_val))

/-- The function `(x + i y + 1/2) conj (x + i y - 1/2)` does not vanish on the standard surface
of genus two. -/
theorem angleQuot_ne_zero (q : standard 2) :
    ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 0 q.1 *
      (starRingEnd ℂ) (ContinuousLog.doubleAngle
        (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ)) 1 q.1) ≠ 0 :=
  mul_ne_zero (ContinuousLog.doubleAngle_ne_zero (isHoleData_standard 2) 0 q.2)
    ((map_ne_zero _).2 (ContinuousLog.doubleAngle_ne_zero (isHoleData_standard 2) 1 q.2))

/-- The opposite of the product of the height functions of the two holes of the standard
surface of genus two. -/
theorem continuous_heightProd : Continuous fun q : standard 2 =>
    -(ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ))
        (fun _ : Fin 2 => 1 / (3 * (((2 : ℕ) : ℝ)))) 0 q.1 *
      ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ))
        (fun _ : Fin 2 => 1 / (3 * (((2 : ℕ) : ℝ)))) 1 q.1) :=
  (((ContinuousLog.continuous_doubleHeight _ _ 0).comp continuous_subtype_val).mul
    ((ContinuousLog.continuous_doubleHeight _ _ 1).comp continuous_subtype_val)).neg

/-- The product of the height functions of the two holes does not vanish on the standard
surface of genus two. -/
theorem heightProd_ne_zero (q : standard 2) :
    -(ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ))
        (fun _ : Fin 2 => 1 / (3 * (((2 : ℕ) : ℝ)))) 0 q.1 *
      ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / ((2 : ℕ) : ℝ))
        (fun _ : Fin 2 => 1 / (3 * (((2 : ℕ) : ℝ)))) 1 q.1) ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero
    (ContinuousLog.doubleHeight_ne_zero (isHoleData_standard 2) 0 q.2)
    (ContinuousLog.doubleHeight_ne_zero (isHoleData_standard 2) 1 q.2))

/-- The direction of the quotient of the angle functions is the quotient of the angle maps. -/
theorem circleDir_angleQuot (q : standard 2) :
    circleDir _ continuous_angleQuot angleQuot_ne_zero q =
      angleDir 2 0 q * (angleDir 2 1 q) ^ (-1 : ℤ) := by
  apply Subtype.ext
  rw [Circle.coe_mul, zpow_neg_one, Circle.coe_inv_eq_conj, coe_circleDir]
  unfold angleDir
  rw [coe_circleDir, coe_circleDir, norm_mul, RCLike.norm_conj, map_div₀, Complex.conj_ofReal]
  push_cast
  rw [mul_div_mul_comm]

/-- The direction of the opposite of the product of the height functions is the product of the
height maps and of the constant `-1 = exp (i π)`. -/
theorem circleDir_heightProd (q : standard 2) :
    circleDir _ continuous_heightProd heightProd_ne_zero q =
      heightDir 2 0 q * (heightDir 2 1 q *
        (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) q) := by
  apply Subtype.ext
  rw [Circle.coe_mul, Circle.coe_mul, ContinuousMap.const_apply, Circle.coe_exp, coe_circleDir]
  unfold heightDir
  rw [coe_circleDir, coe_circleDir, norm_neg, norm_mul, Complex.exp_pi_mul_I]
  push_cast
  rw [neg_div, mul_div_mul_comm]
  ring

section Cycle

variable {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), standard 2)) (m : ι → ℤ)
  (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (standard 2))).d 2 1).hom
      (∑ i, m i • simplexChain (σ i)) = 0)

include hd

/-- First cover condition: the cup product of the quotient of the angle maps and of the product
of the height maps vanishes on cycles. -/
theorem sum_circleCup_angleQuot_heightProd :
    ∑ i, (m i : ℝ) * circleCup (circleDir _ continuous_angleQuot angleQuot_ne_zero)
      (circleDir _ continuous_heightProd heightProd_ne_zero) (σ i) = 0 := by
  refine sum_circleCup_circleDir_eq_zero _ _ _ _ _ _ (fun q => ?_) σ m hd
  rw [doubleAngle_two_zero, doubleAngle_two_one, doubleHeight_two_zero, doubleHeight_two_one,
    Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff]
  rcases standardTwo_cover_mul_conj_neg_mul (mem_standard_two_iff.1 q.2) with (h | h) | h | h
  · refine Or.inl (Or.inl ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith
  · refine Or.inl (Or.inr ?_)
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    intro h0
    apply h
    nlinarith
  · refine Or.inr (Or.inl ?_)
    simp only [Complex.neg_re, Complex.mul_re]
    nlinarith
  · refine Or.inr (Or.inr ?_)
    simp only [Complex.neg_im, Complex.mul_im]
    intro h0
    apply h
    nlinarith

/-- Second cover condition: the cup product of the angle map of the first hole and of the
quotient of the angle maps vanishes on cycles. -/
theorem sum_circleCup_angleDir_angleQuot :
    ∑ i, (m i : ℝ) * circleCup (angleDir 2 0)
      (circleDir _ continuous_angleQuot angleQuot_ne_zero) (σ i) = 0 := by
  unfold angleDir
  refine sum_circleCup_circleDir_eq_zero _ _ _ _ _ _ (fun q => ?_) σ m hd
  rw [doubleAngle_two_zero, doubleAngle_two_one, Complex.mem_slitPlane_iff,
    Complex.mem_slitPlane_iff]
  rcases standardTwo_cover_sub_mul_conj (mem_standard_two_iff.1 q.2) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith
  · refine Or.inr (Or.inr ?_)
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    intro h0
    apply h
    nlinarith

end Cycle

/-- **The cup product of the angle and the height map of a hole vanishes on spheres and tori.**
Let `Y` be a space on which every map to the circle is a product of integer powers of two
fixed maps and of a map with a continuous logarithm, for instance a sphere or a torus, and let
`φ` be a continuous map from `Y` to the standard surface of genus two.  Then the cup product of
the pull-backs of the angle map and of the height map of the first hole vanishes on every
integer combination of singular triangles of `Y` with vanishing boundary.

The Pfaffian identity for the four maps `u₁`, `v₁`, `u₁ / u₂`, `-v₁ v₂` reads `-⟨u₁, v₁⟩² = 0`,
because `⟨u₁ / u₂, -v₁ v₂⟩`, `⟨u₁, u₁ / u₂⟩`, `⟨u₁, v₂⟩` and `⟨v₁, u₂⟩` vanish on the cycles of
the surface of genus two. -/
theorem sum_circleCup_angleDir_heightDir_eq_zero {Y : Type} [TopologicalSpace Y]
    (v₁ v₂ : C(Y, Circle))
    (hgen : ∀ f : C(Y, Circle), ∃ (a b : ℤ) (w : C(Y, ℝ)),
      ∀ x, f x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x))
    (φ : C(Y, standard 2)) {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), Y))
    (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup ((angleDir 2 0).comp φ) ((heightDir 2 0).comp φ) (σ i) = 0 := by
  -- the cycle pushed forward to the surface of genus two
  have hd' := d_sum_smul_simplexChain_comp φ σ m hd
  set τ : ι → C(stdSimplex ℝ (Fin 3), standard 2) := fun i => φ.comp (σ i) with hτ
  have hP := pfaffian_circleCup_eq_zero v₁ v₂ hgen ((angleDir 2 0).comp φ)
    ((heightDir 2 0).comp φ) ((circleDir _ continuous_angleQuot angleQuot_ne_zero).comp φ)
    ((circleDir _ continuous_heightProd heightProd_ne_zero).comp φ) σ m hd
  simp only [circleCup_comp] at hP ⊢
  have hC1 := sum_circleCup_angleQuot_heightProd τ m hd'
  have hC2 := sum_circleCup_angleDir_angleQuot τ m hd'
  -- `⟨u₁, -v₁ v₂⟩ = ⟨u₁, v₁⟩`
  have hC3 : ∑ i, (m i : ℝ) * circleCup (angleDir 2 0)
      (circleDir _ continuous_heightProd heightProd_ne_zero) (τ i) =
      ∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i) := by
    have e1 : ∀ i, circleCup (angleDir 2 0)
        (circleDir _ continuous_heightProd heightProd_ne_zero) (τ i) =
        circleCup (angleDir 2 0) (heightDir 2 0) (τ i) +
          (circleCup (angleDir 2 0) (heightDir 2 1) (τ i) +
            circleCup (angleDir 2 0) (ContinuousMap.const (standard 2) (Circle.exp Real.pi))
              (τ i)) := by
      intro i
      rw [circleCup_mul_right (angleDir 2 0) (g := heightDir 2 0)
        (g' := heightDir 2 1 * ContinuousMap.const (standard 2) (Circle.exp Real.pi))
        circleDir_heightProd (τ i),
        circleCup_mul_right (angleDir 2 0) (g := heightDir 2 1)
          (g' := ContinuousMap.const (standard 2) (Circle.exp Real.pi))
          (h := heightDir 2 1 * ContinuousMap.const (standard 2) (Circle.exp Real.pi))
          (fun _ => rfl) (τ i)]
    have e2 := sum_circleCup_angleDir_zero_heightDir_one τ m hd'
    have e3 : ∑ i, (m i : ℝ) * circleCup (angleDir 2 0)
        (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) (τ i) = 0 :=
      sum_circleCup_eq_zero_of_log_right _ _ (ContinuousMap.const _ Real.pi) (fun _ => rfl)
        τ m hd'
    calc ∑ i, (m i : ℝ) * circleCup (angleDir 2 0)
          (circleDir _ continuous_heightProd heightProd_ne_zero) (τ i)
        = ∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i) +
            (∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 1) (τ i) +
              ∑ i, (m i : ℝ) * circleCup (angleDir 2 0)
                (ContinuousMap.const (standard 2) (Circle.exp Real.pi)) (τ i)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [e1 i]; ring
      _ = ∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i) := by
          rw [e2, e3, add_zero, add_zero]
  -- `⟨v₁, u₁ / u₂⟩ = -⟨u₁, v₁⟩`
  have hC4 : ∑ i, (m i : ℝ) * circleCup (heightDir 2 0)
      (circleDir _ continuous_angleQuot angleQuot_ne_zero) (τ i) =
      -∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i) := by
    have e1 : ∀ i, circleCup (heightDir 2 0)
        (circleDir _ continuous_angleQuot angleQuot_ne_zero) (τ i) =
        circleCup (heightDir 2 0) (angleDir 2 0) (τ i) +
          ((-1 : ℤ) : ℝ) * circleCup (heightDir 2 0) (angleDir 2 1) (τ i) := by
      intro i
      rw [circleCup_mul_right (heightDir 2 0) (g := angleDir 2 0) (g' := (angleDir 2 1)⁻¹)
        (fun q => by rw [circleDir_angleQuot, zpow_neg_one]; rfl) (τ i),
        circleCup_zpow_right (heightDir 2 0) (g := angleDir 2 1) (h := (angleDir 2 1)⁻¹) (-1)
          (fun q => by rw [zpow_neg_one]; rfl) (τ i)]
    have e2 := sum_circleCup_heightDir_zero_angleDir_one τ m hd'
    have e3 := sum_circleCup_add_circleCup_swap (angleDir 2 0) (heightDir 2 0) τ m hd'
    calc ∑ i, (m i : ℝ) * circleCup (heightDir 2 0)
          (circleDir _ continuous_angleQuot angleQuot_ne_zero) (τ i)
        = ∑ i, (m i : ℝ) * circleCup (heightDir 2 0) (angleDir 2 0) (τ i) +
            ((-1 : ℤ) : ℝ) * ∑ i, (m i : ℝ) * circleCup (heightDir 2 0) (angleDir 2 1) (τ i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [e1 i]; ring
      _ = -∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i) := by
          rw [e2, mul_zero, add_zero]
          linarith
  rw [hC1, hC2, hC3, hC4] at hP
  have hsq : (∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i)) *
      (∑ i, (m i : ℝ) * circleCup (angleDir 2 0) (heightDir 2 0) (τ i)) = 0 := by
    linarith
  exact mul_self_eq_zero.1 hsq

end Surface
