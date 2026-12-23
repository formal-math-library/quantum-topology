import Canon.Lemmas.Plumbing.VertexExpansion
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The vertex coefficients as principal values of integrals

On a circle about `0` inside the unit circle `(z - z⁻¹) ^ (2 - d)` is the sum of its expansion at
`0`, outside it of its expansion at `∞`.  Integrated term by term, the average of the two
integrals of `z ^ l (z - z⁻¹) ^ (2 - d) dz / (2πi z)` is the vertex coefficient at `-l`.

## Main statements

* `Plumbing.tendsto_principalValue`: the principal value is the vertex coefficient.
* `Plumbing.vertexCoeff_add_three_apply`, `Plumbing.vertexCoeff_add_three_eq_zero`: the values at
  a vertex of degree at least `3`.
-/

open Complex Filter Topology
open scoped Real

namespace Plumbing

/-- An absolutely convergent Laurent series may be integrated termwise round a circle about `0`:
the integral is `2πi` times the coefficient at `z⁻¹`. -/
theorem circleIntegral_eq_of_hasSum {r : ℝ} (hr : 0 < r) {c : ℤ → ℂ}
    (hs : Summable fun n => ‖c n‖ * r ^ n) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ = r → HasSum (fun n => c n * z ^ n) (f z)) :
    (∮ z in C((0 : ℂ), r), f z) = 2 * π * I * c (-1) := by
  have hne : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  have key : HasSum (fun n => ∫ θ in (0 : ℝ)..2 * π,
      deriv (circleMap (0 : ℂ) r) θ * (c n * circleMap (0 : ℂ) r θ ^ n))
      (∮ z in C((0 : ℂ), r), f z) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => r * (‖c n‖ * r ^ n)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · simp only [deriv_circleMap]
      exact (((continuous_circleMap 0 r).mul continuous_const).mul
        (continuous_const.mul ((continuous_circleMap 0 r).zpow₀ _ fun θ => Or.inl (hne θ))))
        |>.aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ => le_of_eq ?_
      simp [deriv_circleMap, abs_of_pos hr]
    · exact Eventually.of_forall fun θ _ => hs.mul_left r
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      simp only [smul_eq_mul]
      exact (hf _ (by simp [abs_of_pos hr])).mul_left _
  refine key.unique ?_
  have hterm : ∀ n, (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap (0 : ℂ) r) θ *
      (c n * circleMap (0 : ℂ) r θ ^ n)) = if n = -1 then 2 * π * I * c n else 0 := fun n => by
    rw [show (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap (0 : ℂ) r) θ *
        (c n * circleMap (0 : ℂ) r θ ^ n)) = ∮ z in C((0 : ℂ), r), c n * z ^ n from rfl,
      circleIntegral.integral_const_mul]
    split_ifs with h
    · subst h
      have := circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne'
      simp only [sub_zero] at this
      simp only [zpow_neg_one, this]
      ring
    · have := circleIntegral.integral_sub_zpow_of_ne h (0 : ℂ) 0 r
      simp only [sub_zero] at this
      rw [this, mul_zero]
  simp only [hterm]
  exact hasSum_ite_eq (-1) (2 * π * I * c (-1)) |>.congr_fun fun n => by split_ifs with h <;> simp [h]

/-- Round a circle on one side of the unit circle the integral of `z ^ l` times
`(z - z⁻¹) ^ p / (2πi z)` is the coefficient at `-l` of the expansion on that side. -/
theorem circleIntegral_expansionCoeff (p l : ℤ) (b : Bool) {r : ℝ} (hr : 0 < r)
    (hb : if b then r < 1 else 1 < r) :
    (∮ z in C((0 : ℂ), r), (z - z⁻¹) ^ p * z ^ l / (2 * π * I * z)) =
      (expansionCoeff p b (-l) : ℂ) := by
  have hi : (2 * π * I : ℂ) ≠ 0 := by simp [I_ne_zero, Real.pi_ne_zero]
  have hshift : (fun n : ℤ => n + (l - 1)) = Equiv.addRight (l - 1) := rfl
  rw [circleIntegral_eq_of_hasSum hr
    (c := fun n => (expansionCoeff p b (n - (l - 1)) : ℂ) / (2 * π * I)) ?_ fun z hz => ?_]
  · rw [show -1 - (l - 1) = -l by ring, mul_div_cancel₀ _ hi]
  · have hz : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have hs := (hasSum_expansionCoeff p b hz (by simpa [abs_of_pos hr] using hb)).2
    rw [← (Equiv.addRight (l - 1)).summable_iff]
    refine (hs.mul_right (r ^ (l - 1) / ‖(2 * π * I : ℂ)‖)).congr fun n => ?_
    simp [zpow_add₀ hr.ne', abs_of_pos hr]
    ring
  · have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
    have hs := (hasSum_expansionCoeff p b hz0 (by rw [hz]; exact hb)).1
    rw [← (Equiv.addRight (l - 1)).hasSum_iff]
    have h' := hs.mul_right (z ^ (l - 1) / (2 * π * I))
    rw [show (z - z⁻¹) ^ p * z ^ l / (2 * π * I * z) =
      (z - z⁻¹) ^ p * (z ^ (l - 1) / (2 * π * I)) by rw [zpow_sub₀ hz0, zpow_one]; field_simp]
    refine h'.congr_fun fun n => ?_
    simp [zpow_add₀ hz0]
    ring

/-- **The principal value**: the mean of the integrals over `|z| = 1 + ε` and `|z| = 1 - ε` of
`z ^ l (z - z⁻¹) ^ (2 - d) dz / (2πi z)` tends to the vertex coefficient at `-l`. -/
theorem tendsto_principalValue (d : ℕ) (l : ℤ) :
    Tendsto (fun ε : ℝ =>
      ((∮ z in C((0 : ℂ), 1 + ε), (z - z⁻¹) ^ (2 - (d : ℤ)) * z ^ l / (2 * π * I * z)) +
        ∮ z in C((0 : ℂ), 1 - ε), (z - z⁻¹) ^ (2 - (d : ℤ)) * z ^ l / (2 * π * I * z)) / 2)
      (𝓝[>] 0) (𝓝 (vertexCoeff d (-l) : ℂ)) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  rw [circleIntegral_expansionCoeff _ _ false (by linarith [hε.1]) (by simpa using hε.1),
    circleIntegral_expansionCoeff _ _ true (by linarith [hε.2]) (by simpa using hε.1),
    vertexCoeff_eq_half_expansionCoeff]
  push_cast
  ring

/-- A vertex of degree `k + 3` has the coefficient `C(k+i, k) / 2` at the exponent
`-(k + 1 + 2i)`, and `(-1) ^ (k + 3)` times that at the opposite exponent. -/
theorem vertexCoeff_add_three_apply (k i : ℕ) :
    vertexCoeff (k + 3) (-((k : ℤ) + 1 + 2 * i)) = ((k + i).choose k : ℚ) / 2 ∧
      vertexCoeff (k + 3) ((k : ℤ) + 1 + 2 * i) =
        (-1) ^ (k + 3) * ((k + i).choose k : ℚ) / 2 := by
  have h : vertexCoeff (k + 3) (-((k : ℤ) + 1 + 2 * i)) = ((k + i).choose k : ℚ) / 2 := by
    have h1 := expansionCoeff_neg_apply k i false
    simp only [Bool.false_eq_true, if_false, neg_one_mul, one_mul] at h1
    rw [vertexCoeff_eq_half_expansionCoeff,
      show 2 - ((k + 3 : ℕ) : ℤ) = -((k : ℤ) + 1) by push_cast; ring, h1,
      expansionCoeff_true_eq_zero_of_lt (by omega) (by omega), add_comm i k]
    push_cast
    ring
  exact ⟨h, by rw [← neg_neg ((k : ℤ) + 1 + 2 * i), vertexCoeff_neg, h, mul_div_assoc]⟩

/-- The coefficients at a vertex of degree `k + 3` vanish at all other exponents. -/
theorem vertexCoeff_add_three_eq_zero {k : ℕ} {l : ℤ}
    (h : ∀ i : ℕ, l ≠ (k : ℤ) + 1 + 2 * i ∧ l ≠ -((k : ℤ) + 1 + 2 * i)) :
    vertexCoeff (k + 3) l = 0 := by
  rw [vertexCoeff_eq_half_expansionCoeff,
    show 2 - ((k + 3 : ℕ) : ℤ) = -((k : ℤ) + 1) by push_cast; ring,
    expansionCoeff_neg_eq_zero k true fun j => by simpa using (h j).1,
    expansionCoeff_neg_eq_zero k false fun j => by simpa [neg_one_mul] using (h j).2]
  simp

end Plumbing
