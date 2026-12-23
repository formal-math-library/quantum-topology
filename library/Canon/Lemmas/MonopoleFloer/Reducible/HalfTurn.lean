/-
The coordinate on a circle of flat connections, and the equation for it along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.CosineCircle
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Half turns round the circle

With the cosine of the coordinate as perturbation, the coordinate `x` of a flat connection solves
`x' = 2 π |h|² sin (2 π x)` along trajectories. The solutions are constant, or they go from one half
of an integer to the next as `MonopoleFloer.halfTurn` does.

## Main results

* `MonopoleFloer.hasDerivAt_halfTurn`: the equation.
* `MonopoleFloer.eq_const_or_exists_halfTurn`: its solutions.
-/

open scoped ContDiff Real Topology
open Filter Set Manifold Manifold.FrameHodge MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {h : Y → Fin 3 → ℝ}

namespace IsCosineAt

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : Field Y → Field Y}
  (hh : IsCosineAt he q h)
include hh

/-- The form `h` is harmonic. -/
theorem mem_harmonicForms : h ∈ harmonicForms he :=
  hh.span_eq ▸ Submodule.mem_span_singleton_self h

variable [CompactSpace Y]

/-- The form `h` has positive length. -/
theorem formLengthSq_pos : 0 < formLengthSq e h := by
  refine (integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _).lt_of_ne' fun h0 =>
    hh.ne_zero (eq_zero_of_pairing_self he
      (contMDiff_and_signature_eq_zero hh.mem_harmonicForms).1.continuous ?_)
  simpa only [formLengthSq, sq] using h0

/-- The coordinate grows along `coordinateForm` with speed one. -/
theorem torusCoordinates_coordinateForm :
    torusCoordinates e ![h] (coordinateForm e h) 0 = 1 := by
  have h1 (y : Y) : ∑ k, coordinateForm e h y k * ![h] 0 y k =
      -2 / formLengthSq e h * ∑ k, h y k ^ 2 := by
    simp only [coordinateForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  simp only [torusCoordinates, h1, integral_const_mul]
  change -(1 / 2) * (-2 / formLengthSq e h * formLengthSq e h) = 1
  rw [div_mul_cancel₀ _ hh.formLengthSq_pos.ne']
  norm_num

/-- The coordinate along the multiples of `coordinateForm`. -/
theorem torusCoordinates_add_smul {a : Y → Fin 3 → ℝ} (ha : Continuous a) (s : ℝ) :
    torusCoordinates e ![h] (a + s • coordinateForm e h) 0 = torusCoordinates e ![h] a 0 + s := by
  have h1 : Continuous h := (contMDiff_and_signature_eq_zero hh.mem_harmonicForms).1.continuous
  rw [MonopoleFloer.torusCoordinates_add_smul he (fun i => by simpa using h1) ha
    (b := coordinateForm e h) (h1.const_smul _), Pi.add_apply, Pi.smul_apply,
    hh.torusCoordinates_coordinateForm, smul_eq_mul, mul_one]

end IsCosineAt

/-- The derivative of `halfTurn`. -/
private theorem hasDerivAt_halfTurn_exp (t : ℝ) : HasDerivAt (halfTurn e h)
    (1 / (1 + Real.exp (4 * π ^ 2 * formLengthSq e h * t) ^ 2) *
      (Real.exp (4 * π ^ 2 * formLengthSq e h * t) * (4 * π ^ 2 * formLengthSq e h)) / π) t :=
  (hasDerivAt_const_mul _).exp.arctan.div_const π

/-- The equation for `halfTurn`. -/
theorem hasDerivAt_halfTurn (t : ℝ) : HasDerivAt (halfTurn e h)
    (2 * π * formLengthSq e h * Real.sin (2 * π * halfTurn e h t)) t := by
  refine (hasDerivAt_halfTurn_exp t).congr_deriv ?_
  have h2 : 2 * π * halfTurn e h t =
      2 * Real.arctan (Real.exp (4 * π ^ 2 * formLengthSq e h * t)) := by
    rw [halfTurn]
    field_simp
  rw [h2, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h3 : 0 < 1 + Real.exp (4 * π ^ 2 * formLengthSq e h * t) ^ 2 := by positivity
  field_simp
  rw [Real.sq_sqrt h3.le]
  ring

variable (hL : 0 < formLengthSq e h)
include hL

/-- The coordinate grows. -/
theorem deriv_halfTurn_pos (t : ℝ) : 0 < deriv (halfTurn e h) t := by
  rw [(hasDerivAt_halfTurn_exp t).deriv]
  positivity

/-- The path starts at `0`. -/
theorem tendsto_halfTurn_atBot : Tendsto (halfTurn e h) atBot (𝓝 0) := by
  have h1 := (Real.continuous_arctan.tendsto 0).comp (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot (show 0 < 4 * π ^ 2 * formLengthSq e h by positivity)))
  rw [Real.arctan_zero] at h1
  exact zero_div π ▸ h1.div_const π

/-- The path ends at `1 / 2`. -/
theorem tendsto_halfTurn_atTop : Tendsto (halfTurn e h) atTop (𝓝 (1 / 2)) := by
  have h1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (show 0 < 4 * π ^ 2 * formLengthSq e h by positivity)))
  have h2 : π / 2 / π = 1 / 2 := by field_simp
  exact h2 ▸ h1.div_const π

/-- Every number between `0` and `1 / 2` is a value of `halfTurn`. -/
theorem exists_halfTurn_eq {x : ℝ} (hx : x ∈ Ioo 0 (1 / 2)) : ∃ t, halfTurn e h t = x := by
  have h0 := mul_pos Real.pi_pos hx.1
  have h1 : π * x < π / 2 := by nlinarith [hx.2, Real.pi_pos]
  refine ⟨Real.log (Real.tan (π * x)) / (4 * π ^ 2 * formLengthSq e h), ?_⟩
  rw [halfTurn, mul_div_cancel₀ _ (by positivity),
    Real.exp_log (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1), Real.arctan_tan (by linarith) h1,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- **The solutions of the equation for `halfTurn`** are constant or go from one half of an integer
to the next. -/
theorem eq_const_or_exists_halfTurn {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (2 * π * formLengthSq e h * Real.sin (2 * π * x t)) t) :
    (∀ t, x t = x 0) ∨
      ∃ (m : ℤ) (τ ς : ℝ), ς * ς = 1 ∧ ∀ t, x t = m + ς * halfTurn e h (t + τ) := by
  have hv : LipschitzWith (‖2 * π * formLengthSq e h‖₊ * (1 * ‖2 * π‖₊)) fun x : ℝ =>
      2 * π * formLengthSq e h * Real.sin (2 * π * x) :=
    (lipschitzWith_smul _).comp (Real.lipschitzWith_sin.comp (lipschitzWith_smul _))
  have huniq {y : ℝ → ℝ}
      (hy : ∀ t, HasDerivAt y (2 * π * formLengthSq e h * Real.sin (2 * π * y t)) t)
      (h0 : x 0 = y 0) : x = y :=
    ODE_solution_unique_univ (v := fun _ x => 2 * π * formLengthSq e h * Real.sin (2 * π * x))
      (s := fun _ => univ) (fun _ => hv.lipschitzOnWith) (fun t => ⟨hx t, trivial⟩)
      (fun t => ⟨hy t, trivial⟩) h0
  by_cases hs : Real.sin (2 * π * x 0) = 0
  · exact .inl fun t => congrFun (huniq (y := fun _ => x 0)
      (fun t => by simpa [hs] using hasDerivAt_const t (x 0)) rfl) t
  · have h1 (ς r : ℝ) (m : ℤ) (h : ς * ς = 1) :
        Real.sin (2 * π * (m + ς * r)) = ς * Real.sin (2 * π * r) := by
      rw [mul_add, mul_comm _ (m : ℝ), add_comm, Real.sin_add_int_mul_two_pi]
      obtain rfl | rfl := mul_self_eq_one_iff.1 h <;> simp
    obtain ⟨ς, r, hς, hr, hx0⟩ : ∃ ς r : ℝ, ς * ς = 1 ∧ r ∈ Icc 0 (1 / 2) ∧
        x 0 = round (x 0) + ς * r := by
      obtain h2 | h2 := le_total 0 (x 0 - round (x 0))
      · exact ⟨1, _, one_mul 1, ⟨h2, (le_abs_self _).trans (abs_sub_round _)⟩, by ring⟩
      · exact ⟨-1, -(x 0 - round (x 0)), by norm_num, ⟨neg_nonneg.2 h2,
          (neg_le_abs _).trans (abs_sub_round _)⟩, by ring⟩
    rw [hx0, h1 ς r _ hς] at hs
    obtain ⟨τ, rfl⟩ := exists_halfTurn_eq hL (x := r)
      ⟨hr.1.lt_of_ne fun h2 => hs (by simp [← h2]), hr.2.lt_of_ne fun h2 => hs (by
        rw [h2, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi, mul_zero])⟩
    refine .inr ⟨round (x 0), τ, ς, hς, congrFun (huniq (fun t => ?_) (by rw [zero_add, ← hx0]))⟩
    refine ((((hasDerivAt_halfTurn _).comp_add_const t τ).const_mul ς).const_add _).congr_deriv ?_
    rw [h1 ς _ _ hς]
    ring

end MonopoleFloer
