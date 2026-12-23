import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Twisting space about the first axis

A twist turns the points near the origin about the first axis by an angle depending on the
latitude alone, and fixes those far away. It commutes with scaling near the origin and can send
finitely many directions of different latitudes into the plane of the first two axes.

## Main definitions

* `rotAxis`: the rotation about the first axis by an angle;
* `twist`, `twistHomeomorph`: the twist by a function of the latitude.

## Main results

* `exists_isometry_injOn`: finitely many directions get different latitudes in suitable coordinates;
* `exists_twist_angle`: a twist flattening directions of different latitudes.
-/

noncomputable section

open Set Filter Function Real
open scoped ContDiff Topology RealInnerProductSpace

namespace Canon.GraphSplitting

/-- The rotation about the first axis by the angle `α`. -/
def rotAxis (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 0, cos α * y 1 - sin α * y 2, sin α * y 1 + cos α * y 2]

/-- The first coordinate is kept. -/
@[simp]
theorem rotAxis_apply_zero (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : rotAxis α y 0 = y 0 := by
  simp [rotAxis]

/-- Turning by the angle zero does nothing. -/
@[simp]
theorem rotAxis_zero (y : EuclideanSpace ℝ (Fin 3)) : rotAxis 0 y = y := by
  ext l; fin_cases l <;> simp [rotAxis]

/-- Rotations commute with scaling. -/
theorem rotAxis_smul (α c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    rotAxis α (c • y) = c • rotAxis α y := by
  ext l; fin_cases l <;> simp [rotAxis] <;> ring

/-- Turning back undoes a rotation. -/
theorem rotAxis_neg_rotAxis (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    rotAxis (-α) (rotAxis α y) = y := by
  have h := sin_sq_add_cos_sq α
  ext l
  fin_cases l <;> simp [rotAxis]
  · linear_combination (y 1) * h
  · linear_combination (y 2) * h

/-- Rotations keep the norm. -/
@[simp]
theorem norm_rotAxis (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ‖rotAxis α y‖ = ‖y‖ := by
  have h := sin_sq_add_cos_sq α
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, norm_eq_abs, sq_abs, rotAxis]
  simp
  linear_combination (y 1 ^ 2 + y 2 ^ 2) * h

/-- The amount of twisting: one within `R / 3` of the origin, none beyond `2 R / 3`. -/
def twistCutoff (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := smoothTransition (2 - 3 * ‖y‖ / R)

/-- The twist by the angle `Θ` of the latitude, cut off at distance `R`. -/
def twist (R : ℝ) (Θ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotAxis (twistCutoff R y * Θ (y 0 / ‖y‖)) y

variable {R : ℝ} {Θ : ℝ → ℝ}

/-- A twist keeps the norm. -/
theorem norm_twist (y : EuclideanSpace ℝ (Fin 3)) : ‖twist R Θ y‖ = ‖y‖ := norm_rotAxis _ _

/-- A twist fixes the origin. -/
theorem twist_zero : twist R Θ 0 = 0 := norm_eq_zero.1 (by rw [norm_twist, norm_zero])

/-- A twist is the identity far from the origin. -/
theorem twist_of_le (hR : 0 < R) {y : EuclideanSpace ℝ (Fin 3)} (h : 2 * R / 3 ≤ ‖y‖) :
    twist R Θ y = y := by
  have e : twistCutoff R y = 0 := by
    refine smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ hR]
    linarith
  simp [twist, e]

/-- Near the origin a twist commutes with positive scaling. -/
theorem twist_smul (hR : 0 < R) {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ ≤ R / 3) (hcy : c * ‖y‖ ≤ R / 3) : twist R Θ (c • y) = c • twist R Θ y := by
  have e : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ≤ R / 3 → twistCutoff R z = 1 := fun z hz => by
    refine smoothTransition.one_of_one_le ?_
    have : 3 * ‖z‖ / R ≤ 1 := by rw [div_le_one hR]; linarith
    linarith
  have hn : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, norm_eq_abs, abs_of_pos hc]
  rw [twist, twist, e y hy, e _ (hn ▸ hcy), rotAxis_smul, hn, PiLp.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc.ne']

/-- The opposite twist is the inverse. -/
theorem twist_neg_twist (y : EuclideanSpace ℝ (Fin 3)) :
    twist R (fun x => -Θ x) (twist R Θ y) = y := by
  rw [twist, twistCutoff, norm_twist]
  simp only [twist, twistCutoff, rotAxis_apply_zero, mul_neg]
  exact rotAxis_neg_rotAxis _ _

/-- A twist is smooth off the origin. -/
theorem contDiffAt_twist (hΘ : ContDiff ℝ ∞ Θ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (twist R Θ) y := by
  have hn : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖) y := contDiffAt_norm ℝ hy
  have hp : ∀ l : Fin 3, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z l) y := fun l =>
    (contDiff_piLp_apply (p := 2) (i := l)).contDiffAt
  have hμ : ContDiffAt ℝ ∞ (twistCutoff R) y :=
    smoothTransition.contDiff.contDiffAt.comp y
      (contDiffAt_const.sub ((contDiffAt_const.mul hn).div_const R))
  have hα := hμ.mul (hΘ.contDiffAt.comp y ((hp 0).div hn (norm_ne_zero_iff.2 hy)))
  refine (contDiffAt_piLp 2).2 fun l => ?_
  fin_cases l <;> simp [twist, rotAxis]
  · exact hp 0
  · exact (hα.cos.mul (hp 1)).sub (hα.sin.mul (hp 2))
  · exact (hα.sin.mul (hp 1)).add (hα.cos.mul (hp 2))

/-- A twist is continuous. -/
theorem continuous_twist (hΘ : ContDiff ℝ ∞ Θ) : Continuous (twist R Θ) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, twist_zero]
    exact squeeze_zero_norm (fun z => (norm_twist z).le)
      (by simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3))))
  · exact (contDiffAt_twist hΘ hy).continuousAt

/-- A twist, as a homeomorphism. -/
def twistHomeomorph (R : ℝ) (Θ : ℝ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := twist R Θ
  invFun := twist R fun x => -Θ x
  left_inv := twist_neg_twist
  right_inv y := by simpa using twist_neg_twist (R := R) (Θ := fun x => -Θ x) y
  continuous_toFun := continuous_twist hΘ
  continuous_invFun := continuous_twist hΘ.neg

/-- In suitable orthogonal coordinates finitely many directions have different latitudes. -/
theorem exists_isometry_injOn {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : D.Finite) :
    ∃ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      InjOn (fun v => O v 0) D := by
  open Polynomial in
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ v ∈ D, ∀ w ∈ D, v ≠ w →
      (v 0 - w 0) + (v 1 - w 1) * t + (v 2 - w 2) * t ^ 2 ≠ 0 := by
    obtain ⟨t, ht⟩ := ((hD.prod hD).biUnion
      (t := fun q => {t : ℝ | q.1 ≠ q.2 ∧ (C (q.1 0 - q.2 0) + C (q.1 1 - q.2 1) * X +
        C (q.1 2 - q.2 2) * X ^ 2).IsRoot t}) fun q _ => by
          by_cases h : q.1 = q.2
          · simp [h]
          refine (Polynomial.finite_setOfPred_isRoot fun e => h ?_).subset fun t ht => ht.2
          ext l
          have := congrArg (fun P : ℝ[X] => P.coeff l) e
          fin_cases l <;> simp [coeff_X, coeff_C, coeff_X_pow, sub_mul] at this <;>
            simp <;> linarith).exists_notMem
    refine ⟨t, fun v hv w hw hne e => ht (mem_biUnion (mk_mem_prod hv hw) ⟨hne, ?_⟩)⟩
    simp [IsRoot, e]
  set a : EuclideanSpace ℝ (Fin 3) := !₂[1, t, t ^ 2]
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have ha : 0 < ‖a‖ := norm_pos_iff.2 fun h => by
    simpa [a] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
  have hn : ‖‖a‖⁻¹ • a‖ = ‖e₀‖ := by simp [e₀, norm_smul, ha.ne']
  set O := Submodule.reflection (ℝ ∙ (‖a‖⁻¹ • a - e₀))ᗮ
  refine ⟨O, fun v hv w hw hvw => ?_⟩
  by_contra hne
  have h0 : ∀ z, O z 0 = ‖a‖⁻¹ * (z 0 + z 1 * t + z 2 * t ^ 2) := fun z => by
    calc O z 0 = ⟪O z, e₀⟫ := by simp [e₀, EuclideanSpace.inner_single_right]
      _ = ⟪z, ‖a‖⁻¹ • a⟫ := by rw [← Submodule.reflection_sub hn, LinearIsometryEquiv.inner_map_map]
      _ = _ := by
        simp [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three, a]
        ring
  simp only [h0] at hvw
  exact ht v hv w hw hne (by linarith [mul_left_cancel₀ (inv_ne_zero ha.ne') hvw])

/-- Directions of different latitudes are turned into the horizontal plane by one twist. -/
theorem exists_twist_angle {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : D.Finite)
    (hinj : InjOn (fun v => v 0) D) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ ∀ v ∈ D, rotAxis (Θ (v 0)) v 2 = 0 := by
  classical
  have h : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ α, rotAxis α v 2 = 0 := fun v => by
    by_cases h1 : v 1 = 0
    · exact ⟨π / 2, by simp [rotAxis, h1]⟩
    · refine ⟨arctan (-(v 2 / v 1)), ?_⟩
      simp [rotAxis, sin_arctan, cos_arctan]
      field_simp
      ring
  choose α hα using h
  set s := hD.toFinset.image fun v => v 0
  set P : Polynomial ℝ := Lagrange.interpolate (s : Finset ℝ) id fun x =>
    α (invFunOn (fun v => v 0) D x)
  refine ⟨fun x => P.eval x, by simpa using P.contDiff_aeval (𝕜 := ℝ) (n := ∞), fun v hv => ?_⟩
  have hs : v 0 ∈ s := Finset.mem_image_of_mem _ (hD.mem_toFinset.2 hv)
  have e := Lagrange.eval_interpolate_at_node
    (fun x => α (invFunOn (fun v : EuclideanSpace ℝ (Fin 3) => v 0) D x))
    (v := id) (injOn_id _) hs
  simp only [id_eq] at e
  show rotAxis (P.eval (v 0)) v 2 = 0
  rw [e, hinj.leftInvOn_invFunOn hv]
  exact hα v

end Canon.GraphSplitting
