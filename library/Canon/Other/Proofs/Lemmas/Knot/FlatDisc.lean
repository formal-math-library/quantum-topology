import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The flat disc spanning the round unknot

Elementary facts on horizontal discs and on the standard unit circle used as the unknot.
-/

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Canon.FlatDisc

/-- The horizontal disc of radius `r` about the origin. -/
def flatDisc (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2}

/-- The upward unit vector. -/
def up : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

lemma deriv_unitCircleAt (t : ℝ) : deriv (Link.unitCircleAt 0) t =
    !₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t), 2 * Real.pi * Real.cos (2 * Real.pi * t), 0] := by
  have ha : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h : HasDerivAt (fun u => (![3 * (0 : ℝ) + Real.cos (2 * Real.pi * u),
      Real.sin (2 * Real.pi * u), 0] : Fin 3 → ℝ))
      ![-(2 * Real.pi) * Real.sin (2 * Real.pi * t), 2 * Real.pi * Real.cos (2 * Real.pi * t), 0]
      t := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · exact (ha.cos.const_add (3 * (0 : ℝ))).congr_deriv (by simp; ring)
    · exact ha.sin.congr_deriv (by simp; ring)
    · simpa using hasDerivAt_const t (0 : ℝ)
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h).deriv

lemma image_unlink_one :
    (Link.unlink 1).image = {p | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 = 1} := by
  ext p
  simp only [Link.image, Link.unlink, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    simp [Fin.fin_one_eq_zero i, Link.unitCircleAt]
  · rintro ⟨h2, hr⟩
    refine ⟨0, Complex.arg ⟨p 0, p 1⟩ / (2 * Real.pi), ?_⟩
    have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]; simp [← sq, hr]
    have hz : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := by intro h; simp [h] at hn
    ext j
    fin_cases j <;>
      simp [Link.unitCircleAt, mul_div_cancel₀, Real.pi_ne_zero, Complex.cos_arg hz,
        Complex.sin_arg, hn, h2]

lemma contDiff_coord (j : Fin 3) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) => p j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

lemma hasFDerivAt_coord (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

lemma isCompact_flatDisc (r : ℝ) : IsCompact (flatDisc r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2) (g := fun _ => r ^ 2)
        (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := |r|)).subset
      fun p hp => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa [Fin.sum_univ_three, hp.1, sq_abs] using hp.2

lemma convex_flatDisc (r : ℝ) : Convex ℝ (flatDisc r) := by
  intro p hp q hq a b ha hb hab
  refine ⟨by simp [hp.1, hq.1], ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, mul_le_mul_of_nonneg_left hp.2 ha,
    mul_le_mul_of_nonneg_left hq.2 hb, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 0 - q 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 1 - q 1))]

end Canon.FlatDisc

end
