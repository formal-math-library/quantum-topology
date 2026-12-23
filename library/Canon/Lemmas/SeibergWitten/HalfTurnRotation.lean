/-
The rotation from the twisted frame of the half-turn manifold to the coordinate frame.
-/
import Canon.Lemmas.SeibergWitten.HalfTurnSymbol

/-!
# The linearised operator of the half-turn manifold in the coordinate frame

On the three-torus, the double cover of the half-turn manifold, triples `(φ, b, f)` of a spinor,
a one-form and a function given in the lifted twisted frame are read in the coordinate frame by
a rotation `SeibergWitten.halfTurnRot` that depends on the first coordinate.  In the coordinate
frame the principal part of the linearised operator has constant coefficients, and the
eigenvalue equation bounds it pointwise.

* `SeibergWitten.halfTurnRot`, `SeibergWitten.halfTurnRotCLM`: the rotation, linear in the
  vector `(1, cos, sin)` of the angle.
* `SeibergWitten.tripleNormSq_halfTurnRot`: the rotation preserves the Euclidean square norm.
* `SeibergWitten.tripleNormSq_principal_halfTurnRot_le`: for a pointwise solution of the
  eigenvalue equation with `|μ| ≤ 1/2`, the principal part in the coordinate frame is bounded
  by `6` times the norm.
-/

open Set Quaternion

noncomputable section

namespace SeibergWitten

/-- The triple `(φ, b, f)` in the twisted frame, read in the coordinate frame: for
`x = (1, C, S)` with `C = cos 2πx₀`, `S = sin 2πx₀` this is the rotation of the one-form by the
angle `2πx₀` about the first axis, with its lift to spinors (a spinor `φ` goes to
`((1 + C) φ + S φ j + S i φ + (1 - C) i φ j) / 2`).  It is linear in `x`. -/
def halfTurnRot (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  ((1 / 2 : ℝ) • ((x 0 + x 1) • v.1 + x 2 • (v.1 * imQ (Pi.single 1 1))
      + x 2 • (imQ (Pi.single 0 1) * v.1)
      + (x 0 - x 1) • (imQ (Pi.single 0 1) * v.1 * imQ (Pi.single 1 1))),
    ![x 0 * v.2.1 0, x 1 * v.2.1 1 - x 2 * v.2.1 2, x 2 * v.2.1 1 + x 1 * v.2.1 2],
    x 0 * v.2.2)

/-- The real part of the spinor of the rotated triple. -/
theorem halfTurnRot_re (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnRot x v).1.re = 1 / 2 * ((x 0 + x 1) * v.1.re - x 2 * v.1.imJ - x 2 * v.1.imI
      + (x 0 - x 1) * v.1.imK) := by
  simp [halfTurnRot, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The first imaginary part of the spinor of the rotated triple. -/
theorem halfTurnRot_imI (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnRot x v).1.imI = 1 / 2 * ((x 0 + x 1) * v.1.imI - x 2 * v.1.imK + x 2 * v.1.re
      - (x 0 - x 1) * v.1.imJ) := by
  simp [halfTurnRot, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The second imaginary part of the spinor of the rotated triple. -/
theorem halfTurnRot_imJ (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnRot x v).1.imJ = 1 / 2 * ((x 0 + x 1) * v.1.imJ + x 2 * v.1.re - x 2 * v.1.imK
      - (x 0 - x 1) * v.1.imI) := by
  simp [halfTurnRot, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The third imaginary part of the spinor of the rotated triple. -/
theorem halfTurnRot_imK (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnRot x v).1.imK = 1 / 2 * ((x 0 + x 1) * v.1.imK + x 2 * v.1.imI + x 2 * v.1.imJ
      + (x 0 - x 1) * v.1.re) := by
  simp [halfTurnRot, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The one-form of the rotated triple. -/
theorem halfTurnRot_form (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnRot x v).2.1 =
      ![x 0 * v.2.1 0, x 1 * v.2.1 1 - x 2 * v.2.1 2, x 2 * v.2.1 1 + x 1 * v.2.1 2] :=
  rfl

/-- The function of the rotated triple. -/
theorem halfTurnRot_fn (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnRot x v).2.2 = x 0 * v.2.2 :=
  rfl

/-- The rotation is additive in the vector `x`. -/
theorem halfTurnRot_add_left (x x' : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    halfTurnRot (x + x') v = halfTurnRot x v + halfTurnRot x' v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp [halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK] <;> ring
  · funext k
    fin_cases k <;> simp [halfTurnRot_form] <;> ring
  · simp [halfTurnRot_fn]
    ring

/-- The rotation is homogeneous in the vector `x`. -/
theorem halfTurnRot_smul_left (c : ℝ) (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    halfTurnRot (c • x) v = c • halfTurnRot x v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp [halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK] <;> ring
  · funext k
    fin_cases k <;> simp [halfTurnRot_form] <;> ring
  · simp [halfTurnRot_fn]
    ring

/-- The rotation is additive in the triple. -/
theorem halfTurnRot_add_right (x : Fin 3 → ℝ) (v v' : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    halfTurnRot x (v + v') = halfTurnRot x v + halfTurnRot x v' := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp [halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK] <;> ring
  · funext k
    fin_cases k <;> simp [halfTurnRot_form] <;> ring
  · simp [halfTurnRot_fn]
    ring

/-- The rotation is homogeneous in the triple. -/
theorem halfTurnRot_smul_right (c : ℝ) (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    halfTurnRot x (c • v) = c • halfTurnRot x v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp [halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK] <;> ring
  · funext k
    fin_cases k <;> simp [halfTurnRot_form] <;> ring
  · simp [halfTurnRot_fn]
    ring

/-- The rotation as a continuous bilinear map. -/
def halfTurnRotCLM : (Fin 3 → ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ]
    ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
          ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ halfTurnRot halfTurnRot_add_left halfTurnRot_smul_left
        halfTurnRot_add_right halfTurnRot_smul_right)

/-- The continuous bilinear map is the rotation. -/
theorem halfTurnRotCLM_apply (x : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    halfTurnRotCLM x v = halfTurnRot x v := by
  simp [halfTurnRotCLM]

/-- The rotation preserves the Euclidean square norm. -/
theorem tripleNormSq_halfTurnRot {C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (halfTurnRot ![1, C, S] v) = tripleNormSq v := by
  simp only [tripleNormSq, halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK,
    halfTurnRot_form, halfTurnRot_fn, Matrix.cons_val]
  linear_combination (v.2.1 1 ^ 2 + v.2.1 2 ^ 2 - v.1.re * v.1.imK + 1 / 2 * v.1.re ^ 2
    + v.1.imI * v.1.imJ + 1 / 2 * v.1.imI ^ 2 + 1 / 2 * v.1.imJ ^ 2 + 1 / 2 * v.1.imK ^ 2) * hCS

/-- The real part of the spinor of the principal part. -/
theorem torusPrincipal_re (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusPrincipal c v).1.re = -(c 0 * v.1.imI + c 1 * v.1.imJ + c 2 * v.1.imK) := by
  simp [torusPrincipal, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The first imaginary part of the spinor of the principal part. -/
theorem torusPrincipal_imI (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusPrincipal c v).1.imI = c 0 * v.1.re + c 1 * v.1.imK - c 2 * v.1.imJ := by
  simp [torusPrincipal, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The second imaginary part of the spinor of the principal part. -/
theorem torusPrincipal_imJ (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusPrincipal c v).1.imJ = c 1 * v.1.re - c 0 * v.1.imK + c 2 * v.1.imI := by
  simp [torusPrincipal, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The third imaginary part of the spinor of the principal part. -/
theorem torusPrincipal_imK (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusPrincipal c v).1.imK = c 2 * v.1.re + c 0 * v.1.imJ - c 1 * v.1.imI := by
  simp [torusPrincipal, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The one-form of the principal part. -/
theorem torusPrincipal_form (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusPrincipal c v).2.1 =
      ![-(c 1 * v.2.1 2 - c 2 * v.2.1 1) + 2 * (c 0 * v.2.2),
        -(c 2 * v.2.1 0 - c 0 * v.2.1 2) + 2 * (c 1 * v.2.2),
        -(c 0 * v.2.1 1 - c 1 * v.2.1 0) + 2 * (c 2 * v.2.2)] := by
  funext k
  fin_cases k <;> rfl

/-- The function of the principal part. -/
theorem torusPrincipal_fn (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusPrincipal c v).2.2 = -2 * (c 0 * v.2.1 0 + c 1 * v.2.1 1 + c 2 * v.2.1 2) := by
  simp [torusPrincipal, Fin.sum_univ_three]

/-- The rotation carries the principal part in the twisted frame to that in the coordinate
frame, up to the term of the derivative of the rotation. -/
theorem sum_torusPrincipal_halfTurnRot {C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (g : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    ∑ m, torusPrincipal (Pi.single m 1)
      (halfTurnRot ![1, C, S]
          (∑ i, (!![1, 0, 0; 0, C, S; 0, -S, C] : Matrix (Fin 3) (Fin 3) ℝ) i m • g i)
        + if m = 0 then (2 * Real.pi) • halfTurnRot ![0, -S, C] v else 0) =
      halfTurnRot ![1, C, S] (∑ i, torusPrincipal (Pi.single i 1) (g i))
        + (2 * Real.pi) • torusPrincipal (Pi.single 0 1) (halfTurnRot ![0, -S, C] v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext
    · simp [Fin.sum_univ_three, torusPrincipal_re, torusPrincipal_imI, torusPrincipal_imJ,
        torusPrincipal_imK, halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK]
      linear_combination (-(1 / 2) * (g 1).1.imI - (1 / 2) * (g 1).1.imJ + (1 / 2) * (g 2).1.re
        - (1 / 2) * (g 2).1.imK) * hCS
    · simp [Fin.sum_univ_three, torusPrincipal_re, torusPrincipal_imI, torusPrincipal_imJ,
        torusPrincipal_imK, halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK]
      linear_combination (-(1 / 2) * (g 1).1.re + (1 / 2) * (g 1).1.imK - (1 / 2) * (g 2).1.imI
        - (1 / 2) * (g 2).1.imJ) * hCS
    · simp [Fin.sum_univ_three, torusPrincipal_re, torusPrincipal_imI, torusPrincipal_imJ,
        torusPrincipal_imK, halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK]
      linear_combination ((1 / 2) * (g 1).1.re - (1 / 2) * (g 1).1.imK + (1 / 2) * (g 2).1.imI
        + (1 / 2) * (g 2).1.imJ) * hCS
    · simp [Fin.sum_univ_three, torusPrincipal_re, torusPrincipal_imI, torusPrincipal_imJ,
        torusPrincipal_imK, halfTurnRot_re, halfTurnRot_imI, halfTurnRot_imJ, halfTurnRot_imK]
      linear_combination (-(1 / 2) * (g 1).1.imI - (1 / 2) * (g 1).1.imJ + (1 / 2) * (g 2).1.re
        - (1 / 2) * (g 2).1.imK) * hCS
  · funext k
    fin_cases k
    · simp [Fin.sum_univ_three, torusPrincipal_form, halfTurnRot_form, halfTurnRot_fn]
      linear_combination (-(g 1).2.1 2 + (g 2).2.1 1) * hCS
    · simp [Fin.sum_univ_three, torusPrincipal_form, halfTurnRot_form, halfTurnRot_fn]
      ring
    · simp [Fin.sum_univ_three, torusPrincipal_form, halfTurnRot_form, halfTurnRot_fn]
      ring
  · simp [Fin.sum_univ_three, torusPrincipal_fn, halfTurnRot_form, halfTurnRot_fn]
    linear_combination (-2 * (g 1).2.1 1 - 2 * (g 2).2.1 2) * hCS

/-- The rotated part of order zero at `t = 0` minus the term of the derivative of the rotation
has square norm `(π² + 16) |φ|²`. -/
theorem tripleNormSq_halfTurnRot_halfTurnModel_zero_sub {C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (halfTurnRot ![1, C, S] (halfTurnModel 0 v)
        - (2 * Real.pi) • torusPrincipal (Pi.single 0 1) (halfTurnRot ![0, -S, C] v)) =
      (Real.pi ^ 2 + 16) * (v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2) := by
  simp [tripleNormSq, torusPrincipal_re, torusPrincipal_imI, torusPrincipal_imJ,
    torusPrincipal_imK, torusPrincipal_form, torusPrincipal_fn, halfTurnRot_re, halfTurnRot_imI,
    halfTurnRot_imJ, halfTurnRot_imK, halfTurnRot_form, halfTurnRot_fn, halfTurnModel_re,
    halfTurnModel_imI, halfTurnModel_imJ, halfTurnModel_imK, halfTurnModel_form,
    halfTurnModel_fn]
  linear_combination (4 * Real.pi * v.1.re ^ 2 - 4 * Real.pi * v.1.imI ^ 2
    + 4 * Real.pi * v.1.imJ ^ 2 - 4 * Real.pi * v.1.imK ^ 2 - Real.pi ^ 2 * v.1.re * v.1.imK
    + (1 / 2) * Real.pi ^ 2 * v.1.re ^ 2 + Real.pi ^ 2 * v.1.imI * v.1.imJ
    + (1 / 2) * Real.pi ^ 2 * v.1.imI ^ 2 + (1 / 2) * Real.pi ^ 2 * v.1.imJ ^ 2
    + (1 / 2) * Real.pi ^ 2 * v.1.imK ^ 2 + 16 * v.1.re * v.1.imK + 8 * v.1.re ^ 2
    - 16 * v.1.imI * v.1.imJ + 8 * v.1.imI ^ 2 + 8 * v.1.imJ ^ 2 + 8 * v.1.imK ^ 2) * hCS

/-- The part of order zero moves by at most `t |v| / 4` between `0` and `t`. -/
theorem tripleNormSq_halfTurnModel_sub_zero_le (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (halfTurnModel t v - halfTurnModel 0 v) ≤ t ^ 2 / 16 * tripleNormSq v := by
  simp [tripleNormSq, halfTurnModel_re, halfTurnModel_imI, halfTurnModel_imJ, halfTurnModel_imK,
    halfTurnModel_form, halfTurnModel_fn]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (v.2.1 0)),
    mul_nonneg (sq_nonneg t) (sq_nonneg (v.2.1 1)), mul_nonneg (sq_nonneg t) (sq_nonneg (v.2.1 2)),
    mul_nonneg (sq_nonneg t) (sq_nonneg v.1.re), mul_nonneg (sq_nonneg t) (sq_nonneg v.1.imI),
    mul_nonneg (sq_nonneg t) (sq_nonneg v.1.imK)]

/-- The Euclidean square norm of a difference: `|x - y|² ≤ 5 |x|² + (5/4) |y|²`. -/
theorem tripleNormSq_sub_le_five_mul (x y : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (x - y) ≤ 5 * tripleNormSq x + 5 / 4 * tripleNormSq y := by
  simp only [tripleNormSq, Prod.fst_sub, Prod.snd_sub, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Pi.sub_apply]
  nlinarith [sq_nonneg (2 * x.1.re + y.1.re / 2), sq_nonneg (2 * x.1.imI + y.1.imI / 2),
    sq_nonneg (2 * x.1.imJ + y.1.imJ / 2), sq_nonneg (2 * x.1.imK + y.1.imK / 2),
    sq_nonneg (2 * x.2.1 0 + y.2.1 0 / 2), sq_nonneg (2 * x.2.1 1 + y.2.1 1 / 2),
    sq_nonneg (2 * x.2.1 2 + y.2.1 2 / 2), sq_nonneg (2 * x.2.2 + y.2.2 / 2)]

/-- **The equation in the coordinate frame.**  Let `v`, with the derivatives `g i` along the
twisted frame, solve the eigenvalue equation pointwise.  Then the principal part of the
coordinate frame, applied to the derivatives along the coordinate fields of the rotated
function (`∑ i, R i m • g i` rotated, plus the derivative of the rotation for `m = 0`), is
bounded by `6 |v|`, less than `2 π |v|`. -/
theorem tripleNormSq_principal_halfTurnRot_le {C S t μ : ℝ} (hCS : C ^ 2 + S ^ 2 = 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hμ : |μ| ≤ 1 / 2) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
    (g : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
    (h : halfTurnModel t v + ∑ i, torusPrincipal (Pi.single i 1) (g i) = μ • v) :
    tripleNormSq (∑ m, torusPrincipal (Pi.single m 1)
      (halfTurnRot ![1, C, S]
          (∑ i, (!![1, 0, 0; 0, C, S; 0, -S, C] : Matrix (Fin 3) (Fin 3) ℝ) i m • g i)
        + if m = 0 then (2 * Real.pi) • halfTurnRot ![0, -S, C] v else 0)) ≤
      36 * tripleNormSq v := by
  have hsum : ∑ i, torusPrincipal (Pi.single i 1) (g i) = μ • v - halfTurnModel t v :=
    eq_sub_of_add_eq' h
  have hsplit : halfTurnRot ![1, C, S] (μ • v - halfTurnModel t v)
        + (2 * Real.pi) • torusPrincipal (Pi.single 0 1) (halfTurnRot ![0, -S, C] v) =
      (μ • halfTurnRot ![1, C, S] v
          - halfTurnRot ![1, C, S] (halfTurnModel t v - halfTurnModel 0 v))
        - (halfTurnRot ![1, C, S] (halfTurnModel 0 v)
          - (2 * Real.pi) • torusPrincipal (Pi.single 0 1) (halfTurnRot ![0, -S, C] v)) := by
    simp only [← halfTurnRotCLM_apply, map_sub, map_smul]
    abel
  rw [sum_torusPrincipal_halfTurnRot hCS, hsum, hsplit]
  have h1 := tripleNormSq_sub_le_five_mul
    (μ • halfTurnRot ![1, C, S] v
      - halfTurnRot ![1, C, S] (halfTurnModel t v - halfTurnModel 0 v))
    (halfTurnRot ![1, C, S] (halfTurnModel 0 v)
      - (2 * Real.pi) • torusPrincipal (Pi.single 0 1) (halfTurnRot ![0, -S, C] v))
  have h2 := tripleNormSq_smul_sub_le μ (halfTurnRot ![1, C, S] v)
    (halfTurnRot ![1, C, S] (halfTurnModel t v - halfTurnModel 0 v))
  rw [tripleNormSq_halfTurnRot hCS, tripleNormSq_halfTurnRot hCS] at h2
  have h3 := tripleNormSq_halfTurnModel_sub_zero_le t v
  rw [tripleNormSq_halfTurnRot_halfTurnModel_zero_sub hCS] at h1
  have hT := tripleNormSq_nonneg v
  have hΦ0 : 0 ≤ v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2 := by positivity
  have hΦ : v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2 ≤ tripleNormSq v := by
    unfold tripleNormSq
    nlinarith [sq_nonneg (v.2.1 0), sq_nonneg (v.2.1 1), sq_nonneg (v.2.1 2), sq_nonneg v.2.2]
  have hμ2 : μ ^ 2 ≤ 1 / 4 := by
    have := abs_le.1 hμ
    nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hπ : Real.pi ^ 2 ≤ 10.3 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have hμT := mul_le_mul_of_nonneg_right hμ2 hT
  have htT := mul_le_mul_of_nonneg_right ht2 hT
  have hπΦ := mul_le_mul_of_nonneg_right hπ hΦ0
  linarith

end SeibergWitten
