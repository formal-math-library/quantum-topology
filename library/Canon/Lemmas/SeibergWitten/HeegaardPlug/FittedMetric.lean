/-
Fields of scalar products that fit to a two-form and a one-form on three-space.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Scalar products that fit to a two-form and a one-form

A metric on three-space is given by the matrix `S` of the scalar products of covectors.  A two-form
with the components `w` is the area of the planes orthogonal to a unit vector, and the one-form with
the components `h` is the scalar product with this vector, if `S h` is the multiple `u` of `w` with
`h u = 1`, and `S` has the right determinant.  Every metric can be changed so that this holds: one
keeps the lengths on the kernel of `h` up to a factor, and makes it orthogonal to `u`.

## Main definitions

* `SeibergWitten.HeegaardPlug.Fits`: metrics that fit.
* `SeibergWitten.HeegaardPlug.fitted`: the change.

## Main results

* `SeibergWitten.HeegaardPlug.fits_fitted`: the new metric fits.
* `SeibergWitten.HeegaardPlug.Fits.fitted_eq`: metrics that fit do not change.
* `SeibergWitten.HeegaardPlug.contMDiffOn_fitted`: the change is smooth.
-/

open Manifold Matrix Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The metric with the scalar products `S` of covectors fits to the two-form with the components
`w` and the one-form with the components `h`. -/
def Fits (h w : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  S.det * (h ⬝ᵥ w) ^ 2 = 1 ∧ (h ⬝ᵥ w) • (S *ᵥ h) = w

/-- The scalar products of the covectors, made zero on `u` by multiples of `h`. -/
def planePart (h u : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - vecMulVec u h) * S * (1 - vecMulVec u h)ᵀ

/-- The metric `S`, changed so that it fits. -/
def fitted (h w : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := (h ⬝ᵥ w)⁻¹ • w
  vecMulVec u u + ((h ⬝ᵥ w) * √(vecMulVec u u + planePart h u S).det)⁻¹ • planePart h u S

variable {h u w : Fin 3 → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}

/-- Metrics on the kernel of `h` and on the line of `u` together are metrics. -/
theorem posDef_add_planePart (hS : S.PosDef) {t : ℝ} (ht : 0 < t) :
    (vecMulVec u u + t • planePart h u S).PosDef := by
  have h1 : (planePart h u S)ᵀ = planePart h u S := by
    have h2 : Sᵀ = S := by simpa using hS.isHermitian.eq
    simp only [planePart, transpose_mul, transpose_transpose, h2, Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_vecMulVec,
      transpose_smul, h1]
  · have h2 : a ⬝ᵥ (planePart h u S *ᵥ a) =
        ((1 - vecMulVec u h)ᵀ *ᵥ a) ⬝ᵥ (S *ᵥ ((1 - vecMulVec u h)ᵀ *ᵥ a)) := by
      rw [planePart, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    have h3 : (1 - vecMulVec u h)ᵀ *ᵥ a = a - (u ⬝ᵥ a) • h := by
      rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mulVec, one_mulVec,
        vecMulVec_mulVec, op_smul_eq_smul]
    have h4 : a ⬝ᵥ (vecMulVec u u *ᵥ a) = (u ⬝ᵥ a) ^ 2 := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm a u, smul_eq_mul, sq]
    rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, h4, h2, h3,
      smul_eq_mul]
    by_cases h5 : u ⬝ᵥ a = 0
    · rw [h5, zero_smul, sub_zero]
      have h6 := hS.dotProduct_mulVec_pos ha
      rw [star_trivial] at h6
      positivity
    · have h6 := hS.posSemidef.dotProduct_mulVec_nonneg (a - (u ⬝ᵥ a) • h)
      rw [star_trivial] at h6
      positivity

theorem det_planePart (hu : h ⬝ᵥ u = 1) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (planePart h u S).det = 0 := by
  have h1 : (1 - vecMulVec u h).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨u, fun h0 => by simp [h0] at hu, ?_⟩
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, hu, MulOpposite.op_one, one_smul, sub_self]
  rw [planePart, det_mul, det_mul, h1, zero_mul, zero_mul]

theorem det_add_smul (u : Fin 3 → ℝ) {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det = 0) (t : ℝ) :
    (vecMulVec u u + t • B).det = t ^ 2 * (vecMulVec u u + B).det := by
  simp only [det_fin_three, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    at hB ⊢
  linear_combination (t ^ 3 - t ^ 2) * hB

theorem planePart_mulVec (hu : h ⬝ᵥ u = 1) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    planePart h u S *ᵥ h = 0 := by
  have h1 : (1 - vecMulVec u h)ᵀ *ᵥ h = 0 := by
    rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mulVec, one_mulVec,
      vecMulVec_mulVec, dotProduct_comm, hu, MulOpposite.op_one, one_smul, sub_self]
  rw [planePart, ← mulVec_mulVec, h1, mulVec_zero]

/-- If the kernel of `h` is orthogonal to `u`, the metric is the sum of its parts. -/
theorem planePart_eq (hu : h ⬝ᵥ u = 1) (hS : Sᵀ = S) (hSh : S *ᵥ h = u) :
    planePart h u S = S - vecMulVec u u := by
  have h1 : h ᵥ* S = u := by rw [← mulVec_transpose, hS, hSh]
  rw [planePart, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h1, transpose_sub, transpose_one,
    transpose_vecMulVec, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_vecMulVec, hSh,
    vecMulVec_mul_vecMulVec, dotProduct_comm, hu, one_smul, sub_self, sub_zero]

theorem dotProduct_inv_smul (hw : 0 < h ⬝ᵥ w) : h ⬝ᵥ ((h ⬝ᵥ w)⁻¹ • w) = 1 := by
  rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hw.ne']

theorem det_add_planePart_pos (u : Fin 3 → ℝ) (hS : S.PosDef) :
    0 < (vecMulVec u u + planePart h u S).det := by
  have h1 := (posDef_add_planePart (u := u) (h := h) hS one_pos).det_pos
  rwa [one_smul] at h1

theorem posDef_fitted (hw : 0 < h ⬝ᵥ w) (hS : S.PosDef) : (fitted h w S).PosDef :=
  posDef_add_planePart hS (inv_pos.2 (mul_pos hw (Real.sqrt_pos.2 (det_add_planePart_pos _ hS))))

/-- **The new metric fits.** -/
theorem fits_fitted (hw : 0 < h ⬝ᵥ w) (hS : S.PosDef) : Fits h w (fitted h w S) := by
  have hu := dotProduct_inv_smul hw
  have hD := det_add_planePart_pos (h := h) ((h ⬝ᵥ w)⁻¹ • w) hS
  refine ⟨?_, ?_⟩
  · rw [fitted, det_add_smul _ (det_planePart hu S), inv_pow, mul_pow, Real.sq_sqrt hD.le, mul_inv,
      inv_mul_cancel_right₀ hD.ne', inv_mul_cancel₀ (pow_pos hw 2).ne']
  · rw [fitted, add_mulVec, smul_mulVec, planePart_mulVec hu, smul_zero, add_zero,
      vecMulVec_mulVec, dotProduct_comm _ h, hu, MulOpposite.op_one, one_smul, smul_smul,
      mul_inv_cancel₀ hw.ne', one_smul]

/-- **Metrics that fit do not change.** -/
theorem Fits.fitted_eq (hf : Fits h w S) (hw : 0 < h ⬝ᵥ w) (hS : S.PosDef) :
    fitted h w S = S := by
  have hSh : S *ᵥ h = (h ⬝ᵥ w)⁻¹ • w := by
    conv_rhs => rw [← hf.2, smul_smul]
    rw [hf.2, inv_mul_cancel₀ hw.ne', one_smul]
  have h1 := planePart_eq (dotProduct_inv_smul hw) (by simpa using hS.isHermitian.eq) hSh
  have h2 : (h ⬝ᵥ w) * √S.det = 1 := by
    rw [← Real.sqrt_sq hw.le, ← Real.sqrt_mul (sq_nonneg _), mul_comm, hf.1, Real.sqrt_one]
  rw [fitted, h1, add_sub_cancel, h2, inv_one, one_smul, add_sub_cancel]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}

/-- Products of smooth fields of matrices are smooth. -/
theorem contMDiffOn_mul_apply {A B : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j) s)
    (hB : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => B x i j) s) (i j : Fin 3) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x * B x) i j) s := by
  simp only [Matrix.mul_apply]
  exact contMDiffOn_finsetSum fun k _ => (hA i k).mul (hB k j)

/-- **The change of a smooth field of metrics is smooth.** -/
theorem contMDiffOn_fitted {h w : M → Fin 3 → ℝ} {S : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => h x i) s)
    (hw : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => w x i) s)
    (hS : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => S x i j) s) (hpos : ∀ x ∈ s, 0 < h x ⬝ᵥ w x)
    (hSp : ∀ x ∈ s, (S x).PosDef) (i j : Fin 3) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => fitted (h x) (w x) (S x) i j) s := by
  have hc : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => h x ⬝ᵥ w x) s :=
    contMDiffOn_finsetSum fun k _ => (hh k).mul (hw k)
  let u (x : M) : Fin 3 → ℝ := (h x ⬝ᵥ w x)⁻¹ • w x
  have hu (i : Fin 3) : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => u x i) s :=
    (hc.inv₀ fun x hx => (hpos x hx).ne').mul (hw i)
  have hP (i j : Fin 3) : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (1 - vecMulVec (u x) (h x)) i j) s :=
    contMDiffOn_const.sub ((hu i).mul (hh j))
  have hB := contMDiffOn_mul_apply (contMDiffOn_mul_apply hP hS)
    (B := fun x => (1 - vecMulVec (u x) (h x))ᵀ) fun i j => hP j i
  have hD : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => (vecMulVec (u x) (u x) + planePart (h x) (u x) (S x)).det) s := by
    simp only [det_apply']
    exact contMDiffOn_finsetSum fun σ _ => contMDiffOn_const.mul
      (contMDiffOn_finsetProd fun k _ => ((hu _).mul (hu _)).add (hB _ _))
  have hD' (x : M) (hx : x ∈ s) := det_add_planePart_pos (h := h x) (u x) (hSp x hx)
  have hr : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => √(vecMulVec (u x) (u x) + planePart (h x) (u x) (S x)).det) s := fun x hx =>
    ContDiffAt.comp_contMDiffWithinAt (f := fun x => (vecMulVec (u x) (u x) +
      planePart (h x) (u x) (S x)).det) (Real.contDiffAt_sqrt (hD' x hx).ne') (hD x hx)
  exact ((hu i).mul (hu j)).add (((hc.mul hr).inv₀ fun x hx =>
    (mul_pos (hpos x hx) (Real.sqrt_pos.2 (hD' x hx))).ne').mul (hB i j))

end Smooth

end SeibergWitten.HeegaardPlug
