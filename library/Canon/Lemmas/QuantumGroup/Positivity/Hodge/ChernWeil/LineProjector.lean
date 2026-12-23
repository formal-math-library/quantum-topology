/-
The real projection on a complex line.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineField
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Real frames of lines

In the real coordinates of `ℂ^Y` a vector `v ≠ 0` gives two orthonormal columns, those of
`v / ‖v‖` and of `i v / ‖v‖`.  Their idempotent is the orthogonal projection on the line of `v`;
it depends on the line only and commutes with multiplication by `i`.

* `HodgeRiemann.realCoord`, `HodgeRiemann.rotation`: the coordinates and multiplication by `i`.
* `HodgeRiemann.realFrame`, `HodgeRiemann.lineProjector`: the columns and the projection.
* `HodgeRiemann.sum_lineProjector_eq`: orthogonal families with the same span have the same sum.
-/

open Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann

variable {Y : Type*} [Fintype Y]

/-- The real and imaginary parts of the coordinates. -/
def realCoord (i : Y × Fin 2) : EuclideanSpace ℂ Y →L[ℝ] ℝ :=
  (if i.2 = 0 then Complex.reCLM else Complex.imCLM).comp
    ((EuclideanSpace.proj i.1).restrictScalars ℝ)

omit [Fintype Y] in
theorem realCoord_apply (i : Y × Fin 2) (v : EuclideanSpace ℂ Y) :
    realCoord i v = if i.2 = 0 then (v i.1).re else (v i.1).im := by
  unfold realCoord
  split_ifs <;> rfl

omit [Fintype Y] in
theorem realCoord_I_smul (y : Y) (v : EuclideanSpace ℂ Y) :
    realCoord (y, 0) (Complex.I • v) = -realCoord (y, 1) v ∧
      realCoord (y, 1) (Complex.I • v) = realCoord (y, 0) v := by
  simp [realCoord_apply]

theorem sum_realCoord_mul (v w : EuclideanSpace ℂ Y) :
    ∑ i, realCoord i v * realCoord i w = (⟪v, w⟫_ℂ).re := by
  rw [Fintype.sum_prod_type, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [realCoord_apply, Fin.sum_univ_two, mul_comm]

variable [DecidableEq Y]

/-- Multiplication by `i` in real coordinates. -/
def rotation (Y : Type*) [DecidableEq Y] : Matrix (Y × Fin 2) (Y × Fin 2) ℝ :=
  Matrix.of fun i l => if i.1 = l.1 then (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i.2 l.2 else 0

theorem rotation_mulVec (v : EuclideanSpace ℂ Y) :
    (rotation Y *ᵥ fun i => realCoord i v) = fun i => realCoord i (Complex.I • v) := by
  funext i
  obtain ⟨y, a⟩ := i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · fin_cases a <;> simp [rotation, Fin.sum_univ_two, realCoord_I_smul]
  · intro x _ hx
    simp [rotation, hx.symm]
  · simp

variable {v w : EuclideanSpace ℂ Y}

/-- The columns of `v / ‖v‖` and `i v / ‖v‖`. -/
def realFrame (v : EuclideanSpace ℂ Y) : Matrix (Y × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i a => ‖v‖⁻¹ * realCoord i (Complex.I ^ (a : ℕ) • v)

/-- The projection on the line of a vector. -/
def lineProjector (v : EuclideanSpace ℂ Y) : Matrix (Y × Fin 2) (Y × Fin 2) ℝ :=
  realFrame v * (realFrame v)ᵀ

omit [DecidableEq Y] in
theorem transpose_realFrame_mul (v w : EuclideanSpace ℂ Y) (a b : Fin 2) :
    ((realFrame v)ᵀ * realFrame w) a b =
      ‖v‖⁻¹ * ‖w‖⁻¹ * (⟪Complex.I ^ (a : ℕ) • v, Complex.I ^ (b : ℕ) • w⟫_ℂ).re := by
  rw [← sum_realCoord_mul, Finset.mul_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Matrix.transpose_apply, realFrame, Matrix.of_apply]; ring

omit [DecidableEq Y] in
theorem transpose_realFrame_mul_self (hv : v ≠ 0) : (realFrame v)ᵀ * realFrame v = 1 := by
  refine Matrix.ext fun a b => ?_
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [transpose_realFrame_mul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
  fin_cases a <;> fin_cases b <;> simp [sq] <;> field_simp

omit [DecidableEq Y] in
theorem transpose_realFrame_mul_of_inner_eq_zero (h : ⟪v, w⟫_ℂ = 0) :
    (realFrame v)ᵀ * realFrame w = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [transpose_realFrame_mul, inner_smul_left, inner_smul_right, h]
  simp

theorem rotation_mul_realFrame (v : EuclideanSpace ℂ Y) :
    rotation Y * realFrame v = realFrame v * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.ext fun i a => ?_
  have h : (rotation Y * realFrame v) i a =
      ‖v‖⁻¹ * realCoord i (Complex.I • Complex.I ^ (a : ℕ) • v) := by
    rw [← congrFun (rotation_mulVec _) i, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by simp only [realFrame, Matrix.of_apply]; ring
  rw [h, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> simp [realFrame, smul_smul]

omit [Fintype Y] in
theorem transpose_rotation : (rotation Y)ᵀ = -rotation Y := by
  refine Matrix.ext fun i l => ?_
  obtain ⟨y, a⟩ := i
  obtain ⟨x, b⟩ := l
  simp only [Matrix.transpose_apply, Matrix.neg_apply, rotation, Matrix.of_apply, eq_comm (a := x)]
  split_ifs
  · fin_cases a <;> fin_cases b <;> simp
  · simp

theorem rotation_mul_lineProjector (v : EuclideanSpace ℂ Y) :
    rotation Y * lineProjector v = lineProjector v * rotation Y := by
  have h := congrArg Matrix.transpose (rotation_mul_realFrame v)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_rotation, Matrix.mul_neg,
    show (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, -1; 1, 0] from
      Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp, Matrix.neg_mul, neg_inj] at h
  rw [lineProjector, ← Matrix.mul_assoc, rotation_mul_realFrame, Matrix.mul_assoc, Matrix.mul_assoc,
    h]

omit [Fintype Y] [DecidableEq Y] in
theorem realCoord_smul (c : ℂ) (i : Y × Fin 2) (v : EuclideanSpace ℂ Y) :
    realCoord i (c • v) = c.re * realCoord i v + c.im * realCoord i (Complex.I • v) := by
  simp only [realCoord_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp [sub_eq_add_neg]

omit [DecidableEq Y] in
theorem lineProjector_smul {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℂ Y) :
    lineProjector (c • v) = lineProjector v := by
  refine Matrix.ext fun i l => ?_
  have h : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have hsq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [lineProjector, Matrix.mul_apply, Fin.sum_univ_two, realFrame, Matrix.of_apply,
    Matrix.transpose_apply, norm_smul, mul_inv, smul_smul, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_mul, one_smul]
  rw [realCoord_smul c i, realCoord_smul c l, realCoord_smul (Complex.I * c) i,
    realCoord_smul (Complex.I * c) l]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  rw [hsq]
  ring

omit [DecidableEq Y] in
theorem lineProjector_mulVec (v w : EuclideanSpace ℂ Y) :
    (lineProjector v *ᵥ fun i => realCoord i w) =
      fun i => realCoord i ((⟪v, w⟫_ℂ / (‖v‖ : ℂ) ^ 2) • v) := by
  funext i
  have h : ∀ a : Fin 2, ((realFrame v)ᵀ *ᵥ fun l => realCoord l w) a =
      ‖v‖⁻¹ * (⟪Complex.I ^ (a : ℕ) • v, w⟫_ℂ).re := fun a => by
    rw [← sum_realCoord_mul, Finset.mul_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [Matrix.transpose_apply, realFrame, Matrix.of_apply]; ring
  rw [lineProjector, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, h,
    realCoord_smul, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp [realFrame, inner_smul_left]
  ring

omit [DecidableEq Y] in
theorem sum_lineProjector_mulVec {κ : Type*} [Fintype κ] {v : κ → EuclideanSpace ℂ Y}
    (hv : ∀ b, v b ≠ 0) (horth : Pairwise fun b c => ⟪v b, v c⟫_ℂ = 0)
    (hw : w ∈ Submodule.span ℂ (Set.range v)) :
    ((∑ b, lineProjector (v b)) *ᵥ fun i => realCoord i w) = fun i => realCoord i w := by
  have h : ∑ b, (⟪v b, w⟫_ℂ / (‖v b‖ : ℂ) ^ 2) • v b = w := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      have h1 : ⟪v c, v c⟫_ℂ / (‖v c‖ : ℂ) ^ 2 = 1 := by
        rw [inner_self_eq_norm_sq_to_K]
        exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv c))))
      rw [Finset.sum_eq_single c (fun b _ hb => by rw [horth hb, zero_div, zero_smul])
        (by simp), h1, one_smul]
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right, add_div, add_smul, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx =>
      simp_rw [inner_smul_right, mul_div_assoc, ← smul_smul, ← Finset.smul_sum]
      rw [hx]
  funext i
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  simp only [lineProjector_mulVec, ← map_sum, h]

omit [DecidableEq Y] in
theorem transpose_sum_lineProjector {κ : Type*} [Fintype κ] (v : κ → EuclideanSpace ℂ Y) :
    (∑ b, lineProjector (v b))ᵀ = ∑ b, lineProjector (v b) := by
  simp [Matrix.transpose_sum, lineProjector, Matrix.transpose_mul]

omit [DecidableEq Y] in
theorem sum_lineProjector_mul_sum_lineProjector {κ μ : Type*} [Fintype κ] [Fintype μ]
    {v : κ → EuclideanSpace ℂ Y} {u : μ → EuclideanSpace ℂ Y} (hv : ∀ b, v b ≠ 0)
    (hov : Pairwise fun b c => ⟪v b, v c⟫_ℂ = 0)
    (hmem : ∀ c, u c ∈ Submodule.span ℂ (Set.range v)) :
    (∑ b, lineProjector (v b)) * (∑ c, lineProjector (u c)) = ∑ c, lineProjector (u c) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lineProjector, ← Matrix.mul_assoc]
  congr 1
  refine Matrix.ext fun i a => ?_
  have h := congrFun (sum_lineProjector_mulVec hv hov
    (Submodule.smul_mem _ (Complex.I ^ (a : ℕ)) (hmem c))) i
  simp only [Matrix.mulVec, dotProduct] at h
  simp only [Matrix.mul_apply, realFrame, Matrix.of_apply]
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq Y] in
/-- **Orthogonal families with the same span have the same sum of projections.** -/
theorem sum_lineProjector_eq {κ μ : Type*} [Fintype κ] [Fintype μ]
    {v : κ → EuclideanSpace ℂ Y} {u : μ → EuclideanSpace ℂ Y} (hv : ∀ b, v b ≠ 0)
    (hu : ∀ c, u c ≠ 0) (hov : Pairwise fun b c => ⟪v b, v c⟫_ℂ = 0)
    (hou : Pairwise fun b c => ⟪u b, u c⟫_ℂ = 0)
    (hspan : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range u)) :
    ∑ b, lineProjector (v b) = ∑ c, lineProjector (u c) := by
  have h1 := sum_lineProjector_mul_sum_lineProjector hv hov
    fun c => hspan.symm ▸ Submodule.subset_span (Set.mem_range_self (f := u) c)
  have h2 := congrArg Matrix.transpose (sum_lineProjector_mul_sum_lineProjector hu hou
    fun b => hspan ▸ Submodule.subset_span (Set.mem_range_self (f := v) b))
  rw [Matrix.transpose_mul, transpose_sum_lineProjector, transpose_sum_lineProjector] at h2
  exact h2.symm.trans h1

end HodgeRiemann
