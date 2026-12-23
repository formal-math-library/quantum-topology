import Canon.Lemmas.UnitaryApprox.Numeric
import Canon.Lemmas.UnitaryApprox.Frame
import Canon.Lemmas.Complexity.PolyTime.Pi

/-!
# The rational rotations in exact arithmetic

The rotation `UnitaryApprox.rot c t` along a direction `c` of the frame has entries that are
rational functions of the parameter `t`. For `t = tn / (td * X)` with natural numbers `tn`, `td`,
`X` all its entries have the denominator `td² X² + tn²`, and the numerators are Gaussian integers.
This file writes the rotation in the exact arithmetic of `Canon.Lemmas.UnitaryApprox.Numeric`
(numerators written by four natural numbers, one shared denominator).

## Main definitions

* `UnitaryApprox.rotNum c tn td X`: the numerators and the denominator of the rotation along `c`
  with the parameter `tn / (td * X)`.

## Main results

* `UnitaryApprox.val_rotNum_of_pos`, `UnitaryApprox.val_rotNum`, `UnitaryApprox.val_rotNum_rat`:
  the numeric rotation writes the rotation, in particular the rotation with the parameter
  `t * (1 / 2) ^ j` at `X = 2 ^ j`, for a nonnegative rational number `t = tn / td`.
* `UnitaryApprox.polyTime_rotNum`: the numeric rotations at `X = 2 ^ j` are computed in time
  polynomial in `j`, for `j` written in unary.
-/

open Complexity Matrix

namespace UnitaryApprox

/-- The entries of the three skew-Hermitian matrices of size two of the frame, each written by
four natural numbers. -/
def skewPauliNum : Fin 3 → Fin 2 → Fin 2 → NatGauss :=
  ![![![0, NatGauss.ofNat 1], ![(NatGauss.ofNat 1).neg, 0]],
    ![![0, NatGauss.unitI], ![NatGauss.unitI, 0]],
    ![![NatGauss.unitI, 0], ![0, NatGauss.unitI.neg]]]

/-- The quadruples of `UnitaryApprox.skewPauliNum` stand for the entries of the three matrices
of `UnitaryApprox.skewPauli`. -/
theorem val_skewPauliNum (k : Fin 3) (a b : Fin 2) :
    (skewPauliNum k a b).val = skewPauli k a b := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [skewPauliNum, skewPauli, NatGauss.val_zero, NatGauss.val_neg, NatGauss.val_ofNat,
      NatGauss.val_unitI]

variable {n : Type*}

/-- The entries of the matrix of size two of a direction of the frame, each written by four
natural numbers. -/
def FrameIndex.modelNum (c : FrameIndex n) (a b : Fin 2) : NatGauss :=
  if c.2.2 then (skewPauliNum c.2.1 a b).neg else skewPauliNum c.2.1 a b

/-- The quadruples of `UnitaryApprox.FrameIndex.modelNum` stand for the entries of the matrix of
size two of the direction. -/
theorem FrameIndex.val_modelNum (c : FrameIndex n) (a b : Fin 2) :
    (c.modelNum a b).val = c.model a b := by
  unfold FrameIndex.modelNum FrameIndex.model FrameIndex.sign
  split_ifs <;> simp [NatGauss.val_neg, val_skewPauliNum]

variable [DecidableEq n]

/-- The entries of a matrix of size two copied to the rows and columns of the pair of indices of
a direction. -/
theorem FrameIndex.incl_mul_mul_transpose_apply (c : FrameIndex n)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (i k : n) :
    (c.incl * N * c.inclᵀ) i k = ∑ a, ∑ b,
      if i = ![c.1.1.1, c.1.1.2] a ∧ k = ![c.1.1.1, c.1.1.2] b then N a b else 0 := by
  have h : ∀ (i : n) (a : Fin 2), c.incl i a = if i = ![c.1.1.1, c.1.1.2] a then 1 else 0 :=
    fun _ _ => rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : i = ![c.1.1.1, c.1.1.2] a <;> by_cases h2 : k = ![c.1.1.1, c.1.1.2] b <;>
    simp [h1, h2]


/-- The rotation in the form that has one denominator: the identity plus the copy, to the rows
and columns of the pair of indices, of `(-2t² + 2t M) / (1 + t²)`, where `M` is the matrix of size
two of the direction. -/
theorem rot_eq_one_add (c : FrameIndex n) (t : ℝ) :
    rot c t = 1 + c.incl * ((((-(2 * t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) • c.model) * c.inclᵀ := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  have h1 : (1 - t ^ 2) / (1 + t ^ 2) = 1 + -(2 * t ^ 2) / (1 + t ^ 2) := by
    field_simp
    ring
  rw [rot, h1, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  congr 3
  abel

variable {ι : Type} [DecidableEq ι]

/-- The rotation along the direction `c` with the parameter `tn / (td * X)`, in exact arithmetic:
the numerators of its entries over the shared denominator `E = td² X² + tn²`, that is `E` on the
diagonal, plus `-2 tn² + 2 tn td X • M` on the rows and columns of the pair of indices of `c`,
where `M` is the matrix of size two of `c`. -/
def rotNum (c : FrameIndex ι) (tn td X : ℕ) : NumMat ι :=
  (fun i k => (if i = k then NatGauss.ofNat (td * td * (X * X) + tn * tn) else 0) +
      ∑ a : Fin 2, ∑ b : Fin 2,
        if i = ![c.1.1.1, c.1.1.2] a ∧ k = ![c.1.1.1, c.1.1.2] b then
          (if a = b then (NatGauss.ofNat (2 * (tn * tn))).neg else 0) +
            (NatGauss.ofNat (2 * (tn * td * X))).mul (c.modelNum a b)
        else 0,
    td * td * (X * X) + tn * tn)

/-- The denominator of the numeric rotation. -/
theorem rotNum_snd (c : FrameIndex ι) (tn td X : ℕ) :
    (rotNum c tn td X).2 = td * td * (X * X) + tn * tn :=
  rfl

/-- The denominator of the numeric rotation is positive. -/
theorem rotNum_snd_pos (c : FrameIndex ι) (tn : ℕ) {td X : ℕ} (htd : 0 < td) (hX : 0 < X) :
    0 < (rotNum c tn td X).2 := by
  rw [rotNum_snd]
  positivity

/-- The numeric rotation writes the rotation with the parameter `tn / (td * X)`. -/
theorem val_rotNum_of_pos (c : FrameIndex ι) (tn : ℕ) {td X : ℕ} (htd : 0 < td) (hX : 0 < X) :
    (rotNum c tn td X).val = rot c ((tn : ℝ) / ((td : ℝ) * X)) := by
  have htd' : (0 : ℝ) < td := Nat.cast_pos.2 htd
  have hX' : (0 : ℝ) < X := Nat.cast_pos.2 hX
  have hE : (0 : ℝ) < (td : ℝ) * td * (X * X) + tn * tn := by positivity
  have hEc : ((td : ℂ) * td * (X * X) + tn * tn) ≠ 0 := by
    have : ((td : ℂ) * td * (X * X) + tn * tn) = (((td : ℝ) * td * (X * X) + tn * tn : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this]
    exact Complex.ofReal_ne_zero.2 hE.ne'
  set t : ℝ := (tn : ℝ) / ((td : ℝ) * X) with ht
  have hα : -(2 * t ^ 2) / (1 + t ^ 2) =
      -(2 * ((tn : ℝ) * tn)) / ((td : ℝ) * td * (X * X) + tn * tn) := by
    rw [ht]
    field_simp
  have hβ : 2 * t / (1 + t ^ 2) =
      2 * ((tn : ℝ) * td * X) / ((td : ℝ) * td * (X * X) + tn * tn) := by
    rw [ht]
    field_simp
  ext i k
  rw [NumMat.val_apply, rot_eq_one_add, hα, hβ, Matrix.add_apply,
    c.incl_mul_mul_transpose_apply, Matrix.one_apply]
  simp only [rotNum, NatGauss.val_add', NatGauss.val_sum, Nat.cast_add, Nat.cast_mul]
  rw [add_div]
  congr 1
  · by_cases h : i = k <;> simp [h, NatGauss.val_ofNat, NatGauss.val_zero, hEc]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h1 h2
    · subst h2
      simp only [NatGauss.val_add', NatGauss.val_neg, NatGauss.val_ofNat, NatGauss.val_mul,
        c.val_modelNum, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp only [NatGauss.val_add', NatGauss.val_zero, NatGauss.val_ofNat, NatGauss.val_mul,
        c.val_modelNum, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h2, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [NatGauss.val_zero]

/-- The numeric rotation at `X = 2 ^ j` writes the rotation with the parameter
`(tn / td) * (1 / 2) ^ j`. -/
theorem val_rotNum (c : FrameIndex ι) (tn : ℕ) {td : ℕ} (htd : 0 < td) (j : ℕ) :
    (rotNum c tn td (2 ^ j)).val = rot c ((tn : ℝ) / td * (1 / 2) ^ j) := by
  rw [val_rotNum_of_pos c tn htd (Nat.pos_of_ne_zero (pow_ne_zero j two_ne_zero))]
  congr 1
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]

/-- The numeric rotation built from the numerator and the denominator of a nonnegative rational
number `t` writes, at `X = 2 ^ j`, the rotation with the parameter `t * (1 / 2) ^ j`. -/
theorem val_rotNum_rat (c : FrameIndex ι) {t : ℚ} (ht : 0 ≤ t) (j : ℕ) :
    (rotNum c t.num.toNat t.den (2 ^ j)).val = rot c ((t : ℝ) * (1 / 2) ^ j) := by
  rw [val_rotNum c _ t.den_pos j]
  congr 2
  have h1 : ((t.num.toNat : ℤ) : ℝ) = (t.num : ℝ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 ht)]
  rw [← Int.cast_natCast (R := ℝ), h1, Rat.cast_def]

/-- The numeric rotations at the powers of two, with the exponent written in unary, are computed
in polynomial time. -/
theorem polyTime_rotNum [Fintype ι] (c : FrameIndex ι) (tn td : ℕ) :
    PolyTime fun l : List Unit => rotNum c tn td (2 ^ l.length) := by
  have hadd : ∀ {β : Type} [PCode β] {f g : β → NatGauss}, PolyTime f → PolyTime g →
      PolyTime fun x => f x + g x :=
    fun hf hg => (hf.natGaussAdd hg).congr fun _ => rfl
  have hpow : PolyTime fun l : List Unit => 2 ^ l.length := polyTime_two_pow
  have hm : ∀ a b : Fin 2, PolyTime fun l : List Unit =>
      (if a = b then (NatGauss.ofNat (2 * (tn * tn))).neg else 0) +
        (NatGauss.ofNat (2 * (tn * td * 2 ^ l.length))).mul (c.modelNum a b) := by
    intro a b
    refine hadd (polyTime_const _) ?_
    fun_prop
  refine PolyTime.prodMk (PolyTime.pi fun i => PolyTime.pi fun k => ?_) (by fun_prop)
  refine hadd ?_ ?_
  · by_cases h : i = k
    · simp only [h, if_true]
      fun_prop
    · simp only [h, if_false]
      exact polyTime_const _
  · refine PolyTime.finsetSum_of_add (hadd PolyTime.fst' PolyTime.snd') _ fun a _ =>
      PolyTime.finsetSum_of_add (hadd PolyTime.fst' PolyTime.snd') _ fun b _ => ?_
    by_cases h : i = ![c.1.1.1, c.1.1.2] a ∧ k = ![c.1.1.1, c.1.1.2] b
    · simp only [if_pos h]
      exact hm a b
    · simp only [if_neg h]
      exact polyTime_const _

end UnitaryApprox
