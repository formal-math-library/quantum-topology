/-
Contraction tensors of fibre integrals along a reduction.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ActionMatrix

/-!
# Contraction tensors

The Wick contraction of a Gaussian average along a reduction is a second derivative along residual
coordinates with the tensor `c = Eᵀ q⁻¹ E`.  It satisfies `P A c + c A P = P - Mᵀ P' M` and is
orthogonal to the image.  The difference of two such tensors is the image of the tensor
`k = c₀ P (c₁ - c₀)` under the same operation with the odd sign.

## Main definitions

* `QuantisationTheory.BVBFV.IsHomotopyTensor`: these two equations.
* `QuantisationTheory.BVBFV.contractionTensor`: `Eᵀ q⁻¹ E`.

## Main results

* `QuantisationTheory.BVBFV.isHomotopyTensor_contractionTensor`: it is one.
* `QuantisationTheory.BVBFV.IsHomotopyTensor.sub_eq`: differences are exact.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × W.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- The tensor `c` contracts the complement of the image of the reduction `M`: it has degree zero,
is orthogonal to the image and is a homotopy between the pairing and that of the image. -/
structure IsHomotopyTensor (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) : Prop where
  /-- The tensor has degree zero. -/
  homogeneous : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0
  /-- The homotopy equation. -/
  homotopy : pairingMatrix (ι := ι) n W.deg * actionMatrix W ι * c +
      c * actionMatrix W ι * pairingMatrix (ι := ι) n W.deg =
    pairingMatrix (ι := ι) n W.deg - Matrix.transpose (reductionMatrix W W' ι M) *
      pairingMatrix (ι := ι) n W'.deg * reductionMatrix W W' ι M
  /-- The tensor is orthogonal to the image. -/
  image : reductionMatrix W W' ι M * pairingMatrix (ι := ι) n W.deg * c = 0

/-- The tensor of the contraction with `q⁻¹` along lines. -/
def contractionTensor (e : Fin m → Bool × ι × W.Res → ℝ) (q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  (Matrix.of e)ᵀ * q⁻¹ * Matrix.of e

theorem of_mul_actionMatrix_mul_transpose (a b : Fin m → Bool × ι × W.Res → ℝ) :
    Matrix.of a * actionMatrix W ι * (Matrix.of b)ᵀ =
      Matrix.of fun r s => actionValue W (a r) (b s) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, actionMatrix, actionValue,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

omit [Fintype ι] in
theorem contractionTensor_apply (y z : Bool × ι × W.Res) :
    contractionTensor e q y z = ∑ r, ∑ s, q⁻¹ r s * (e r y * e s z) := by
  simp only [contractionTensor, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

variable (hM : IsResidualReduction W W' M)
  (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
  (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
    (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
  (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
    coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
  (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
    coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
  (hdet : q.det ≠ 0) (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
  (hact : ∀ r s, actionValue W (e r) (e s) = q r s)

omit [Fintype ι] in
include hdeg hdet hq in
theorem contractionTensor_eq_zero (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0) :
    contractionTensor e q y z = 0 := by
  rw [contractionTensor_apply]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  by_cases hy : coordinateDegree W.deg y = de r
  swap; · simp [(hdeg r y).1 hy]
  by_cases hz : coordinateDegree W.deg z = de s
  swap; · simp [(hdeg s z).1 hz]
  have hinv : q⁻¹ r s = 0 := by
    by_contra hne
    refine h ?_
    rw [hy, hz]
    exact degree_add_eq_zero_of_inv_ne_zero hdet
      (fun a b hab => by_contra fun h' => hab (hq a b h')) hne
  rw [hinv, zero_mul]

include hM σ hdeg horth hdual hdet hq hact in
/-- **The tensor of a fibre integral is a homotopy of the complement.** -/
theorem isHomotopyTensor_contractionTensor :
    IsHomotopyTensor W W' M (contractionTensor e q) := by
  obtain ⟨f', hdeg', hP⟩ := exists_pairingMatrix_frame hM σ hdeg horth hdual
  set Mm := reductionMatrix W W' ι M
  set E := Matrix.of e
  set F := Matrix.of f'
  set A := actionMatrix W ι
  set S := parityMatrix W ι
  set Q := pairingMatrix n W.deg (ι := ι)
  set Q' := pairingMatrix n W'.deg (ι := ι)
  let Se : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun r => (((de r).negOnePow : ℤ) : ℝ)
  have hPQ : Q = Mmᵀ * Q' * Mm + Eᵀ * F + Fᵀ * E := by
    refine hP.trans ?_
    ext y z
    simp [frameRows, frameGram, Matrix.mul_apply, Fintype.sum_sum_type, Mm, E, F, Q',
      reductionMatrix, mul_ite, Finset.sum_ite_eq']
    ring
  have hMPE : Mm * Q * Eᵀ = 0 := by
    ext x r
    have h : (Mm * Q * Eᵀ) x r =
        coordinatePairing n W.deg (componentMatrix ι M x) (e r) := by
      rw [← pairingMatrix_apply_pairing]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Mm, E, Q,
        reductionMatrix, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    rw [h, coordinatePairing_comm, (horth r x).1, Matrix.zero_apply]
  have hq₁ : E * A * Eᵀ = q := by
    rw [of_mul_actionMatrix_mul_transpose]
    exact Matrix.ext hact
  have hAt : Aᵀ = A * S := actionMatrix_transpose.trans parityMatrix_mul_actionMatrix
  have hES : E * S = Se * E := by
    ext r y
    simp only [E, S, Se, parityMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases hy : coordinateDegree W.deg y = de r
    · rw [hy, mul_comm]
    · simp [(hdeg r y).1 hy]
  have hqt : qᵀ = Se * q := by
    rw [← hq₁]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hAt]
    rw [← Matrix.mul_assoc A S, show A * S = S * A from parityMatrix_mul_actionMatrix.symm]
    simp only [← Matrix.mul_assoc, ← hES]
  set c := contractionTensor e q
  have hct : cᵀ = c * S := by
    have hSe : Se⁻¹ = Se := Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun r => by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]))
    show ((Matrix.of e)ᵀ * q⁻¹ * Matrix.of e)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      hqt, Matrix.mul_inv_rev, hSe, c, contractionTensor]
    simp only [Matrix.mul_assoc]
    rw [show Matrix.of e * S = Se * Matrix.of e from hES]
  have hMAE : Mm * A * Eᵀ = 0 := by
    have h : Mm * A * Eᵀ = Mm * (A * Q) * (Q * Eᵀ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, pairingMatrix_mul_self, Matrix.one_mul]
    rw [h, reductionMatrix_mul_action hM, Matrix.mul_assoc (actionMatrix W' ι * Q'),
      show Mm * (Q * Eᵀ) = 0 by rw [← Matrix.mul_assoc, hMPE], Matrix.mul_zero]
  have hEAM : E * A * Mmᵀ = 0 := by
    have h := congrArg Matrix.transpose hMAE
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hAt,
      ← Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc (E * A) S, show S * Mmᵀ = Mmᵀ * parityMatrix W' ι by
      have h2 := congrArg Matrix.transpose (reductionMatrix_mul_parityMatrix (ι := ι) hM)
      simpa only [Matrix.transpose_mul, parityMatrix_transpose] using h2,
      ← Matrix.mul_assoc] at h
    have h2 := congrArg (fun X => X * parityMatrix W' ι) h
    simpa only [Matrix.mul_assoc, parityMatrix_mul_self, Matrix.mul_one, Matrix.zero_mul] using h2
  set R := E * A * Fᵀ
  have hEAQ : E * A * Q = q * F + R * E := by
    rw [hPQ, Matrix.mul_add, Matrix.mul_add, show E * A * (Mmᵀ * Q' * Mm) = 0 by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEAM, Matrix.zero_mul, Matrix.zero_mul],
      zero_add]
    simp only [← Matrix.mul_assoc, hq₁]
    rfl
  have hqi : q⁻¹ * q = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)
  have hcAQ : c * A * Q = Eᵀ * F + Eᵀ * (q⁻¹ * R) * E := by
    calc c * A * Q = Eᵀ * q⁻¹ * (E * A * Q) := by
          simp only [c, contractionTensor, E, Matrix.mul_assoc]
      _ = Eᵀ * (q⁻¹ * q) * F + Eᵀ * (q⁻¹ * R) * E := by
          rw [hEAQ, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hqi, Matrix.mul_one]
  have hQAc : Q * A * c = (c * A * Q)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, pairingMatrix_transpose, hAt, hct]
    have hSc : c * S = S * c := by
      have h0 :=
        parityMatrix_mul_of_degree (B := c) (d := 0) (contractionTensor_eq_zero hdeg hdet hq)
      rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at h0
      exact h0.symm
    rw [hSc, Matrix.mul_assoc A S, ← Matrix.mul_assoc S S, parityMatrix_mul_self, Matrix.one_mul,
      Matrix.mul_assoc]
  have hskew : q * Rᵀ + R * qᵀ = 0 := by
    have h : E * (A * Q * A) * (S * Eᵀ) = 0 := by
      rw [actionMatrix_mul_pairing_mul_self, Matrix.mul_zero, Matrix.zero_mul]
    have h' : E * A * Q * (Aᵀ * Eᵀ) = 0 := by
      rw [hAt]
      simpa only [Matrix.mul_assoc] using h
    rw [hEAQ, Matrix.add_mul] at h'
    rw [← hq₁] at h' ⊢
    simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h' ⊢
    exact h'
  have hcancel : q⁻¹ * R + (q⁻¹ * R)ᵀ = 0 := by
    have h := congrArg (fun X => q⁻¹ * X * (q⁻¹)ᵀ) hskew
    have hqit : qᵀ * (q⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hqi, Matrix.transpose_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
    simp only [← Matrix.mul_assoc, hqi, Matrix.one_mul] at h
    rw [Matrix.mul_assoc (q⁻¹ * R), hqit, Matrix.mul_one] at h
    rw [Matrix.transpose_mul, add_comm, h]
  refine ⟨contractionTensor_eq_zero hdeg hdet hq, ?_, ?_⟩
  · show Q * A * c + c * A * Q = Q - Mmᵀ * Q' * Mm
    rw [hQAc, hcAQ, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      show Fᵀ * E + Eᵀ * ((q⁻¹ * R)ᵀ * E) + (Eᵀ * F + Eᵀ * (q⁻¹ * R) * E) =
        Eᵀ * F + Fᵀ * E + Eᵀ * (q⁻¹ * R + (q⁻¹ * R)ᵀ) * E by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel,
      hcancel, Matrix.mul_zero, Matrix.zero_mul, add_zero, hPQ]
    abel
  · show Mm * Q * c = 0
    simp only [c, contractionTensor, ← Matrix.mul_assoc, show Mm * Q * (Matrix.of e)ᵀ = 0 from hMPE,
      Matrix.zero_mul]

/-- **Two homotopies differ by the image of a tensor of degree one.** -/
theorem IsHomotopyTensor.sub_eq {c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁) :
    pairingMatrix n W.deg * actionMatrix W ι * (c₀ * pairingMatrix n W.deg * (c₁ - c₀)) -
      c₀ * pairingMatrix n W.deg * (c₁ - c₀) * actionMatrix W ι * pairingMatrix n W.deg =
    c₁ - c₀ := by
  set Q := pairingMatrix n W.deg (ι := ι)
  set A := actionMatrix W ι
  set b := c₁ - c₀
  have hb : b * A * Q = -(Q * A * b) := by
    refine eq_neg_of_add_eq_zero_right ?_
    simp only [b, Matrix.mul_sub, Matrix.sub_mul]
    rw [show Q * A * c₁ - Q * A * c₀ + (c₁ * A * Q - c₀ * A * Q) =
      (Q * A * c₁ + c₁ * A * Q) - (Q * A * c₀ + c₀ * A * Q) by abel, h₁.homotopy, h₀.homotopy,
      sub_self]
  have hi : reductionMatrix W W' ι M * Q * b = 0 := by
    show reductionMatrix W W' ι M * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀) = 0
    rw [Matrix.mul_sub, h₀.image, h₁.image, sub_zero]
  have h2 : c₀ * Q * b * A * Q = -(c₀ * A * b) := by
    simp only [Matrix.mul_assoc] at hb ⊢
    rw [hb, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc Q Q, pairingMatrix_mul_self,
      Matrix.one_mul]
  rw [h2, sub_neg_eq_add,
    show Q * A * (c₀ * Q * b) + c₀ * A * b = (Q * A * c₀ + c₀ * A * Q) * (Q * b) by
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q b, pairingMatrix_mul_self, Matrix.one_mul],
    h₀.homotopy, Matrix.sub_mul, ← Matrix.mul_assoc Q Q b, pairingMatrix_mul_self, Matrix.one_mul,
    Matrix.mul_assoc _ (reductionMatrix W W' ι M),
    show reductionMatrix W W' ι M * (Q * b) = 0 by rw [← Matrix.mul_assoc]; exact hi,
    Matrix.mul_zero, sub_zero]

end QuantisationTheory.BVBFV
