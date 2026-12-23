/-
Openness of the commutator map of unitary matrices near a diagonal and a shift.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.UnitaryDense
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The commutator map is open at a diagonal and a shift

In the Cayley charts the map `(a, b, s) ↦ e s [X a, Y b]` with `X` diagonal with distinct entries
and `Y` a cyclic shift has a surjective differential onto the skew-Hermitian matrices at the
origin, so near `(X, Y)` the commutator is an open map of unitary pairs into `SU(n)`.

## Main results

* `LowDimensionalTopology.SUnKernel.commutator_diagonal_shift`: the value at the centre.
* `LowDimensionalTopology.SUnKernel.exists_isOpen_commutator`: the openness.
-/

open Matrix Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LowDimensionalTopology.SUnKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The commutator of a pair, inverses read as adjoints. -/
def unitaryComm (A B : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  A * B * star A * star B

/-- The Cayley transform. -/
def cayT (Z : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (1 + Z) * Ring.inverse (1 - Z)

/-- The inverse of the Cayley transform. -/
def icayT (W : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (W - 1) * Ring.inverse (W + 1)

/-- For a skew-Hermitian matrix `1 - Z` is invertible. -/
theorem isUnit_one_sub {Z : Matrix κ κ ℂ} (hZ : star Z = -Z) : IsUnit (1 - Z) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_one_sub_ne_zero hZ))

/-- The Cayley transform of a skew-Hermitian matrix is unitary. -/
theorem cayT_mem_unitaryGroup {Z : Matrix κ κ ℂ} (hZ : star Z = -Z) :
    cayT Z ∈ unitaryGroup κ ℂ := by
  have h := cayley_mem_unitaryGroup (one_mem (unitaryGroup κ ℂ)) hZ
  rw [cayley, one_mul, ← Matrix.mul_smul, ← Ring.inverse_eq_inv', ← Matrix.inv_def,
    Matrix.nonsing_inv_eq_ringInverse] at h
  exact h

/-- Twice a unit. -/
def twoMul (u : (Matrix κ κ ℂ)ˣ) : (Matrix κ κ ℂ)ˣ :=
  ⟨(2 : ℂ) • ↑u, (1 / 2 : ℂ) • ↑u⁻¹, by rw [smul_mul_smul_comm]; norm_num,
    by rw [smul_mul_smul_comm]; norm_num⟩

/-- The transform after the inverse transform. -/
theorem cayT_icayT {W : Matrix κ κ ℂ} (hW : IsUnit (W + 1)) : cayT (icayT W) = W := by
  obtain ⟨u, hu⟩ := hW
  rw [icayT, cayT, ← hu, Ring.inverse_unit]
  set q : Matrix κ κ ℂ := ↑u⁻¹
  have hq : W * q = 1 - q := by
    rw [← u.mul_inv, hu, add_mul, one_mul, add_sub_cancel_right]
  have h2 : 1 - (W - 1) * q = ↑(twoMul u⁻¹) := by
    show _ = (2 : ℂ) • q
    rw [sub_mul, one_mul, hq, two_smul]
    abel
  have h3 : 1 + (W - 1) * q = (2 : ℂ) • (W * q) := by
    rw [sub_mul, one_mul, hq, two_smul]
    abel
  rw [h2, h3, Ring.inverse_unit]
  show (2 : ℂ) • (W * q) * ((1 / 2 : ℂ) • ↑u⁻¹⁻¹) = W
  rw [smul_mul_smul_comm, inv_inv, mul_assoc, u.inv_mul, mul_one]
  norm_num

/-- The inverse transform of a unitary matrix is skew-Hermitian. -/
theorem star_icayT {W : Matrix κ κ ℂ} (hW : W ∈ unitaryGroup κ ℂ) (h1 : IsUnit (W + 1)) :
    star (icayT W) = -icayT W := by
  have h2 : IsUnit (star W + 1) := by simpa using h1.star
  obtain ⟨u, hu⟩ := h1
  have hs : star W * W = 1 := (mem_unitaryGroup_iff').1 hW
  have key : (star W + 1) * -icayT W = star W - 1 := by
    rw [icayT, ← hu, Ring.inverse_unit, ← neg_mul, ← mul_assoc]
    refine (Units.mul_inv_eq_iff_eq_mul u).2 ?_
    rw [hu]
    simp only [add_mul, sub_mul, mul_add, mul_neg, mul_sub, one_mul, mul_one, hs]
    abel
  have h3 : star (icayT W) = Ring.inverse (star W + 1) * (star W - 1) := by
    rw [icayT, star_mul, ← Ring.inverse_star]
    simp
  rw [h3, ← key, ← mul_assoc, Ring.inverse_mul_cancel _ h2, one_mul]

variable (κ) in
/-- The skew-Hermitian matrices. -/
abbrev Skew : Type _ := skewAdjoint.submodule ℝ (Matrix κ κ ℂ)

/-- The skew-Hermitian part, as a continuous linear map. -/
def skewPart : Matrix κ κ ℂ →L[ℝ] Skew κ :=
  LinearMap.toContinuousLinearMap
    ((skewAdjointPart ℝ : Matrix κ κ ℂ →ₗ[ℝ] skewAdjoint (Matrix κ κ ℂ)) :
      Matrix κ κ ℂ →ₗ[ℝ] Skew κ)

omit [DecidableEq κ] in
/-- The skew-Hermitian part of a skew-Hermitian matrix. -/
theorem coe_skewPart_of_skew {Z : Matrix κ κ ℂ} (hZ : star Z = -Z) :
    (skewPart Z : Matrix κ κ ℂ) = Z := by
  show (skewAdjointPart ℝ Z : Matrix κ κ ℂ) = Z
  rw [skewAdjointPart_apply_coe, hZ, sub_neg_eq_add, ← two_smul ℝ Z, smul_smul]
  norm_num

omit [Fintype κ] [DecidableEq κ] in
/-- A member of the skew-Hermitian matrices. -/
theorem star_coe_skew (Z : Skew κ) : star (Z : Matrix κ κ ℂ) = -Z := Z.2

/-- The derivative of the transform at the origin is twice the identity. -/
theorem hasStrictFDerivAt_cayT :
    HasStrictFDerivAt cayT ((2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)) 0 := by
  have h1 : HasStrictFDerivAt (fun Z : Matrix κ κ ℂ => 1 - Z)
      (-ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)) 0 := (hasStrictFDerivAt_id 0).const_sub 1
  have h2 := (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix κ κ ℂ)ˣ))
  have h3 : HasStrictFDerivAt (fun Z : Matrix κ κ ℂ => Ring.inverse (1 - Z))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix κ κ ℂ) ↑(1 : (Matrix κ κ ℂ)ˣ)⁻¹
        ↑(1 : (Matrix κ κ ℂ)ˣ)⁻¹).comp (-ContinuousLinearMap.id ℝ (Matrix κ κ ℂ))) 0 :=
    HasStrictFDerivAt.comp 0 (by simpa using h2) h1
  refine (((hasStrictFDerivAt_id (0 : Matrix κ κ ℂ)).const_add 1).mul' h3).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun Z => ?_
  simp [two_smul]

/-- The derivative of the inverse transform at the identity is half the identity. -/
theorem hasStrictFDerivAt_icayT :
    HasStrictFDerivAt icayT ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)) 1 := by
  let v : (Matrix κ κ ℂ)ˣ :=
    ⟨(2 : ℂ) • 1, (1 / 2 : ℂ) • 1, by rw [smul_mul_smul_comm]; norm_num,
      by rw [smul_mul_smul_comm]; norm_num⟩
  have hv : (1 : Matrix κ κ ℂ) + 1 = ↑v := (two_smul ℂ (1 : Matrix κ κ ℂ)).symm
  have h2 := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) v
  rw [← hv] at h2
  have h3 : HasStrictFDerivAt (fun W : Matrix κ κ ℂ => Ring.inverse (W + 1)) _ 1 :=
    HasStrictFDerivAt.comp 1 h2 ((hasStrictFDerivAt_id (1 : Matrix κ κ ℂ)).add_const 1)
  refine (((hasStrictFDerivAt_id (1 : Matrix κ κ ℂ)).sub_const 1).mul' h3).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun Z => ?_
  change (1 - 1) * _ + Z * Ring.inverse (1 + 1) = (1 / 2 : ℝ) • Z
  rw [hv, Ring.inverse_unit, sub_self, zero_mul, zero_add]
  simp [v, ← Complex.coe_smul]

/-- The parameters of the chart of the commutator. -/
abbrev CommParam (κ : Type*) [Fintype κ] [DecidableEq κ] : Type _ := Skew κ × Skew κ × ℝ

/-- The scalar factor. -/
def scalarPart (s : ℝ) : Matrix κ κ ℂ :=
  cayT ((s * Complex.I) • (1 : Matrix κ κ ℂ))

/-- The map of the parameters into unitary matrices. -/
def commMap (X Y : Matrix κ κ ℂ) (z : CommParam κ) : Matrix κ κ ℂ :=
  scalarPart z.2.2 * unitaryComm (X * cayT (z.1 : Matrix κ κ ℂ)) (Y * cayT (z.2.1 : Matrix κ κ ℂ))

/-- The map of the parameters in the chart at the value at the origin. -/
def commChart (X Y : Matrix κ κ ℂ) (z : CommParam κ) : Skew κ :=
  skewPart (icayT (star (unitaryComm X Y) * commMap X Y z))

/-- The differential of the chart. -/
theorem hasStrictFDerivAt_commChart {X Y : Matrix κ κ ℂ} (hX : X ∈ unitaryGroup κ ℂ)
    (hY : Y ∈ unitaryGroup κ ℂ) :
    ∃ L : CommParam κ →L[ℝ] Skew κ, HasStrictFDerivAt (commChart X Y) L 0 ∧
      ∀ z : CommParam κ, L z = skewPart ((z.2.2 * Complex.I) • (1 : Matrix κ κ ℂ) +
        star (unitaryComm X Y) *
          (X * (z.1 : Matrix κ κ ℂ) * Y * star X * star Y +
            X * Y * (z.2.1 : Matrix κ κ ℂ) * star X * star Y -
            X * Y * (z.1 : Matrix κ κ ℂ) * star X * star Y -
            X * Y * star X * (z.2.1 : Matrix κ κ ℂ) * star Y)) := by
  let pa : CommParam κ →L[ℝ] Matrix κ κ ℂ :=
    (skewAdjoint.submodule ℝ (Matrix κ κ ℂ)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let pb : CommParam κ →L[ℝ] Matrix κ κ ℂ :=
    (skewAdjoint.submodule ℝ (Matrix κ κ ℂ)).subtypeL.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let ps : CommParam κ →L[ℝ] Matrix κ κ ℂ :=
    LinearMap.toContinuousLinearMap
      ((((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Complex.I • (1 : Matrix κ κ ℂ)))).comp
        ((LinearMap.snd ℝ (Skew κ) ℝ).comp (LinearMap.snd ℝ (Skew κ) (Skew κ × ℝ))))
  have hps : ∀ z : CommParam κ, ps z = (z.2.2 * Complex.I) • (1 : Matrix κ κ ℂ) := fun z => by
    simp [ps, ← Complex.coe_smul, smul_smul]
  have hs : HasStrictFDerivAt (fun z : CommParam κ => scalarPart (κ := κ) z.2.2)
      (((2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)).comp ps) 0 := by
    rw [show (fun z : CommParam κ => scalarPart (κ := κ) z.2.2) = cayT ∘ ps from
      funext fun z => by simp [scalarPart, hps]]
    exact HasStrictFDerivAt.comp 0 (by simpa using hasStrictFDerivAt_cayT) ps.hasStrictFDerivAt
  have hcA : ∀ p : CommParam κ →L[ℝ] Matrix κ κ ℂ, HasStrictFDerivAt (fun z => cayT (p z))
      (((2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)).comp p) 0 := fun p =>
    HasStrictFDerivAt.comp 0 (by simpa using hasStrictFDerivAt_cayT) p.hasStrictFDerivAt
  have hA := (hcA pa).const_mul X
  have hB := (hcA pb).const_mul Y
  have hcomm := ((hA.mul' hB).mul' hA.star).mul' hB.star
  have hall := (hs.mul' hcomm).const_mul (star (unitaryComm X Y))
  have h0 : star (unitaryComm X Y) * (scalarPart (κ := κ) (0 : CommParam κ).2.2 *
      (X * cayT (pa 0) * (Y * cayT (pb 0)) * star (X * cayT (pa 0)) * star (Y * cayT (pb 0)))) =
      1 := by
    have hW : unitaryComm X Y ∈ unitaryGroup κ ℂ :=
      mul_mem (mul_mem (mul_mem hX hY) (Unitary.star_mem hX)) (Unitary.star_mem hY)
    have := (mem_unitaryGroup_iff').1 hW
    simpa [scalarPart, cayT, unitaryComm] using this
  have hi := HasStrictFDerivAt.comp (0 : CommParam κ)
    (g := fun W => icayT W) (h0.symm ▸ hasStrictFDerivAt_icayT) hall
  refine ⟨_, HasStrictFDerivAt.comp (g := skewPart) (0 : CommParam κ) skewPart.hasStrictFDerivAt hi,
    fun z => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  have hW := (mem_unitaryGroup_iff').1
    (mul_mem (mul_mem (mul_mem hX hY) (Unitary.star_mem hX)) (Unitary.star_mem hY))
  simp [hps, pa, pb, cayT, scalarPart, unitaryComm, mul_add, add_mul, smul_add,
    ← mul_assoc, sub_eq_add_neg, star_coe_skew]
  rw [show Y * X * star Y * star X * X * Y * star X * star Y = 1 by
    simpa [← mul_assoc] using hW]
  abel

/-- The shift. -/
def shiftMatrix (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ :=
  Equiv.Perm.permMatrix ℂ (finRotate (l + 1)).symm

/-- The shift is unitary. -/
theorem shiftMatrix_mem_unitaryGroup (l : ℕ) :
    shiftMatrix l ∈ unitaryGroup (Fin (l + 1)) ℂ := by
  rw [mem_unitaryGroup_iff, shiftMatrix, star_eq_conjTranspose, conjTranspose_permMatrix,
    ← permMatrix_mul]
  simp

/-- Conjugating a diagonal matrix by the shift rotates it. -/
theorem star_shift_mul_diagonal_mul {l : ℕ} (f : Fin (l + 1) → ℂ) :
    star (shiftMatrix l) * diagonal f * shiftMatrix l =
      diagonal fun i => f (finRotate (l + 1) i) := by
  rw [shiftMatrix, star_eq_conjTranspose, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [diagonal_apply, Equiv.Perm.inv_def]

/-- The commutator of a diagonal matrix and the shift. -/
theorem commutator_diagonal_shift {l : ℕ} (x : Fin (l + 1) → ℂ) :
    unitaryComm (diagonal x) (shiftMatrix l) =
      diagonal fun i => x i * (starRingEnd ℂ) (x ((finRotate (l + 1)).symm i)) := by
  rw [unitaryComm, star_eq_conjTranspose, diagonal_conjTranspose, mul_assoc, mul_assoc,
    shiftMatrix, star_eq_conjTranspose, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [diagonal_apply, Equiv.Perm.inv_def]
  split_ifs with h <;> simp [h]

/-- The differential of the chart at a diagonal matrix with distinct entries and the shift is
onto. -/
theorem exists_preimage_skew {l : ℕ} {x : Fin (l + 1) → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (hinj : Function.Injective x) (M : Skew (Fin (l + 1))) :
    ∃ z : CommParam (Fin (l + 1)),
      skewPart ((z.2.2 * Complex.I) • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) +
        star (unitaryComm (diagonal x) (shiftMatrix l)) *
          (diagonal x * (z.1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) * shiftMatrix l *
            star (diagonal x) *
              star (shiftMatrix l) +
            diagonal x * shiftMatrix l * (z.2.1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) *
              star (diagonal x) *
              star (shiftMatrix l) -
            diagonal x * shiftMatrix l * (z.1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) *
              star (diagonal x) *
              star (shiftMatrix l) -
            diagonal x * shiftMatrix l * star (diagonal x) *
              (z.2.1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) *
              star (shiftMatrix l))) =
        M := by
  set Y := shiftMatrix l
  set X := diagonal x
  have hxx : ∀ i, (starRingEnd ℂ) (x i) * x i = 1 := fun i => by
    rw [Complex.conj_mul', hx]; simp
  have hY := shiftMatrix_mem_unitaryGroup l
  have hX : X ∈ unitaryGroup (Fin (l + 1)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    simp [← starRingEnd_apply, hxx]
  set N := star Y * (M : Matrix _ _ ℂ) * Y
  have hN : star N = -N := by
    simp [N, star_coe_skew, mul_assoc]
  have hNd : ∀ i, (starRingEnd ℂ) (N i i) = -N i i := fun i => congrFun (congrFun hN i) i
  set s : ℝ := (∑ i, (N i i).im) / (l + 1)
  set m : Fin (l + 1) → ℝ := fun i => (N i i).im - s
  have hm : ∑ i, m i = 0 := by
    simp only [m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, s]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity), sub_self]
  set α : Fin (l + 1) → ℝ := fun i => ∑ j ∈ Finset.Iio i, m j
  have hα : ∀ i, α (finRotate (l + 1) i) - α i = m i := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [finRotate_last]
      have : Finset.univ = insert (Fin.last l) (Finset.Iio (Fin.last l)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff];
          exact (Fin.le_last j).eq_or_lt
      rw [this, Finset.sum_insert (by simp)] at hm
      simp only [α]
      rw [show Finset.Iio (0 : Fin (l + 1)) = ∅ by ext; simp]
      simp only [Finset.sum_empty]
      linarith
    | cast i =>
      have : finRotate (l + 1) i.castSucc = i.succ := by
        rw [finRotate_apply, Fin.coeSucc_eq_succ]
      simp only [α, this]
      rw [show Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) by
        ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
          Fin.val_castSucc]; omega,
        Finset.sum_insert (by simp)]
      ring
  set a : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ := diagonal fun i => (α i : ℂ) * Complex.I
  set b : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ := Matrix.of fun i j =>
    if i = j then 0 else N i j / (x i * (starRingEnd ℂ) (x j) - 1)
  have ha : star a = -a := by
    simp [a, star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
  have hden : ∀ i j, i ≠ j → x i * (starRingEnd ℂ) (x j) - 1 ≠ 0 := fun i j hij e => by
    refine hij (hinj ?_)
    have := congrArg (· * x j) (sub_eq_zero.1 e)
    simpa [mul_assoc, hxx] using this
  have hb : star b = -b := by
    ext i j
    simp only [b, star_apply, Matrix.of_apply, Matrix.neg_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    rw [if_neg hij.symm, if_neg hij, star_div₀, show star (N j i) = -N i j from
      congrFun (congrFun hN i) j]
    simp [neg_div, mul_comm]
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩, s), ?_⟩
  have hXX : X * star X = 1 := (mem_unitaryGroup_iff).1 hX
  have hXX' : star X * X = 1 := (mem_unitaryGroup_iff').1 hX
  have hYY : Y * star Y = 1 := (mem_unitaryGroup_iff).1 hY
  have hYY' : star Y * Y = 1 := (mem_unitaryGroup_iff').1 hY
  have hkey : X * (star Y * a * Y - a) * star X + (X * b * star X - b) =
      N - ((s : ℂ) * Complex.I) • 1 := by
    rw [show star Y * a * Y = _ from star_shift_mul_diagonal_mul _]
    ext i j
    simp only [X, star_eq_conjTranspose, diagonal_conjTranspose, Matrix.add_apply,
      Matrix.sub_apply, mul_diagonal, diagonal_mul, b, a, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · have := hα i
      simp only [diagonal_apply_eq, if_true, Pi.star_apply, RCLike.star_def, one_apply_eq,
        mul_zero, zero_mul, sub_self, add_zero]
      have hI : N i i = ((N i i).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
        have := congrArg Complex.re (hNd i)
        simp at this
        linarith
      rw [show x i * ((α (finRotate (l + 1) i) : ℂ) * Complex.I - (α i : ℂ) * Complex.I) *
        (starRingEnd ℂ) (x i) = ((α (finRotate (l + 1) i) - α i : ℝ) : ℂ) * Complex.I *
          ((starRingEnd ℂ) (x i) * x i) by push_cast; ring, hxx, this, mul_one]
      conv_rhs => rw [hI]
      simp [m]
      ring
    · simp only [diagonal_apply_ne _ hij, if_neg hij, sub_zero, mul_zero, zero_mul, zero_add,
        Pi.star_apply, RCLike.star_def, one_apply_ne hij, mul_zero]
      field_simp [hden i j hij]
  refine Eq.trans (congrArg skewPart ?_) (Subtype.ext (coe_skewPart_of_skew (star_coe_skew M)))
  have hC : star (unitaryComm X Y) = Y * X * star Y * star X := by
    simp [unitaryComm, mul_assoc]
  rw [hC]
  have hM : (M : Matrix _ _ ℂ) = Y * N * star Y := by
    simp only [N, ← mul_assoc, hYY, one_mul]
    simp only [mul_assoc, hYY, mul_one]
  rw [hM, show N = X * (star Y * a * Y - a) * star X + (X * b * star X - b) +
    ((s : ℂ) * Complex.I) • 1 by rw [hkey]; abel]
  have e1 : ∀ Z : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ,
      star X * (X * Z) = Z := fun Z => by rw [← mul_assoc, hXX', one_mul]
  have e2 : ∀ Z : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ,
      star Y * (Y * Z) = Z := fun Z => by rw [← mul_assoc, hYY', one_mul]
  have e3 : ∀ Z : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ,
      X * (star X * Z) = Z := fun Z => by rw [← mul_assoc, hXX, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, e2, e3, Matrix.mul_smul,
    Matrix.smul_mul, one_mul, hYY]
  abel

/-- The scalar factor is a multiple of the identity. -/
theorem scalarPart_eq (s : ℝ) :
    scalarPart (κ := κ) s = ((1 + s * Complex.I) / (1 - s * Complex.I)) • (1 : Matrix κ κ ℂ) := by
  set c : ℂ := s * Complex.I
  have hc : 1 - c ≠ 0 := fun h => by simpa [c] using congrArg Complex.re h
  let u : (Matrix κ κ ℂ)ˣ :=
    ⟨(1 - c) • 1, (1 - c)⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc]; simp,
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc]; simp⟩
  rw [scalarPart, cayT, show (1 : Matrix κ κ ℂ) - c • 1 = ↑u by simp [u, sub_smul],
    Ring.inverse_unit, show (1 : Matrix κ κ ℂ) + c • 1 = (1 + c) • 1 by rw [add_smul, one_smul]]
  show (1 + c) • (1 : Matrix κ κ ℂ) * ((1 - c)⁻¹ • 1) = _
  rw [smul_mul_smul_comm, mul_one, div_eq_mul_inv]

/-- The commutator of two unitary matrices is unitary with determinant one. -/
theorem unitaryComm_mem {A B : Matrix κ κ ℂ} (hA : A ∈ unitaryGroup κ ℂ)
    (hB : B ∈ unitaryGroup κ ℂ) : unitaryComm A B ∈ specialUnitaryGroup κ ℂ := by
  refine mem_specialUnitaryGroup_iff.2
    ⟨mul_mem (mul_mem (mul_mem hA hB) (Unitary.star_mem hA)) (Unitary.star_mem hB), ?_⟩
  have h : ∀ {A : Matrix κ κ ℂ}, A ∈ unitaryGroup κ ℂ → A.det * (star A).det = 1 := fun hA => by
    rw [← det_mul, (mem_unitaryGroup_iff).1 hA, det_one]
  rw [unitaryComm, det_mul, det_mul, det_mul]
  linear_combination (B.det * (star B).det) * h hA + h hB

/-- The inverse transform is continuous where it is defined. -/
theorem continuousOn_icayT : ContinuousOn (icayT (κ := κ)) {W | IsUnit (W + 1)} := by
  intro W hW
  obtain ⟨u, hu⟩ := hW
  refine ContinuousAt.continuousWithinAt ((continuousAt_id.sub continuousAt_const).mul ?_)
  exact ContinuousAt.comp (g := Ring.inverse)
    (by rw [← hu]; exact NormedRing.inverse_continuousAt u)
    (continuousAt_id.add continuousAt_const)

/-- The set where the inverse transform is defined is open. -/
theorem isOpen_isUnit_add_one : IsOpen {W : Matrix κ κ ℂ | IsUnit (W + 1)} :=
  Units.isOpen.preimage (continuous_id.add continuous_const)

/-- The transform is continuous on skew-Hermitian matrices. -/
theorem continuous_cayT : Continuous fun Z : Skew κ => cayT (Z : Matrix κ κ ℂ) := by
  refine continuous_iff_continuousAt.2 fun Z => ?_
  obtain ⟨u, hu⟩ := isUnit_one_sub (star_coe_skew Z)
  refine (continuousAt_const.add continuous_subtype_val.continuousAt).mul ?_
  exact ContinuousAt.comp (g := Ring.inverse)
    (by rw [← hu]; exact NormedRing.inverse_continuousAt u)
    (continuousAt_const.sub continuous_subtype_val.continuousAt)

/-- The skew-Hermitian scalar matrices. -/
def skewScalar (s : ℝ) : Skew κ :=
  ⟨(s * Complex.I) • 1, show star ((s * Complex.I) • (1 : Matrix κ κ ℂ)) = _ by simp [star_smul]⟩

/-- The scalar factor is continuous. -/
theorem continuous_scalarPart : Continuous (scalarPart (κ := κ)) :=
  continuous_cayT.comp (f := skewScalar)
    (((Complex.continuous_ofReal.mul continuous_const).smul continuous_const).subtype_mk _)

/-- The map of the parameters is continuous. -/
theorem continuous_commMap (X Y : Matrix κ κ ℂ) : Continuous (commMap X Y) := by
  have h2 : Continuous fun z : CommParam κ => X * cayT (z.1 : Matrix κ κ ℂ) :=
    continuous_const.mul (continuous_cayT.comp continuous_fst)
  have h3 : Continuous fun z : CommParam κ => Y * cayT (z.2.1 : Matrix κ κ ℂ) :=
    continuous_const.mul (continuous_cayT.comp (continuous_fst.comp continuous_snd))
  exact (continuous_scalarPart.comp (continuous_snd.comp continuous_snd)).mul
    (((h2.mul h3).mul h2.star).mul h3.star)

/-- Where the differential of the chart is onto, the commutators of the unitary pairs in a small
open set are open in the special unitary group. -/
theorem exists_isOpen_unitaryComm [Nonempty κ] {X Y : Matrix κ κ ℂ} (hX : X ∈ unitaryGroup κ ℂ)
    (hY : Y ∈ unitaryGroup κ ℂ) (hsurj' : ∀ M : Skew κ, ∃ z : CommParam κ,
      skewPart ((z.2.2 * Complex.I) • (1 : Matrix κ κ ℂ) +
        star (unitaryComm X Y) *
          (X * (z.1 : Matrix κ κ ℂ) * Y * star X * star Y +
            X * Y * (z.2.1 : Matrix κ κ ℂ) * star X * star Y -
            X * Y * (z.1 : Matrix κ κ ℂ) * star X * star Y -
            X * Y * star X * (z.2.1 : Matrix κ κ ℂ) * star Y)) = M) :
    ∃ V : Set (Matrix κ κ ℂ × Matrix κ κ ℂ), IsOpen V ∧ (X, Y) ∈ V ∧
      ∀ V' ⊆ V, IsOpen V' → ∃ O : Set (Matrix κ κ ℂ), IsOpen O ∧
        ∀ W ∈ specialUnitaryGroup κ ℂ, W ∈ O ↔
          ∃ A B, (A, B) ∈ V' ∧ A ∈ unitaryGroup κ ℂ ∧ B ∈ unitaryGroup κ ℂ ∧
            unitaryComm A B = W := by
  set C₀ := unitaryComm X Y
  have hC₀ : C₀ ∈ unitaryGroup κ ℂ := (mem_specialUnitaryGroup_iff.1 (unitaryComm_mem hX hY)).1
  obtain ⟨L, hL, hLz⟩ := hasStrictFDerivAt_commChart hX hY
  have hsurj : L.range = ⊤ := LinearMap.range_eq_top.2 fun M => by
    obtain ⟨z, hz⟩ := hsurj' M
    exact ⟨z, (hLz z).trans hz⟩
  let Linv := L.nonlinearRightInverseOfSurjective hsurj
  have hpos : 0 < Linv.nnnorm := L.nonlinearRightInverseOfSurjective_nnnorm_pos hsurj
  have hc2 : 0 < Linv.nnnorm⁻¹ / 2 := half_pos (inv_pos.2 hpos)
  obtain ⟨s, hs, happ⟩ := hL.approximates_deriv_on_nhds (Or.inr hc2)
  -- the skew-Hermitian parameters are used where the chart is defined
  have hmapc := continuous_commMap X Y
  set F : Set ℂ := {c | c ^ (Fintype.card κ) = 1 ∧ c ≠ 1}
  have hF : IsClosed F :=
    ((Polynomial.finite_setOfPred_isRoot (p := (Polynomial.X : Polynomial ℂ) ^ (Fintype.card κ) - 1)
      (Polynomial.X_pow_sub_C_ne_zero Fintype.card_pos 1)).subset fun c hc => by
        simp [Polynomial.IsRoot, hc.1]).isClosed
  have hscal : Continuous fun z : CommParam κ =>
      (1 + z.2.2 * Complex.I) / (1 - z.2.2 * Complex.I) := by
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun z h => ?_
    simpa using congrArg Complex.re h
  set s₀ : Set (CommParam κ) := interior s ∩
    ({z | IsUnit (star C₀ * commMap X Y z + 1)} ∩
      {z | (1 + z.2.2 * Complex.I) / (1 - z.2.2 * Complex.I) ∉ F})
  have hs₀ : IsOpen s₀ := isOpen_interior.inter
    ((isOpen_isUnit_add_one.preimage (continuous_const.mul hmapc)).inter
      (hF.isOpen_compl.preimage hscal))
  have hzero : (0 : CommParam κ) ∈ s₀ := by
    refine ⟨mem_interior_iff_mem_nhds.2 hs, ?_, fun h => by simp [F] at h⟩
    show IsUnit _
    simp only [commMap, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, scalarPart_eq,
      Complex.ofReal_zero, zero_mul, add_zero, sub_zero, div_one, one_smul, one_mul,
      show cayT (0 : Matrix κ κ ℂ) = 1 by simp [cayT], mul_one,
      (mem_unitaryGroup_iff').1 hC₀, C₀]
    rw [← two_smul ℂ (1 : Matrix κ κ ℂ)]
    exact ⟨twoMul 1, rfl⟩
  set par : Matrix κ κ ℂ × Matrix κ κ ℂ → CommParam κ := fun p =>
    (skewPart (icayT (star X * p.1)), skewPart (icayT (star Y * p.2)), 0)
  set D : Set (Matrix κ κ ℂ × Matrix κ κ ℂ) :=
    {p | IsUnit (star X * p.1 + 1) ∧ IsUnit (star Y * p.2 + 1)}
  have hD : IsOpen D := (isOpen_isUnit_add_one.preimage (continuous_const.mul continuous_fst)).inter
    (isOpen_isUnit_add_one.preimage (continuous_const.mul continuous_snd))
  have hpar : ContinuousOn par D :=
    (skewPart.continuous.comp_continuousOn (continuousOn_icayT.comp
      (continuous_const.mul continuous_fst).continuousOn fun p hp => hp.1)).prodMk
      ((skewPart.continuous.comp_continuousOn (continuousOn_icayT.comp
        (continuous_const.mul continuous_snd).continuousOn fun p hp => hp.2)).prodMk
        continuousOn_const)
  refine ⟨D ∩ par ⁻¹' s₀, hpar.isOpen_inter_preimage hD hs₀, ⟨⟨?_, ?_⟩, ?_⟩, fun V' hV' hV'o => ?_⟩
  · simp only [(mem_unitaryGroup_iff').1 hX, ← two_smul ℂ (1 : Matrix κ κ ℂ)]
    exact ⟨twoMul 1, rfl⟩
  · simp only [(mem_unitaryGroup_iff').1 hY, ← two_smul ℂ (1 : Matrix κ κ ℂ)]
    exact ⟨twoMul 1, rfl⟩
  · show par (X, Y) ∈ s₀
    convert hzero
    simp [par, icayT, (mem_unitaryGroup_iff').1 hX, (mem_unitaryGroup_iff').1 hY]
  set t : Set (CommParam κ) := s₀ ∩
    (fun z => (X * cayT (z.1 : Matrix κ κ ℂ), Y * cayT (z.2.1 : Matrix κ κ ℂ))) ⁻¹' V'
  have hto : IsOpen t := hs₀.inter (hV'o.preimage
    ((continuous_const.mul (continuous_cayT.comp continuous_fst)).prodMk
      (continuous_const.mul (continuous_cayT.comp (continuous_fst.comp continuous_snd)))))
  have himg : IsOpen (commChart X Y '' t) :=
    (happ.mono_set fun z hz => interior_subset hz.1.1).open_image Linv hto
      (Or.inr (NNReal.half_lt_self (inv_ne_zero hpos.ne')))
  refine ⟨{W | IsUnit (star C₀ * W + 1)} ∩
      (fun W => skewPart (icayT (star C₀ * W))) ⁻¹' (commChart X Y '' t),
    (skewPart.continuous.comp_continuousOn (continuousOn_icayT.comp
      (continuous_const.mul continuous_id).continuousOn fun W hW => hW)).isOpen_inter_preimage
      (isOpen_isUnit_add_one.preimage (continuous_const.mul continuous_id)) himg, fun W hW => ?_⟩
  have hWu : W ∈ unitaryGroup κ ℂ := (mem_specialUnitaryGroup_iff.1 hW).1
  constructor
  · rintro ⟨hunit, z, hz, hzW⟩
    have hA : X * cayT (z.1 : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ :=
      mul_mem hX (cayT_mem_unitaryGroup (star_coe_skew _))
    have hB : Y * cayT (z.2.1 : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ :=
      mul_mem hY (cayT_mem_unitaryGroup (star_coe_skew _))
    refine ⟨_, _, hz.2, hA, hB, ?_⟩
    have hmu : commMap X Y z ∈ unitaryGroup κ ℂ := by
      refine mul_mem (cayT_mem_unitaryGroup ?_) (mem_specialUnitaryGroup_iff.1
        (unitaryComm_mem hA hB)).1
      simp
    have hkey : star C₀ * commMap X Y z = star C₀ * W := by
      have h1 := congrArg (fun M : Skew κ => cayT (M : Matrix κ κ ℂ)) hzW
      simp only [commChart] at h1
      rwa [coe_skewPart_of_skew (star_icayT (mul_mem (Unitary.star_mem hC₀) hmu) hz.1.2.1),
        coe_skewPart_of_skew (star_icayT (mul_mem (Unitary.star_mem hC₀) hWu) hunit),
        cayT_icayT hz.1.2.1, cayT_icayT hunit] at h1
    have hmap : commMap X Y z = W := by
      have := congrArg (fun M => C₀ * M) hkey
      simpa [← mul_assoc, (mem_unitaryGroup_iff).1 hC₀] using this
    have hdet := congrArg Matrix.det hmap
    rw [commMap, det_mul, (mem_specialUnitaryGroup_iff.1 (unitaryComm_mem hA hB)).2, mul_one,
      (mem_specialUnitaryGroup_iff.1 hW).2, scalarPart_eq, det_smul, det_one,
      mul_one] at hdet
    have h1 : (1 + z.2.2 * Complex.I) / (1 - z.2.2 * Complex.I) = 1 := by
      by_contra hne
      exact hz.1.2.2 ⟨hdet, hne⟩
    rwa [commMap, scalarPart_eq, h1, one_smul, one_mul] at hmap
  · rintro ⟨A, B, hAB, hA, hB, rfl⟩
    obtain ⟨⟨hAu, hBu⟩, hmem⟩ := hV' hAB
    have hAz : X * cayT (skewPart (icayT (star X * A)) : Matrix κ κ ℂ) = A := by
      rw [coe_skewPart_of_skew (star_icayT (mul_mem (Unitary.star_mem hX) hA) hAu),
        cayT_icayT hAu, ← mul_assoc, (mem_unitaryGroup_iff).1 hX, one_mul]
    have hBz : Y * cayT (skewPart (icayT (star Y * B)) : Matrix κ κ ℂ) = B := by
      rw [coe_skewPart_of_skew (star_icayT (mul_mem (Unitary.star_mem hY) hB) hBu),
        cayT_icayT hBu, ← mul_assoc, (mem_unitaryGroup_iff).1 hY, one_mul]
    have hmap : commMap X Y (par (A, B)) = unitaryComm A B := by
      simp [commMap, par, hAz, hBz, scalarPart_eq]
    refine ⟨?_, par (A, B), ⟨hmem, ?_⟩, ?_⟩
    · have := hmem.2.1
      rwa [Set.mem_ofPred_eq, hmap] at this
    · show (X * cayT _, Y * cayT _) ∈ V'
      rwa [hAz, hBz]
    · show skewPart _ = skewPart _
      rw [hmap]

/-- **The commutator is open** near a diagonal matrix with distinct entries and the shift: the
commutators of the unitary pairs in an open set are open in the special unitary group. -/
theorem exists_isOpen_commutator {l : ℕ} {x : Fin (l + 1) → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (hinj : Function.Injective x) :
    ∃ V : Set (Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ × Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ),
      IsOpen V ∧ (diagonal x, shiftMatrix l) ∈ V ∧
      ∀ V' ⊆ V, IsOpen V' → ∃ O : Set (Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ), IsOpen O ∧
        ∀ W ∈ specialUnitaryGroup (Fin (l + 1)) ℂ, W ∈ O ↔
          ∃ A B, (A, B) ∈ V' ∧ A ∈ unitaryGroup (Fin (l + 1)) ℂ ∧
            B ∈ unitaryGroup (Fin (l + 1)) ℂ ∧ unitaryComm A B = W := by
  refine exists_isOpen_unitaryComm ?_ (shiftMatrix_mem_unitaryGroup l)
    (exists_preimage_skew hx hinj)
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [← starRingEnd_apply, Complex.conj_mul', hx]

end LowDimensionalTopology.SUnKernel
