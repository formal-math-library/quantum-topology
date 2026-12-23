/-
Lifts of positive rotations of four-space to pairs of unit quaternions.
-/
import Canon.Lemmas.LinearAlgebra.CliffordFrameFour
import Canon.Lemmas.Manifold.SpincFour.FlatTorus

/-!
# Quaternion lifts of rotations of four-space

For a positive orthonormal frame `R` of four-space the Clifford matrices `F l` of its vectors are
intertwined with those `G l` of the standard frame by `F l A = B G l`, with `A` and `B` unit
quaternions, unique up to a common sign.  For any matrix `D` the average `∑ (F l)ᴴ D (G l)` is
such an `A` up to a factor, and for some quaternion `D` it does not vanish; so a lift may be
chosen smoothly near every rotation.

## Main results

* `Manifold.SpincStructureFour.Existence.intertwiner_intertwines`: the average intertwines.
* `Manifold.SpincStructureFour.Existence.exists_intertwiner_ne_zero`: it can be made nonzero.
* `Manifold.SpincStructureFour.Existence.unitary_lift`: normalised, it is a lift.
* `Manifold.SpincStructureFour.Existence.eq_or_eq_neg_of_intertwines`: uniqueness up to sign.
-/

open Matrix Module
open scoped Matrix

noncomputable section

namespace Manifold.SpincStructureFour.Existence

/-- A two by two complex matrix is a quaternion when it is `(a, b; -conj b, conj a)`. -/
def IsQuaternion (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1)

/-- Products of quaternions are quaternions. -/
theorem IsQuaternion.mul {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (hY : IsQuaternion Y) : IsQuaternion (X * Y) := by
  obtain ⟨h1, h2⟩ := hX
  obtain ⟨h3, h4⟩ := hY
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4] <;> ring

/-- Sums of quaternions are quaternions. -/
theorem IsQuaternion.sum {ι : Type*} (s : Finset ι) {X : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ i ∈ s, IsQuaternion (X i)) : IsQuaternion (∑ i ∈ s, X i) := by
  constructor
  · simp only [Matrix.sum_apply, star_sum]
    exact Finset.sum_congr rfl fun i hi => (hX i hi).1
  · simp only [Matrix.sum_apply, star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => (hX i hi).2

/-- The adjoint of a quaternion is a quaternion. -/
theorem IsQuaternion.conjTranspose {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) :
    IsQuaternion Xᴴ := by
  obtain ⟨h1, h2⟩ := hX
  constructor <;> simp [Matrix.conjTranspose_apply, h1, h2]

/-- Real multiples of quaternions are quaternions. -/
theorem IsQuaternion.smul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) (r : ℝ) :
    IsQuaternion (r • X) := by
  obtain ⟨h1, h2⟩ := hX
  constructor <;> simp [h1, h2]

/-- The determinant of a quaternion is its squared norm. -/
theorem IsQuaternion.det_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) :
    X.det = ((Complex.normSq (X 0 0) + Complex.normSq (X 0 1) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, hX.1, hX.2, Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj,
    Complex.star_def]
  ring

/-- The determinant of a quaternion is real. -/
theorem IsQuaternion.det_re {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) :
    (X.det.re : ℂ) = X.det := by
  rw [hX.det_eq, Complex.ofReal_re]

/-- A nonzero quaternion has positive determinant. -/
theorem IsQuaternion.det_re_pos {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (h : X ≠ 0) : 0 < X.det.re := by
  rw [hX.det_eq, Complex.ofReal_re]
  have h0 := Complex.normSq_nonneg (X 0 0)
  have h1 := Complex.normSq_nonneg (X 0 1)
  refine lt_of_le_of_ne (by linarith) fun he => h ?_
  have z0 : X 0 0 = 0 := Complex.normSq_eq_zero.1 (by linarith)
  have z1 : X 0 1 = 0 := Complex.normSq_eq_zero.1 (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hX.1, hX.2, z0, z1]

/-- A quaternion times its adjoint is its determinant. -/
theorem IsQuaternion.conjTranspose_mul_self {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsQuaternion X) : Xᴴ * X = X.det • 1 := by
  obtain ⟨h1, h2⟩ := hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h1, h2] <;> ring

/-- The Clifford matrices of four-space are quaternions. -/
theorem isQuaternion_flatMatrix (v : EuclideanSpace ℝ (Fin 4)) : IsQuaternion (flatMatrix v) := by
  constructor <;> simp [flatMatrix_apply] <;> ring

/-- The determinant of a Clifford matrix is the squared norm. -/
theorem det_flatMatrix (v : EuclideanSpace ℝ (Fin 4)) :
    (flatMatrix v).det = ((inner ℝ v v : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four, flatMatrix_apply]
  simp [Matrix.det_fin_two, Complex.ext_iff, pow_two]
  constructor <;> ring

/-- The Clifford matrix of the `l`-th standard vector. -/
def flatFrame (l : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  flatMatrix (EuclideanSpace.single l 1)

/-- The adjoint products of two Clifford matrices add up to twice the inner product. -/
theorem flatMatrix_add_adjoint (u v : EuclideanSpace ℝ (Fin 4)) :
    (flatMatrix u)ᴴ * flatMatrix v + (flatMatrix v)ᴴ * flatMatrix u =
      ((2 * inner ℝ u v : ℝ) : ℂ) • 1 := by
  have h := conjTranspose_flatMatrix_mul (u + v)
  rw [map_add, conjTranspose_add, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm u v, add_mul, mul_add, mul_add, conjTranspose_flatMatrix_mul,
    conjTranspose_flatMatrix_mul] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  push_cast
  module

/-- The Clifford matrices of an orthonormal frame of determinant one form a Clifford frame. -/
theorem isCliffordFrameFour_flatMatrix {R : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hR : ∀ k l, inner ℝ (R k) (R l) = if k = l then (1 : ℝ) else 0)
    (hd : (Matrix.of fun i k => R k i).det = 1) :
    IsCliffordFrameFour fun l => flatMatrix (R l) where
  rel a b := by
    rw [flatMatrix_add_adjoint, hR]
    by_cases h : a = b <;> simp [h, two_smul, one_add_one_eq_two]
  volume := by
    rw [flatMatrix_prod R, hd]
    simp [hR]

/-- The standard frame is a Clifford frame. -/
theorem isCliffordFrameFour_flatFrame : IsCliffordFrameFour flatFrame :=
  isCliffordFrameFour_flatMatrix
    (fun k l => by simp [EuclideanSpace.inner_single_left, eq_comm])
    (by
      convert Matrix.det_one (n := Fin 4) (R := ℝ)
      ext i k
      simp [Matrix.one_apply])

/-- The average `∑ (F l)ᴴ D (G l)`. -/
def intertwiner (F G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ l, (F l)ᴴ * D * G l

variable {F G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The average in terms of the two quaternion triples. -/
theorem intertwiner_eq (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G)
    (D : Matrix (Fin 2) (Fin 2) ℂ) :
    intertwiner F G D = (F 0)ᴴ * D * G 0 -
      ∑ k : Fin 3, (F 0)ᴴ * F k.succ * ((F 0)ᴴ * D * G 0) * ((G 0)ᴴ * G k.succ) := by
  rw [intertwiner, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (F k.succ)ᴴ = -((F 0)ᴴ * F k.succ * (F 0)ᴴ) := by
    have e := congrArg (· * (F 0)ᴴ) ((hF.rel k.succ 0).trans (if_neg (Fin.succ_ne_zero k)))
    simp only [add_mul, zero_mul, Matrix.mul_assoc, hF.mul_conjTranspose, Matrix.mul_one] at e
    rw [Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_left e
  calc (F k.succ)ᴴ * D * G k.succ
      = (F k.succ)ᴴ * D * (G 0 * ((G 0)ᴴ * G k.succ)) := by rw [hG.cancel]
    _ = _ := by rw [h]; noncomm_ring

/-- For two quaternion triples `D - ∑ U D V` intertwines the second with the first. -/
theorem quaternionTriple_intertwines {U V : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsQuaternionTriple U) (hV : IsQuaternionTriple V) (D : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 3) :
    U k * (D - ∑ j, U j * D * V j) = (D - ∑ j, U j * D * V j) * V k := by
  have a10 := hU.anticomm 1 0 (by decide)
  have a21 := hU.anticomm 2 1 (by decide)
  have a02 := hU.anticomm 0 2 (by decide)
  have b10 := hV.anticomm 1 0 (by decide)
  have b21 := hV.anticomm 2 1 (by decide)
  have b02 := hV.anticomm 0 2 (by decide)
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals
    simp only [Fin.sum_univ_three, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, hU.sq, hU.mul_zero_one, hU.mul_one_two, hU.mul_two_zero, a10, a21, a02,
      Matrix.neg_mul, Matrix.one_mul, neg_neg]
    simp only [Matrix.mul_assoc, hV.sq, hV.mul_zero_one, hV.mul_one_two, hV.mul_two_zero, b10, b21,
      b02, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    abel

/-- **The average intertwines the two frames.** -/
theorem intertwiner_intertwines (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G)
    (D : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 4) :
    F m * intertwiner F G D = F 0 * intertwiner F G D * (G 0)ᴴ * G m := by
  obtain rfl | ⟨k, rfl⟩ := m.eq_zero_or_eq_succ
  · rw [Matrix.mul_assoc _ _ (G 0), hG.conjTranspose_mul, Matrix.mul_one]
  · have h := quaternionTriple_intertwines hF.isQuaternionTriple hG.isQuaternionTriple
      ((F 0)ᴴ * D * G 0) k
    rw [← intertwiner_eq hF hG] at h
    have h' := congrArg (F 0 * ·) h
    simp only [← Matrix.mul_assoc, hF.mul_conjTranspose, Matrix.one_mul] at h'
    exact h'

/-- The average, as a linear map, has trace four after the shift by the first matrices. -/
theorem sum_intertwiner_single (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      intertwiner F G (F 0 * Matrix.single i j (1 : ℂ) * (G 0)ᴴ) i j = 4 := by
  have hU := hF.isQuaternionTriple.trace_eq_zero
  have e : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (F 0)ᴴ * (F 0 * X * (G 0)ᴴ) * G 0 = X := fun X => by
    simp only [← Matrix.mul_assoc, hF.conjTranspose_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, hG.conjTranspose_mul, Matrix.mul_one]
  have h3 : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℂ),
      ∑ i : Fin 2, ∑ j : Fin 2, (P * Matrix.single i j (1 : ℂ) * Q) i j = P.trace * Q.trace := fun P Q => by
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply, Matrix.trace_fin_two]
    ring
  simp only [intertwiner_eq hF hG, e, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_sub_distrib]
  rw [show ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 3, ((F 0)ᴴ * F k.succ * Matrix.single i j (1 : ℂ) *
      ((G 0)ᴴ * G k.succ)) i j = ∑ k : Fin 3, ∑ i : Fin 2, ∑ j : Fin 2, ((F 0)ᴴ * F k.succ *
      Matrix.single i j (1 : ℂ) * ((G 0)ᴴ * G k.succ)) i j from
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm]
  simp only [h3, hU, zero_mul, Finset.sum_const_zero, sub_zero, Matrix.single_apply_same]
  norm_num

/-- Every matrix is `X + i Y` with quaternions `X` and `Y`. -/
theorem exists_quaternion_decomposition (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ X Y, IsQuaternion X ∧ IsQuaternion Y ∧ Z = X + Complex.I • Y := by
  refine ⟨(2⁻¹ : ℂ) • (Z + !![star (Z 1 1), -star (Z 1 0); -star (Z 0 1), star (Z 0 0)]),
    (-Complex.I / 2) • (Z - !![star (Z 1 1), -star (Z 1 0); -star (Z 0 1), star (Z 0 0)]),
    ?_, ?_, ?_⟩
  · constructor <;> simp [Complex.ext_iff] <;> constructor <;> ring
  · constructor <;> simp [Complex.ext_iff] <;> constructor <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> ring

/-- **Some quaternion has nonzero average.** -/
theorem exists_intertwiner_ne_zero (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G)
    (hF0 : IsQuaternion (F 0)) (hG0 : IsQuaternion (G 0)) :
    ∃ D, IsQuaternion D ∧ intertwiner F G D ≠ 0 := by
  by_contra hne
  have hz : ∀ D, IsQuaternion D → intertwiner F G D = 0 := fun D hD => by
    by_contra h
    exact hne ⟨D, hD, h⟩
  have hall : ∀ X, intertwiner F G (F 0 * X * (G 0)ᴴ) = 0 := fun X => by
    obtain ⟨A, B, hA, hB, rfl⟩ := exists_quaternion_decomposition X
    have a := hz _ ((hF0.mul hA).mul hG0.conjTranspose)
    have b := hz _ ((hF0.mul hB).mul hG0.conjTranspose)
    simp only [intertwiner] at a b ⊢
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.sum_add_distrib, ← Finset.smul_sum, a, b, smul_zero, add_zero]
  have h4 := sum_intertwiner_single hF hG
  simp [hall] at h4

/-- A quaternion with determinant one is unitary. -/
theorem IsQuaternion.mem_unitaryGroup {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (hd : X.det = 1) : X ∈ unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, hX.conjTranspose_mul_self, hd, one_smul])

/-- The average of quaternion frames at a quaternion is a quaternion. -/
theorem isQuaternion_intertwiner (hF : ∀ l, IsQuaternion (F l)) (hG : ∀ l, IsQuaternion (G l))
    {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : IsQuaternion D) : IsQuaternion (intertwiner F G D) :=
  IsQuaternion.sum _ fun l _ => ((hF l).conjTranspose.mul hD).mul (hG l)

/-- The normalised average. -/
def lift (F G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (√(intertwiner F G D).det.re)⁻¹ • intertwiner F G D

/-- **The normalised average is a lift**: unit quaternions `A` and `B = F 0 A (G 0)ᴴ` with
`F l A = B G l`. -/
theorem unitary_lift (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G)
    (hFq : ∀ l, IsQuaternion (F l)) (hGq : ∀ l, IsQuaternion (G l))
    (hF0 : (F 0).det = 1) (hG0 : (G 0).det = 1)
    {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : IsQuaternion D)
    (hpos : 0 < (intertwiner F G D).det.re) :
    ((lift F G D ∈ unitaryGroup (Fin 2) ℂ ∧ (lift F G D).det = 1) ∧
      (F 0 * lift F G D * (G 0)ᴴ ∈ unitaryGroup (Fin 2) ℂ ∧
        (F 0 * lift F G D * (G 0)ᴴ).det = 1)) ∧
      ∀ m, F m * lift F G D = F 0 * lift F G D * (G 0)ᴴ * G m := by
  have hA := isQuaternion_intertwiner hFq hGq hD
  have hL : IsQuaternion (lift F G D) := hA.smul _
  have hdet : (lift F G D).det = 1 := by
    rw [lift, show ((√(intertwiner F G D).det.re)⁻¹ • intertwiner F G D) =
      ((√(intertwiner F G D).det.re)⁻¹ : ℂ) • intertwiner F G D by
        ext i j; simp [Complex.real_smul]]
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt hpos.le, hA.det_re, inv_mul_cancel₀]
    intro h
    rw [h] at hpos
    simp at hpos
  have hB : IsQuaternion (F 0 * lift F G D * (G 0)ᴴ) :=
    ((hFq 0).mul hL).mul (hGq 0).conjTranspose
  have hBd : (F 0 * lift F G D * (G 0)ᴴ).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hF0, hG0, hdet]
    simp
  refine ⟨⟨⟨hL.mem_unitaryGroup hdet, hdet⟩, hB.mem_unitaryGroup hBd, hBd⟩, fun m => ?_⟩
  rw [lift, Matrix.mul_smul, intertwiner_intertwines hF hG, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul]

/-- **A unit matrix commuting up to a partner with a Clifford frame is `±1`.** -/
theorem eq_or_eq_neg_of_intertwines (hG : IsCliffordFrameFour G)
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.det = 1) (h : ∀ m, G m * X = Y * G m) :
    (X = 1 ∧ Y = 1) ∨ (X = -1 ∧ Y = -1) := by
  have hV := hG.isQuaternionTriple
  have hY : Y = G 0 * X * (G 0)ᴴ := by
    rw [h 0, Matrix.mul_assoc, hG.mul_conjTranspose, Matrix.mul_one]
  have hc : ∀ k : Fin 3, (X - (X.trace / 2) • 1) * ((G 0)ᴴ * G k.succ) =
      ((G 0)ᴴ * G k.succ) * (X - (X.trace / 2) • 1) := fun k => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc (G 0)ᴴ (G k.succ) X, h k.succ, hY]
    simp only [← Matrix.mul_assoc, hG.conjTranspose_mul, Matrix.one_mul]
  have hs : X = (X.trace / 2) • 1 := sub_eq_zero.1 (hV.eq_zero_of_commute hc (by
    rw [trace_sub, trace_smul, trace_one]; simp))
  rw [hs, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, sq_eq_one_iff] at hX
  rcases hX with hX | hX <;> rw [hX] at hs
  · exact Or.inl ⟨by simpa using hs, by simp [hY, hs, hG.mul_conjTranspose]⟩
  · exact Or.inr ⟨by simpa using hs, by simp [hY, hs, hG.mul_conjTranspose]⟩

end Manifold.SpincStructureFour.Existence
