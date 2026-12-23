/-
Logarithmic derivatives of first-order jets of matrices and their trace pairing.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Logarithmic derivatives of jets

A jet is a number with two first derivatives. An invertible matrix `A` of jets has the
logarithmic derivatives `a = dA A⁻¹`, and two such matrices the pairing `tr (a ∧ b)`; summed
round a closed polygon of matrices the pairing does not change under a common left translation.

## Main definitions

* `Ptolemy.Jet`: numbers with two first derivatives.
* `Ptolemy.Jet.dlog`, `Ptolemy.Jet.matDlog`: logarithmic derivatives.
* `Ptolemy.Jet.traceWedge`: the pairing `tr (dA A⁻¹ ∧ dB B⁻¹)`.

## Main results

* `Ptolemy.Jet.traceWedge_triangle`: three representatives of one coset pair to zero.
-/

noncomputable section

open Matrix

namespace Ptolemy

/-- Numbers with two first derivatives. -/
abbrev Jet : Type := TrivSqZeroExt ℂ (Fin 2 → ℂ)

namespace Jet

open TrivSqZeroExt

/-- The value of a jet. -/
def value : Jet →+* ℂ := (fstHom ℂ ℂ (Fin 2 → ℂ)).toRingHom

@[simp] lemma value_apply (x : Jet) : value x = x.fst := rfl

lemma snd_mul_apply (x y : Jet) (i : Fin 2) :
    (x * y).snd i = x.fst * y.snd i + x.snd i * y.fst := by
  simp [snd_mul, mul_comm (x.snd i)]

/-- The logarithmic derivatives of a jet. -/
def dlog (x : Jet) : Fin 2 → ℂ := fun i => x.snd i / x.fst

lemma dlog_mul {x y : Jet} (hx : x.fst ≠ 0) (hy : y.fst ≠ 0) :
    dlog (x * y) = dlog x + dlog y := by
  funext i
  simp only [dlog, Pi.add_apply, fst_mul, snd_mul_apply]
  field_simp
  ring

@[simp] lemma dlog_inl (c : ℂ) : dlog (inl c) = 0 := by
  funext i
  simp [dlog]

lemma dlog_neg (x : Jet) : dlog (-x) = dlog x := by
  funext i
  simp [dlog, neg_div_neg_eq]

@[simp] lemma dlog_one : dlog (1 : Jet) = 0 := dlog_inl 1

lemma dlog_prod {ι : Type*} (s : Finset ι) {f : ι → Jet} (hf : ∀ k ∈ s, (f k).fst ≠ 0) :
    dlog (∏ k ∈ s, f k) = ∑ k ∈ s, dlog (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have hp : (∏ l ∈ s, f l).fst ≠ 0 := by
      rw [← value_apply, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun l hl => h l hl
    rw [Finset.prod_insert hk, Finset.sum_insert hk, dlog_mul (hf k (Finset.mem_insert_self _ _)) hp,
      ih h]

variable {ι κ μ : Type*}

/-- The value of a matrix of jets. -/
def matValue (A : Matrix ι κ Jet) : Matrix ι κ ℂ := A.map fst

/-- The derivatives of a matrix of jets. -/
def matDeriv (A : Matrix ι κ Jet) (i : Fin 2) : Matrix ι κ ℂ := A.map fun x => x.snd i

/-- A constant matrix. -/
def const (C : Matrix ι κ ℂ) : Matrix ι κ Jet := C.map inl

@[simp] lemma matValue_const (C : Matrix ι κ ℂ) : matValue (const C) = C := by
  ext a b
  simp [matValue, const]

@[simp] lemma matDeriv_const (C : Matrix ι κ ℂ) (i : Fin 2) : matDeriv (const C) i = 0 := by
  ext a b
  simp [matDeriv, const]

lemma matValue_mul [Fintype κ] (A : Matrix ι κ Jet) (B : Matrix κ μ Jet) :
    matValue (A * B) = matValue A * matValue B :=
  Matrix.map_mul (f := value)

lemma matDeriv_mul [Fintype κ] (A : Matrix ι κ Jet) (B : Matrix κ μ Jet) (i : Fin 2) :
    matDeriv (A * B) i = matValue A * matDeriv B i + matDeriv A i * matValue B := by
  ext a b
  simp only [matDeriv, matValue, map_apply, mul_apply, Matrix.add_apply]
  rw [TrivSqZeroExt.snd_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => snd_mul_apply _ _ i

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
@[simp] lemma matValue_one : matValue (1 : Matrix ι ι Jet) = 1 := by
  ext a b
  by_cases h : a = b <;> simp [matValue, one_apply, h]

omit [Fintype ι] in
@[simp] lemma matDeriv_one (i : Fin 2) : matDeriv (1 : Matrix ι ι Jet) i = 0 := by
  ext a b
  by_cases h : a = b <;> simp [matDeriv, one_apply, h]

lemma fst_det (A : Matrix ι ι Jet) : A.det.fst = (matValue A).det :=
  (value.map_det A)

lemma isUnit_det_iff (A : Matrix ι ι Jet) : IsUnit A.det ↔ IsUnit (matValue A).det := by
  rw [isUnit_iff_isUnit_fst, fst_det]

/-- The logarithmic derivatives `dA A⁻¹` of a matrix of jets. -/
def matDlog (A : Matrix ι ι Jet) (i : Fin 2) : Matrix ι ι ℂ := matDeriv A i * (matValue A)⁻¹

variable {A B C g : Matrix ι ι Jet}

lemma matDlog_mul (hg : IsUnit g.det) (hA : IsUnit A.det) (i : Fin 2) :
    matDlog (g * A) i = matDlog g i + matValue g * matDlog A i * (matValue g)⁻¹ := by
  have hg' := (isUnit_det_iff g).1 hg
  have hA' := (isUnit_det_iff A).1 hA
  rw [matDlog, matDlog, matDlog, matDeriv_mul, matValue_mul, Matrix.mul_inv_rev, add_mul,
    ← mul_assoc, ← mul_assoc, mul_assoc (matDeriv g i), Matrix.mul_nonsing_inv _ hA', mul_one,
    add_comm]
  simp only [mul_assoc]

/-- The pairing `tr (dA A⁻¹ ∧ dB B⁻¹)` of the two derivatives. -/
def traceWedge (A B : Matrix ι ι Jet) : ℂ :=
  (matDlog A 0 * matDlog B 1).trace - (matDlog A 1 * matDlog B 0).trace

lemma traceWedge_swap (A B : Matrix ι ι Jet) : traceWedge B A = -traceWedge A B := by
  rw [traceWedge, traceWedge, trace_mul_comm (matDlog A 0), trace_mul_comm (matDlog A 1)]
  ring

@[simp] lemma traceWedge_one (A : Matrix ι ι Jet) : traceWedge 1 A = 0 := by
  simp [traceWedge, matDlog]

/-- The part of the pairing of translates that cancels round a polygon. -/
def translationTerm (g A : Matrix ι ι Jet) : ℂ :=
  (matDlog g 0 * (matValue g * matDlog A 1 * (matValue g)⁻¹)).trace -
    (matDlog g 1 * (matValue g * matDlog A 0 * (matValue g)⁻¹)).trace

/-- The pairing of two left translates. -/
lemma traceWedge_mul (hg : IsUnit g.det) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    traceWedge (g * A) (g * B) =
      traceWedge A B + translationTerm g B - translationTerm g A := by
  have hg' := (isUnit_det_iff g).1 hg
  have hconj : ∀ X Y : Matrix ι ι ℂ, ((matValue g * X * (matValue g)⁻¹) *
      (matValue g * Y * (matValue g)⁻¹)).trace = (X * Y).trace := by
    intro X Y
    rw [show matValue g * X * (matValue g)⁻¹ * (matValue g * Y * (matValue g)⁻¹) =
      matValue g * (X * Y) * (matValue g)⁻¹ by
      simp [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hg'],
      trace_mul_comm, Matrix.nonsing_inv_mul_cancel_left _ _ hg']
  simp only [traceWedge, translationTerm, matDlog_mul hg hA, matDlog_mul hg hB, add_mul, mul_add,
    trace_add, hconj]
  rw [trace_mul_comm (matDlog g 0) (matDlog g 1),
    trace_mul_comm (matValue g * matDlog A 0 * (matValue g)⁻¹) (matDlog g 1),
    trace_mul_comm (matValue g * matDlog A 1 * (matValue g)⁻¹) (matDlog g 0)]
  ring

/-- The pairing summed round a triangle. -/
def triangle (A B C : Matrix ι ι Jet) : ℂ :=
  traceWedge A B + traceWedge B C + traceWedge C A

lemma triangle_mul (hg : IsUnit g.det) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hC : IsUnit C.det) : triangle (g * A) (g * B) (g * C) = triangle A B C := by
  rw [triangle, triangle, traceWedge_mul hg hA hB, traceWedge_mul hg hB hC,
    traceWedge_mul hg hC hA]
  ring

section Ordered

variable [LinearOrder ι]

/-- A matrix is upper unitriangular. -/
def IsUnitriangular {R : Type*} [CommRing R] (U : Matrix ι ι R) : Prop :=
  U.BlockTriangular id ∧ ∀ i, U i i = 1

lemma IsUnitriangular.det_eq_one {R : Type*} [CommRing R] {U : Matrix ι ι R}
    (h : IsUnitriangular U) : U.det = 1 := by
  rw [det_of_isUpperTriangular h.1]
  exact Finset.prod_eq_one fun i _ => h.2 i

omit [DecidableEq ι] in
lemma IsUnitriangular.mul {R : Type*} [CommRing R] {U V : Matrix ι ι R}
    (hU : IsUnitriangular U) (hV : IsUnitriangular V) : IsUnitriangular (U * V) := by
  refine ⟨hU.1.mul hV.1, fun i => ?_⟩
  rw [mul_apply, Finset.sum_eq_single i, hU.2, hV.2, one_mul]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hU.1 h, zero_mul]
    · rw [hV.1 h, mul_zero]
  · simp

lemma IsUnitriangular.inv {R : Type*} [CommRing R] {U : Matrix ι ι R}
    (hU : IsUnitriangular U) : IsUnitriangular U⁻¹ := by
  have h1 : IsUnit U.det := by simp [hU.det_eq_one]
  have := U.invertibleOfIsUnitDet h1
  have ht := blockTriangular_inv_of_blockTriangular hU.1
  refine ⟨ht, fun i => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv U h1) i) i
  rwa [mul_apply, Finset.sum_eq_single i, hU.2, one_mul, one_apply_eq] at h
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h' | h'
    · rw [hU.1 h', zero_mul]
    · rw [ht h', mul_zero]
  · simp

/-- Two frames have the same coset. -/
def SameCoset {R : Type*} [CommRing R] (A B : Matrix ι ι R) : Prop :=
  ∃ U, IsUnitriangular U ∧ B = A * U

lemma SameCoset.symm {R : Type*} [CommRing R] {A B : Matrix ι ι R} (h : SameCoset A B) :
    SameCoset B A := by
  obtain ⟨U, hU, rfl⟩ := h
  exact ⟨U⁻¹, hU.inv, by rw [Matrix.mul_nonsing_inv_cancel_right _ _ (by simp [hU.det_eq_one])]⟩

omit [DecidableEq ι] in
lemma SameCoset.trans {R : Type*} [CommRing R] {A B C : Matrix ι ι R} (h : SameCoset A B)
    (h' : SameCoset B C) : SameCoset A C := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨V, hV, rfl⟩ := h'
  exact ⟨U * V, hU.mul hV, Matrix.mul_assoc _ _ _⟩

omit [Fintype ι] [DecidableEq ι] in
lemma blockTriangular_matValue {U : Matrix ι ι Jet} (h : U.BlockTriangular id) :
    (matValue U).BlockTriangular id :=
  fun a b hab => by simp [matValue, h hab]

omit [Fintype ι] [DecidableEq ι] in
lemma blockTriangular_matDeriv {U : Matrix ι ι Jet} (h : U.BlockTriangular id) (i : Fin 2) :
    (matDeriv U i).BlockTriangular id :=
  fun a b hab => by simp [matDeriv, h hab]

omit [DecidableEq ι] in
lemma mul_apply_diag_of_blockTriangular {X Y : Matrix ι ι ℂ} (hX : X.BlockTriangular id)
    (hY : Y.BlockTriangular id) (a : ι) : (X * Y) a a = X a a * Y a a := by
  rw [mul_apply, Finset.sum_eq_single a]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hX h, zero_mul]
    · rw [hY h, mul_zero]
  · simp

/-- The logarithmic derivative of an upper triangular matrix. -/
lemma matDlog_blockTriangular {U : Matrix ι ι Jet} (h : U.BlockTriangular id)
    (hU : IsUnit U.det) (i : Fin 2) :
    (matDlog U i).BlockTriangular id ∧ ∀ a, matDlog U i a a = dlog (U a a) i := by
  have hv := (isUnit_det_iff U).1 hU
  have := (matValue U).invertibleOfIsUnitDet hv
  have ht := blockTriangular_inv_of_blockTriangular (blockTriangular_matValue h)
  refine ⟨(blockTriangular_matDeriv h i).mul ht, fun a => ?_⟩
  rw [matDlog, mul_apply_diag_of_blockTriangular (blockTriangular_matDeriv h i) ht]
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (matValue U) hv) a) a
  rw [mul_apply_diag_of_blockTriangular (blockTriangular_matValue h) ht, one_apply_eq] at h1
  have hne : (U a a).fst ≠ 0 := fun e => by simp [matValue, e] at h1
  simp only [matValue, map_apply] at h1
  rw [dlog, eq_div_iff hne]
  simp only [matDeriv, map_apply, matValue]
  linear_combination (U a a).snd i * h1

/-- Upper triangular matrices pair by their diagonals. -/
lemma traceWedge_blockTriangular {U V : Matrix ι ι Jet} (hU : U.BlockTriangular id)
    (hV : V.BlockTriangular id) (hU' : IsUnit U.det) (hV' : IsUnit V.det) :
    traceWedge U V =
      ∑ a, (dlog (U a a) 0 * dlog (V a a) 1 - dlog (U a a) 1 * dlog (V a a) 0) := by
  simp only [traceWedge, Matrix.trace, diag_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_apply_diag_of_blockTriangular (matDlog_blockTriangular hU hU' _).1
      (matDlog_blockTriangular hV hV' _).1,
    mul_apply_diag_of_blockTriangular (matDlog_blockTriangular hU hU' _).1
      (matDlog_blockTriangular hV hV' _).1]
  simp only [(matDlog_blockTriangular hU hU' _).2, (matDlog_blockTriangular hV hV' _).2]

/-- Three representatives of one coset pair to zero. -/
theorem traceWedge_triangle (hA : IsUnit A.det) (hB : SameCoset A B) (hC : SameCoset A C) :
    triangle A B C = 0 := by
  obtain ⟨U, hU, rfl⟩ := hB
  obtain ⟨V, hV, rfl⟩ := hC
  have hu : IsUnit U.det := by simp [hU.det_eq_one]
  have hv : IsUnit V.det := by simp [hV.det_eq_one]
  conv_lhs => rw [show A = A * 1 from (mul_one A).symm]
  simp only [mul_assoc, one_mul]
  rw [triangle_mul hA (by simp) hu hv, triangle, traceWedge_swap 1 V, traceWedge_one,
    traceWedge_one, traceWedge_blockTriangular hU.1 hV.1 hu hv]
  simp [hU.2, hV.2]

end Ordered

end Jet

end Ptolemy
