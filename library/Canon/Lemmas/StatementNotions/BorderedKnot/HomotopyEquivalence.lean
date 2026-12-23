/-
Homotopy equivalence of bigraded complexes over a polynomial ring in one variable.
-/
import Canon.BorderedKnot.Complex
import Mathlib.Data.Matrix.PEquiv

/-!
# Homotopy equivalence over a polynomial ring in one variable

Two bigraded complexes over `F[v]` are homotopy equivalent when there are bigraded maps both ways
whose composites are homotopic to the identities.  Maps are given by their matrices in the
homogeneous bases.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.BigradedVComplex.HomotopyEquivalent`: homotopy equivalence.

## Main results

* `BorderedKnot.BigradedVComplex.HomotopyEquivalent.trans`: it is transitive.
* `BorderedKnot.BigradedVComplex.homotopyEquivalent_of_equiv`: renamed bases.
-/

namespace BorderedKnot.BigradedVComplex

open Polynomial

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' C'' : BigradedVComplex w}

/-- The matrix of the differential. -/
def matrix (C : BigradedVComplex w) : Matrix C.Gen C.Gen (ZMod 2)[X] := Matrix.of C.coefficient

/-- The matrix raises the Maslov grading by `e` and keeps the Alexander grading. -/
def IsGradedMatrix (C C' : BigradedVComplex w) (e : ℤ) (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) :
    Prop :=
  ∀ g h n, (P g h).coeff n ≠ 0 →
    C'.maslov h = C.maslov g + e ∧ C'.alexander h + n * w = C.alexander g

/-- Matrices are added entry by entry. -/
theorem IsGradedMatrix.add {e : ℤ} {P Q : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) (hQ : IsGradedMatrix C C' e Q) :
    IsGradedMatrix C C' e (P + Q) := by
  intro g h n hn
  rw [Matrix.add_apply, coeff_add] at hn
  by_cases h0 : (P g h).coeff n = 0
  · exact hQ g h n (by simpa [h0] using hn)
  · exact hP g h n h0

/-- The degrees of matrices add in a product. -/
theorem IsGradedMatrix.mul {e e' : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    {Q : Matrix C'.Gen C''.Gen (ZMod 2)[X]} (hP : IsGradedMatrix C C' e P)
    (hQ : IsGradedMatrix C' C'' e' Q) : IsGradedMatrix C C'' (e + e') (P * Q) := by
  intro g k n hn
  rw [Matrix.mul_apply, finsetSum_coeff] at hn
  obtain ⟨h, -, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_mul] at hh
  obtain ⟨p, hp, hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨h1, h2⟩ := hP g h p.1 (left_ne_zero_of_mul hpq)
  obtain ⟨h3, h4⟩ := hQ h k p.2 (right_ne_zero_of_mul hpq)
  rw [← Finset.mem_antidiagonal.1 hp]
  push_cast
  exact ⟨by omega, by linarith⟩

/-- The identity matrix has degree zero. -/
theorem isGradedMatrix_one : IsGradedMatrix C C 0 (1 : Matrix C.Gen C.Gen (ZMod 2)[X]) := by
  intro g h n hn
  rw [Matrix.one_apply] at hn
  split_ifs at hn with hgh
  · subst hgh
    rw [coeff_one] at hn
    obtain rfl : n = 0 := by
      by_contra h0
      exact hn (if_neg h0)
    simp
  · exact absurd (coeff_zero n) hn

/-- The zero matrix has every degree. -/
theorem isGradedMatrix_zero (e : ℤ) : IsGradedMatrix C C' e 0 :=
  fun _ _ n hn => absurd (coeff_zero n) hn

/-- **Homotopy equivalence** of bigraded complexes over a polynomial ring in one variable: there
are maps `P` and `Q` of degree zero, and homotopies `A` and `B` of Maslov degree one from their
composites to the identities. -/
def HomotopyEquivalent (C C' : BigradedVComplex w) : Prop :=
  ∃ (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (Q : Matrix C'.Gen C.Gen (ZMod 2)[X])
    (A : Matrix C.Gen C.Gen (ZMod 2)[X]) (B : Matrix C'.Gen C'.Gen (ZMod 2)[X]),
    (C.matrix * P = P * C'.matrix ∧ C'.matrix * Q = Q * C.matrix) ∧
    (P * Q + 1 = C.matrix * A + A * C.matrix ∧ Q * P + 1 = C'.matrix * B + B * C'.matrix) ∧
    (IsGradedMatrix C C' 0 P ∧ IsGradedMatrix C' C 0 Q) ∧
    (IsGradedMatrix C C 1 A ∧ IsGradedMatrix C' C' 1 B)

/-- A homotopy equivalence from its matrices, the identities formed with any decidable equality. -/
theorem HomotopyEquivalent.of_matrices [DecidableEq C.Gen] [DecidableEq C'.Gen]
    {P : Matrix C.Gen C'.Gen (ZMod 2)[X]} {Q : Matrix C'.Gen C.Gen (ZMod 2)[X]}
    {A : Matrix C.Gen C.Gen (ZMod 2)[X]} {B : Matrix C'.Gen C'.Gen (ZMod 2)[X]}
    (hP : C.matrix * P = P * C'.matrix) (hQ : C'.matrix * Q = Q * C.matrix)
    (hA : P * Q + 1 = C.matrix * A + A * C.matrix)
    (hB : Q * P + 1 = C'.matrix * B + B * C'.matrix)
    (gP : IsGradedMatrix C C' 0 P) (gQ : IsGradedMatrix C' C 0 Q) (gA : IsGradedMatrix C C 1 A)
    (gB : IsGradedMatrix C' C' 1 B) : HomotopyEquivalent C C' :=
  ⟨P, Q, A, B, ⟨hP, hQ⟩, ⟨by convert hA, by convert hB⟩, ⟨gP, gQ⟩, gA, gB⟩

/-- Every matrix over `F[v]` is its own negative. -/
theorem matrix_add_self {α β : Type*} (M : Matrix α β (ZMod 2)[X]) : M + M = 0 := by
  refine Matrix.ext fun i j => Polynomial.ext fun n => ?_
  exact (show ∀ r : ZMod 2, r + r = 0 by decide) _

/-- Matrices over `F[v]` with sum zero are equal. -/
theorem eq_of_add_eq_zero {α β : Type*} {M N : Matrix α β (ZMod 2)[X]} (h : M + N = 0) :
    M = N := by
  rw [← add_zero M, ← matrix_add_self N, ← add_assoc, h, zero_add]

/-- A complex is homotopy equivalent to itself. -/
theorem HomotopyEquivalent.refl (C : BigradedVComplex w) : HomotopyEquivalent C C :=
  ⟨1, 1, 0, 0, by simp, by simp [matrix_add_self], ⟨isGradedMatrix_one, isGradedMatrix_one⟩,
    ⟨isGradedMatrix_zero 1, isGradedMatrix_zero 1⟩⟩

/-- Homotopy equivalence is symmetric. -/
theorem HomotopyEquivalent.symm (h : HomotopyEquivalent C C') : HomotopyEquivalent C' C := by
  obtain ⟨P, Q, A, B, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨Q, P, B, A, h₁.symm, h₂.symm, h₃.symm, h₄.symm⟩

/-- Half of transitivity: the composite of two maps and its homotopy inverse. -/
theorem mul_mul_add_one {P : Matrix C.Gen C'.Gen (ZMod 2)[X]} {Q : Matrix C'.Gen C.Gen (ZMod 2)[X]}
    {P' : Matrix C'.Gen C''.Gen (ZMod 2)[X]} {Q' : Matrix C''.Gen C'.Gen (ZMod 2)[X]}
    {A : Matrix C.Gen C.Gen (ZMod 2)[X]} {A' : Matrix C'.Gen C'.Gen (ZMod 2)[X]}
    (hP : C.matrix * P = P * C'.matrix) (hQ : C'.matrix * Q = Q * C.matrix)
    (hA : P * Q + 1 = C.matrix * A + A * C.matrix)
    (hA' : P' * Q' + 1 = C'.matrix * A' + A' * C'.matrix) :
    P * P' * (Q' * Q) + 1 = C.matrix * (P * A' * Q + A) + (P * A' * Q + A) * C.matrix := by
  have h1 : P * P' * (Q' * Q) = P * (P' * Q' + 1) * Q + P * Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, add_assoc, matrix_add_self, add_zero]
    simp only [Matrix.mul_assoc]
  rw [h1, add_assoc, hA, hA', Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  have h2 : P * (C'.matrix * A') * Q = C.matrix * (P * A' * Q) := by
    simp only [← Matrix.mul_assoc, hP]
  have h3 : P * (A' * C'.matrix) * Q = P * A' * Q * C.matrix := by
    simp only [Matrix.mul_assoc, hQ]
  rw [h2, h3]
  abel

/-- Homotopy equivalence is transitive. -/
theorem HomotopyEquivalent.trans (h : HomotopyEquivalent C C') (h' : HomotopyEquivalent C' C'') :
    HomotopyEquivalent C C'' := by
  obtain ⟨P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, ⟨gA, gB⟩⟩ := h
  obtain ⟨P', Q', A', B', ⟨hP', hQ'⟩, ⟨hA', hB'⟩, ⟨gP', gQ'⟩, ⟨gA', gB'⟩⟩ := h'
  refine ⟨P * P', Q' * Q, P * A' * Q + A, Q' * B * P' + B', ⟨?_, ?_⟩,
    ⟨mul_mul_add_one hP hQ hA hA', mul_mul_add_one hQ' hP' hB' hB⟩, ⟨gP.mul gP', gQ'.mul gQ⟩,
    ⟨((gP.mul gA').mul gQ).add gA, ((gQ'.mul gB).mul gP').add gB'⟩⟩
  · rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP', Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hQ', Matrix.mul_assoc, hQ, Matrix.mul_assoc]

/-- Complexes that differ in the names of the basis elements are homotopy equivalent. -/
theorem homotopyEquivalent_of_equiv (e : C.Gen ≃ C'.Gen)
    (hM : ∀ g, C'.maslov (e g) = C.maslov g) (hA : ∀ g, C'.alexander (e g) = C.alexander g)
    (hd : ∀ g h, C'.coefficient (e g) (e h) = C.coefficient g h) : HomotopyEquivalent C C' := by
  have key : ∀ {D D' : BigradedVComplex w} (ε : D.Gen ≃ D'.Gen),
      (∀ g, D'.maslov (ε g) = D.maslov g) → (∀ g, D'.alexander (ε g) = D.alexander g) →
        (∀ g h, D'.coefficient (ε g) (ε h) = D.coefficient g h) →
        D.matrix * ε.toPEquiv.toMatrix = ε.toPEquiv.toMatrix * D'.matrix ∧
          IsGradedMatrix D D' 0 ε.toPEquiv.toMatrix := by
    intro D D' ε hM hA hd
    refine ⟨?_, fun g h n hn => ?_⟩
    · rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
      refine Matrix.ext fun g h => ?_
      simp only [Matrix.submatrix_apply, id_eq, matrix, Matrix.of_apply]
      rw [← hd, ε.apply_symm_apply]
    · rw [PEquiv.toMatrix_apply] at hn
      split_ifs at hn with hgh
      · obtain rfl : ε g = h := by simpa using hgh
        rw [coeff_one] at hn
        obtain rfl : n = 0 := by
          by_contra h0
          exact hn (if_neg h0)
        simp [hM, hA]
      · exact absurd (coeff_zero n) hn
  obtain ⟨h1, h2⟩ := key e hM hA hd
  obtain ⟨h3, h4⟩ := key e.symm (fun g => by rw [← hM, e.apply_symm_apply])
    (fun g => by rw [← hA, e.apply_symm_apply])
    (fun g h => by rw [← hd, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨_, _, 0, 0, ⟨h1, h3⟩, ⟨?_, ?_⟩, ⟨h2, h4⟩,
    ⟨isGradedMatrix_zero 1, isGradedMatrix_zero 1⟩⟩ <;>
  · rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    simp [matrix_add_self]

end BorderedKnot.BigradedVComplex
