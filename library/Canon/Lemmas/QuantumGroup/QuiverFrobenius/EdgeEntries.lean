/-
The entries of the relations of the quantum Weyl algebra of one arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Columns

/-!
# Entries of the equations of an edge pair

Products with the R-matrix have two terms in each entry. So the equations of an edge pair give the
exchange of any two entries.

* `QuantumGroup.QuiverFrobenius.rMat21_mul_apply`: the entries of `R₂₁ F`.
* `QuantumGroup.QuiverFrobenius.exch_same_row`, `exch_same_col`, `exch_commute`, `exch_anti`: two
  entries of one matrix.
* `QuantumGroup.QuiverFrobenius.IsEdgePair.commute_entries`, `sameIndex_row`, `sameIndex_col`,
  `sameIndex_both`: an entry of `X` and one of `D`.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N M : ℕ} {n : Type*}

theorem glRDiag_swap (i j : Fin N) : glRDiag q i j = glRDiag q j i := by
  simp [glRDiag, eq_comm]

theorem rMat21_mul_apply (F : Matrix (Fin N × Fin N) n B) (x : Fin N × Fin N) (y : n) :
    ((rMat21 q N : Matrix _ _ B) * F) x y =
      glRDiag q x.1 x.2 • F x y + glROff q x.2 x.1 • F (Prod.swap x) y := by
  have h : ((rMat21 q N : Matrix _ _ B) * F) x y =
      ((rMat q N : Matrix _ _ B) * F.submatrix Prod.swap id) (Prod.swap x) y := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => by simp
  rw [h, ← Prod.mk.eta (p := Prod.swap x), rMat_mul_apply]
  simp [glRDiag_swap q x.2 x.1, Prod.swap]

section OneMatrix

variable {q} {X : Matrix (Fin N) (Fin M) B}
  (h : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
include h

theorem exch_apply (i j : Fin N) (a b : Fin M) :
    glRDiag q i j • (X j b * X i a) + glROff q i j • (X i b * X j a) =
      glRDiag q a b • (X i a * X j b) + glROff q a b • (X i b * X j a) := by
  have h' := congrFun (congrFun h (i, j)) (a, b)
  rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply] at h'
  simpa only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, glRDiag_swap q b a] using h'

theorem exch_same_row (i : Fin N) {a b : Fin M} (hab : a < b) :
    X i a * X i b = (q : k) • (X i b * X i a) := by
  have := exch_apply h i i a b
  simpa [glRDiag, glROff, hab.ne, hab.not_gt] using this.symm

theorem exch_same_col {i j : Fin N} (hij : i < j) (a : Fin M) :
    X j a * X i a = (q : k) • (X i a * X j a) := by
  have h' := exch_apply h j i a a
  simp [glRDiag, glROff, hij.ne', hij] at h'
  have h'' : X i a * X j a = (↑q⁻¹ : k) • (X j a * X i a) := by
    linear_combination (norm := module) h'
  rw [h'', smul_smul, Units.mul_inv, one_smul]

theorem exch_commute {i j : Fin N} (hij : i < j) {a b : Fin M} (hab : a < b) :
    Commute (X j b) (X i a) := by
  have := exch_apply h i j a b
  simpa [glRDiag, glROff, hij.ne, hij.not_gt, hab.ne, hab.not_gt, commute_iff_eq] using this

theorem exch_anti {i j : Fin N} (hij : i < j) {a b : Fin M} (hab : a < b) :
    X j a * X i b = X i b * X j a + ((q : k) - ↑q⁻¹) • (X j b * X i a) := by
  have := exch_apply h j i a b
  simpa [glRDiag, glROff, hij.ne', hij, hab.ne, hab.not_gt] using this.symm

end OneMatrix

namespace IsEdgePair

variable {q} {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
include h

theorem dx_apply (i j : Fin N) (p a : Fin M) :
    glRDiag q⁻¹ i j • (D p j * X i a) +
        (if j = i then (↑q⁻¹ - (q : k)) • ∑ s ∈ Iio i, D p s * X s a else 0) =
      glRDiag q a p • (X i a * D p j) +
        (if p = a then ((q : k) - ↑q⁻¹) • ∑ t ∈ Ioi a, X i t * D t j else 0) +
          if i = j ∧ p = a then 1 else 0 := by
  have h' := congrFun (congrFun h.dx (i, p)) (a, j)
  rw [Matrix.add_apply] at h'
  erw [QuiverFrobenius.dx_apply, xd_apply] at h'
  simp only [flipMat, Matrix.of_apply, glROff, inv_inv, ite_smul, zero_smul, ← Finset.sum_filter,
    Finset.filter_gt_eq_Iio, Finset.filter_lt_eq_Ioi, ← Finset.smul_sum, eq_comm (a := a) (b := p),
    eq_comm (a := i) (b := j)] at h'
  simpa only [eq_comm (a := i) (b := j)] using h'

theorem commute_entries {i j : Fin N} (hij : i ≠ j) {a p : Fin M} (hap : a ≠ p) :
    Commute (X i a) (D p j) := by
  have := h.dx_apply i j p a
  simpa [glRDiag, hij, hij.symm, hap, hap.symm, commute_iff_eq] using this.symm

theorem sameIndex_row (i : Fin N) {a p : Fin M} (hap : a ≠ p) :
    X i a * D p i = (↑q⁻¹ : k) • (D p i * X i a) +
      (↑q⁻¹ - (q : k)) • ∑ s ∈ Iio i, D p s * X s a := by
  have := h.dx_apply i i p a
  simpa [glRDiag, hap, hap.symm] using this.symm

theorem sameIndex_col {i j : Fin N} (hij : i ≠ j) (a : Fin M) :
    D a j * X i a = (q : k) • (X i a * D a j) +
      ((q : k) - ↑q⁻¹) • ∑ t ∈ Ioi a, X i t * D t j := by
  have := h.dx_apply i j a a
  simpa [glRDiag, hij, hij.symm] using this

theorem sameIndex_both (i : Fin N) (a : Fin M) :
    (↑q⁻¹ : k) • (D a i * X i a) + (↑q⁻¹ - (q : k)) • ∑ s ∈ Iio i, D a s * X s a =
      (q : k) • (X i a * D a i) + ((q : k) - ↑q⁻¹) • ∑ t ∈ Ioi a, X i t * D t i + 1 := by
  have := h.dx_apply i i a a
  simpa [glRDiag] using this

end IsEdgePair

end QuantumGroup.QuiverFrobenius
