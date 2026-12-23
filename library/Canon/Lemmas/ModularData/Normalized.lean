import Canon.Lemmas.ModularData.SMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The normalised `S`-matrix and the spectrum of the fusion matrices

Consequences of `Canon.Lemmas.ModularData.SMatrix` in the forms in which they are quoted:

* for the normalised matrix `D⁻¹ • S`, where `D ^ 2 = ∑ x, d x ^ 2`: the entries in the row of the
  unit label do not vanish, and the fusion multiplicities are given by the Verlinde formula
  `N a b c = ∑ x, s a x * s b x * s (dual c) x / s one x` (Rowell–Stong–Wang, formula (2.3));
* for an invertible `S` satisfying formula (8.49) of Etingof–Gelaki–Nikshych–Ostrik, the
  characteristic polynomial of the fusion matrix of `y` is `∏ x, (X - C (S x y / d x))`, so
  that its spectrum is the set of the numbers `S x y / d x`.
-/

namespace ModularData

open Finset Matrix Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

omit [Fintype I] [DecidableEq I] in
/-- The entries of the normalised `S`-matrix in the row of the unit label do not vanish. -/
theorem smul_S_one_apply_ne_zero {D : k} (hD : D ≠ 0)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (hd : ∀ x, d x ≠ 0) (x : I) :
    (D⁻¹ • S) one x ≠ 0 := by
  rw [Matrix.smul_apply, smul_eq_mul, hsymm one x, hone]
  exact mul_ne_zero (inv_ne_zero hD) (hd x)

omit [Fintype I] [DecidableEq I] in
/-- The quotients of the entries of the normalised `S`-matrix by those of the row of the unit
label are the values `S x a / d x`. -/
theorem smul_S_apply_div_smul_S_one_apply {D : k} (hD : D ≠ 0)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (a x : I) :
    (D⁻¹ • S) a x / (D⁻¹ • S) one x = S x a / d x := by
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hsymm one x, hone,
    hsymm a x, mul_div_mul_left _ _ (inv_ne_zero hD)]

/-- For an invertible `S`-matrix the functions `a ↦ s a x / s one x`, built from the normalised
matrix `s = D⁻¹ • S`, are pairwise distinct. -/
theorem injective_smul_S_div (hdet : IsUnit S.det) {D : k} (hD : D ≠ 0)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (hd : ∀ x, d x ≠ 0) :
    Function.Injective fun x a => (D⁻¹ • S) a x / (D⁻¹ • S) one x := by
  intro x x' h
  refine injective_div_of_isUnit_det hdet hd ?_
  funext a
  have h1 := congrFun h a
  simp only [smul_S_apply_div_smul_S_one_apply hD hsymm hone] at h1
  exact h1

omit [DecidableEq I] in
/-- The functions `a ↦ s a x / s one x`, built from the normalised matrix `s = D⁻¹ • S`, are
multiplicative for the structure constants. -/
theorem smul_S_div_mul_smul_S_div {D : k} (hD : D ≠ 0)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (hd : ∀ x, d x ≠ 0) (x a b : I) :
    (D⁻¹ • S) a x / (D⁻¹ • S) one x * ((D⁻¹ • S) b x / (D⁻¹ • S) one x)
      = ∑ c, (N a b c : k) * ((D⁻¹ • S) c x / (D⁻¹ • S) one x) := by
  simp only [smul_S_apply_div_smul_S_one_apply hD hsymm hone]
  exact div_mul_div_eq_sum hS hd x a b

/-- The Verlinde formula for the normalised `S`-matrix `s = D⁻¹ • S`, `D ^ 2 = ∑ x, d x ^ 2`
(Rowell–Stong–Wang, formula (2.3); Kitaev, formula (228)):
`N a b c = ∑ x, s a x * s b x * s (dual c) x / s one x`. -/
theorem verlinde_normalized (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {D : k} (hD : D ^ 2 = ∑ x, d x ^ 2) (a b c : I) :
    ∑ x, (D⁻¹ • S) a x * (D⁻¹ • S) b x * (D⁻¹ • S) (dual c) x / (D⁻¹ • S) one x
      = (N a b c : k) := by
  have hdim := sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  have hD0 : D ≠ 0 := by
    intro h
    rw [h] at hD
    exact hdim (by rw [← hD]; ring)
  have hv := verlinde hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 a b c
  have h1 : ∑ x, (D⁻¹ • S) a x * (D⁻¹ • S) b x * (D⁻¹ • S) (dual c) x / (D⁻¹ • S) one x
      = (D ^ 2)⁻¹ * ∑ x, S x a * S x b * S x (dual c) / d x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hx := hd x
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hsymm one x, hone, hsymm a x, hsymm b x, hsymm (dual c) x]
    field_simp
  rw [h1, hv, hD, inv_mul_cancel_left₀ hdim]

/-- The characteristic polynomial of the fusion matrix of `y` is `∏ x, (X - C (S x y / d x))`
when `S` is invertible: the eigenvalues of the fusion matrix are the numbers `S x y / d x`. -/
theorem charpoly_fusionMatrix (hdet : IsUnit S.det)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hd : ∀ x, d x ≠ 0) (y : I) :
    (Matrix.of (fun w z => (N y z w : k))).charpoly = ∏ x, (X - C (S x y / d x)) := by
  have h := S_mul_fusionMatrix hS hd y
  have h1 : Matrix.of (fun w z => (N y z w : k))
      = S⁻¹ * (Matrix.diagonal (fun x => S x y / d x) * S) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
  rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet,
    Matrix.mul_one, Matrix.charpoly_diagonal]

/-- The spectrum of the fusion matrix of `y` is the set of the numbers `S x y / d x`, when `S`
is invertible. -/
theorem spectrum_fusionMatrix (hdet : IsUnit S.det)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hd : ∀ x, d x ≠ 0) (y : I) :
    spectrum k (Matrix.of (fun w z => (N y z w : k))) = Set.range fun x => S x y / d x := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_fusionMatrix hdet hS hd y,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Set.mem_range]
  constructor
  · rintro ⟨x, -, hx⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
    exact ⟨x, hx.symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, Finset.mem_univ x, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    exact hx.symm

end ModularData
