import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear algebra of the `S`-matrix

The numerical content of Etingof–Gelaki–Nikshych–Ostrik, Sections 8.13 and 8.14.  On a finite
label set `I` we are given structure constants `N : I → I → I → ℕ` (`N x y z` is the multiplicity
of `z` in the product of `x` and `y`), a duality `dual : I → I`, a unit label `one : I`, a square
matrix `S` and a function `d : I → k`.  From the relation
`S x y * S x z = d x * ∑ w, N y z w * S x w` (formula (8.49)) and the elementary symmetries of
`N`, `S` and `d` we derive, when `S` is invertible, the value of `S * S` (Proposition 8.14.2), the
Verlinde formula (Corollary 8.14.4) and the diagonalisation of the fusion matrices
(Corollary 8.14.5).

The file starts with the orthogonality relation between two distinct functions that are
multiplicative for `N` (Lemma 8.14.1): a function `χ : I → k` is multiplicative for `N` when
`χ x * χ y = ∑ z, N x y z * χ z`.
-/

namespace ModularData

open Finset Matrix

section Characters

variable {I k : Type*} [Fintype I] [Field k]

/-- Orthogonality of characters of a commutative fusion rule with Frobenius reciprocity: if
`χ₁ ≠ χ₂` are multiplicative for the structure constants `N`, then
`∑ x, χ₁ x * χ₂ (dual x) = 0`. -/
theorem sum_mul_dual_eq_zero_of_ne {N : I → I → I → ℕ} {dual : I → I}
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    {χ₁ χ₂ : I → k}
    (h₁ : ∀ x y, χ₁ x * χ₁ y = ∑ z, (N x y z : k) * χ₁ z)
    (h₂ : ∀ x y, χ₂ x * χ₂ y = ∑ z, (N x y z : k) * χ₂ z)
    (hne : χ₁ ≠ χ₂) :
    ∑ x, χ₁ x * χ₂ (dual x) = 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have key : χ₂ y * ∑ x, χ₁ x * χ₂ (dual x) = χ₁ y * ∑ x, χ₁ x * χ₂ (dual x) := by
    have e₂ : χ₂ y * ∑ x, χ₁ x * χ₂ (dual x)
        = ∑ x, ∑ w, χ₁ x * ((N y (dual x) w : k) * χ₂ w) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, h₂, mul_sum]
    have e₁ : χ₁ y * ∑ x, χ₁ x * χ₂ (dual x)
        = ∑ x, ∑ w, χ₁ x * ((N y (dual w) x : k) * χ₂ w) := by
      rw [mul_sum]
      calc ∑ x, χ₁ y * (χ₁ x * χ₂ (dual x))
          = ∑ x, ∑ w, (N y x w : k) * χ₁ w * χ₂ (dual x) := by
            refine sum_congr rfl fun x _ => ?_
            rw [← mul_assoc, h₁, sum_mul]
        _ = ∑ w, ∑ x, (N y x w : k) * χ₁ w * χ₂ (dual x) := sum_comm
        _ = ∑ w, ∑ x, (N y (dual x) w : k) * χ₁ w * χ₂ (dual (dual x)) := by
            refine sum_congr rfl fun w _ => ?_
            exact (Equiv.sum_comp hdual.toPerm
              fun x => (N y x w : k) * χ₁ w * χ₂ (dual x)).symm
        _ = ∑ x, ∑ w, χ₁ x * ((N y (dual w) x : k) * χ₂ w) := by
            refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
            rw [hdual x]
            ring
    rw [e₁, e₂]
    refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
    have : N y (dual x) w = N y (dual w) x := by
      rw [hfrob y (dual x) w, hdual x, hfrob y (dual w) x, hdual w, hcomm]
    rw [this]
  have h0 : (χ₂ y - χ₁ y) * ∑ x, χ₁ x * χ₂ (dual x) = 0 := by
    rw [sub_mul, key, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hy
  · exact h

end Characters

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

omit [DecidableEq I] in
/-- The functions `y ↦ S x y / d x` are multiplicative for the structure constants. -/
theorem div_mul_div_eq_sum
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hd : ∀ x, d x ≠ 0) (x y z : I) :
    S x y / d x * (S x z / d x) = ∑ w, (N y z w : k) * (S x w / d x) := by
  have hx := hd x
  rw [div_mul_div_comm, hS x y z]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  field_simp

omit [DecidableEq I] in
/-- The function `d` is multiplicative for the structure constants. -/
theorem dim_mul_dim_eq_sum
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (hd1 : d one = 1) (y z : I) :
    d y * d z = ∑ w, (N y z w : k) * d w := by
  have h := hS one y z
  simp only [hsymm one, hone, hd1, one_mul] at h
  exact h

/-- If `S` is invertible, the rows of `S`, divided by nonzero scalars, are pairwise distinct. -/
theorem injective_div_of_isUnit_det (hdet : IsUnit S.det) (hd : ∀ x, d x ≠ 0) :
    Function.Injective fun x y => S x y / d x := by
  intro x x' h
  by_contra hne
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr hdet)
  have hv : (Pi.single x (d x)⁻¹ - Pi.single x' (d x')⁻¹ : I → k) ᵥ* S = (0 : I → k) ᵥ* S := by
    ext y
    have hy : S x y / d x = S x' y / d x' := congrFun h y
    simp only [Matrix.sub_vecMul, Matrix.single_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.zero_vecMul, Pi.zero_apply, Matrix.row_apply]
    rw [div_eq_inv_mul, div_eq_inv_mul] at hy
    rw [hy, sub_self]
  have h0 := congrFun (hinj hv) x
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at h0
  rw [Pi.single_eq_of_ne hne, sub_zero] at h0
  exact inv_ne_zero (hd x) h0

/-- For invertible `S`, the sum `∑ x, d x * S x w` vanishes unless `w` is the unit label, where
it equals `∑ x, d x ^ 2`. -/
theorem sum_dim_mul_S (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (w : I) :
    ∑ x, d x * S x w = if w = one then ∑ x, d x ^ 2 else 0 := by
  split_ifs with hw
  · subst hw
    exact sum_congr rfl fun x _ => by rw [hone, sq]
  · have hne : (fun y => S w y / d w) ≠ fun y => S one y / d one := fun h =>
      hw (injective_div_of_isUnit_det hdet hd h)
    have h0 := sum_mul_dual_eq_zero_of_ne hdual hfrob hcomm
      (div_mul_div_eq_sum hS hd w) (div_mul_div_eq_sum hS hd one) hne
    have h1 : ∑ x, d x * S x w = d w * ∑ x, S w x / d w * (S one (dual x) / d one) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hw' := hd w
      rw [hsymm one, hone, hddual, hd1, hsymm x w]
      field_simp
    rw [h1, h0, mul_zero]

/-- The square of an invertible `S`-matrix (Proposition 8.14.2): the `(y, z)` entry of `S * S`
is `∑ x, d x ^ 2` when `y = dual z`, and `0` otherwise. -/
theorem S_mul_S_apply (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (y z : I) :
    (S * S) y z = if y = dual z then ∑ x, d x ^ 2 else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hyz
  · subst hyz
    calc ∑ x, S (dual z) x * S x z
        = ∑ x, ∑ w, (N (dual z) z w : k) * (d x * S x w) := by
          refine sum_congr rfl fun x _ => ?_
          rw [hsymm (dual z) x, hS x (dual z) z, mul_sum]
          exact sum_congr rfl fun w _ => by ring
      _ = ∑ w, (N (dual z) z w : k) * ∑ x, d x * S x w := by
          rw [sum_comm]
          exact sum_congr rfl fun w _ => by rw [mul_sum]
      _ = ∑ w, (N (dual z) z w : k) * if w = one then ∑ x, d x ^ 2 else 0 := by
          refine sum_congr rfl fun w _ => ?_
          rw [sum_dim_mul_S hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 w]
      _ = ∑ x, d x ^ 2 := by
          have h1 : N (dual z) z one = 1 := by
            have := hN1 (dual z)
            rwa [hdual z] at this
          simp [h1]
  · have hne : (fun x => S y x / d y) ≠ fun x => S (dual z) x / d (dual z) := fun h =>
      hyz (injective_div_of_isUnit_det hdet hd h)
    have h0 := sum_mul_dual_eq_zero_of_ne hdual hfrob hcomm
      (div_mul_div_eq_sum hS hd y) (div_mul_div_eq_sum hS hd (dual z)) hne
    have h1 : ∑ x, S y x * S x z
        = d y * d (dual z) * ∑ x, S y x / d y * (S (dual z) (dual x) / d (dual z)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hy' := hd y
      have hz' := hd (dual z)
      rw [hSdual z x, hsymm z x]
      field_simp
    rw [h1, h0, mul_zero]

/-- The global dimension `∑ x, d x ^ 2` is nonzero when `S` is invertible. -/
theorem sum_dim_sq_ne_zero (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    ∑ x, d x ^ 2 ≠ 0 := by
  intro h0
  have hSS : S * S = 0 := by
    ext y z
    rw [S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1, h0]
    simp
  have : IsUnit (S * S).det := by
    rw [Matrix.det_mul]
    exact hdet.mul hdet
  rw [hSS] at this
  have hI : Nonempty I := ⟨one⟩
  rw [Matrix.det_zero] at this
  exact not_isUnit_zero this

/-- The Verlinde formula (Corollary 8.14.4, formula (8.54)). -/
theorem verlinde (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (y z w : I) :
    ∑ x, S x y * S x z * S x (dual w) / d x = (∑ x, d x ^ 2) * (N y z w : k) := by
  calc ∑ x, S x y * S x z * S x (dual w) / d x
      = ∑ x, ∑ u, (N y z u : k) * (S u x * S x (dual w)) := by
        refine sum_congr rfl fun x _ => ?_
        have hx := hd x
        have h1 : S x y * S x z * S x (dual w) / d x
            = (∑ u, (N y z u : k) * S x u) * S x (dual w) := by
          rw [hS x y z]
          field_simp
        rw [h1, sum_mul]
        exact sum_congr rfl fun u _ => by rw [hsymm u x, mul_assoc]
    _ = ∑ u, (N y z u : k) * (S * S) u (dual w) := by
        rw [sum_comm]
        exact sum_congr rfl fun u _ => by rw [Matrix.mul_apply, mul_sum]
    _ = (∑ x, d x ^ 2) * (N y z w : k) := by
        simp_rw [S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1,
          hdual w]
        simp [mul_comm]

/-- The `S`-matrix intertwines the fusion matrix of `y`, with entry `N y z w` in position
`(w, z)`, and the diagonal matrix of the values `S x y / d x` (formula (8.49) in matrix form). -/
theorem S_mul_fusionMatrix
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hd : ∀ x, d x ≠ 0) (y : I) :
    S * Matrix.of (fun w z => (N y z w : k)) = Matrix.diagonal (fun x => S x y / d x) * S := by
  ext x z
  have hx := hd x
  rw [Matrix.mul_apply, Matrix.diagonal_mul, div_mul_eq_mul_div, hS x y z,
    mul_div_cancel_left₀ _ hx]
  exact sum_congr rfl fun w _ => by rw [Matrix.of_apply, mul_comm]

/-- An invertible `S`-matrix diagonalises the fusion matrices (Corollary 8.14.5). -/
theorem S_mul_fusionMatrix_mul_inv (hdet : IsUnit S.det)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hd : ∀ x, d x ≠ 0) (y : I) :
    S * Matrix.of (fun w z => (N y z w : k)) * S⁻¹ = Matrix.diagonal (fun x => S x y / d x) := by
  rw [S_mul_fusionMatrix hS hd y, Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]

end ModularData
