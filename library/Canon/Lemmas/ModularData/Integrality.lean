import Canon.Lemmas.ModularData.SMatrix
import Canon.Lemmas.ModularData.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integrality of the values of fusion characters

A function `χ : I → k` that is multiplicative for the structure constants `N : I → I → I → ℕ` of a
fusion rule, and not identically zero, takes values integral over `ℤ`: each `χ x` is an eigenvalue
of the integer matrix `(N x y z)_{y,z}` (Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.13.11 (ii)).
For an invertible `S`-matrix this gives the integrality of `(∑ x, d x ^ 2) / d m ^ 2`
(Proposition 8.14.6).

## Non-vanishing of the global dimension in characteristic zero

Let `d : I → k` be multiplicative for the structure constants of a commutative fusion rule with
Frobenius reciprocity, invariant under the duality and equal to `1` at the unit label.  Over a
field `k` of characteristic zero the global dimension `∑ x, d x ^ 2` is nonzero: under any
embedding of `ℚ(d)` in `ℂ` the numbers `d x` become real, so the sum becomes a positive real
number (Etingof–Gelaki–Nikshych–Ostrik, Theorem 7.21.12 and Theorem 8.17.4 (iii), for a spherical
structure).
-/

namespace ModularData

section Values

open Finset Matrix Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

omit [DecidableEq I] in
/-- The values of a nonzero function that is multiplicative for the structure constants are
integral over `ℤ` (Proposition 8.13.11 (ii)). -/
theorem isIntegral_of_mul_eq_sum {χ : I → k}
    (h : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (hne : χ ≠ 0) (x : I) :
    IsIntegral ℤ (χ x) := by
  classical
  let A : Matrix I I ℤ := Matrix.of fun y z => (N x y z : ℤ)
  have hker : (Matrix.scalar I (χ x) - A.map (Int.castRingHom k)) *ᵥ χ = 0 := by
    rw [Matrix.sub_mulVec, sub_eq_zero]
    ext y
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, h x y]
    simp [Matrix.mulVec, dotProduct, A]
  have hdet : (Matrix.scalar I (χ x) - A.map (Int.castRingHom k)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨χ, hne, hker⟩
  refine ⟨A.charpoly, Matrix.charpoly_monic A, ?_⟩
  rw [algebraMap_int_eq, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, hdet]

omit [DecidableEq I] in
/-- The values of `d` are integral over `ℤ`. -/
theorem isIntegral_dim
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (hd1 : d one = 1) (x : I) :
    IsIntegral ℤ (d x) := by
  refine isIntegral_of_mul_eq_sum (dim_mul_dim_eq_sum hS hsymm hone hd1) ?_ x
  intro h0
  have h1 := congrFun h0 one
  rw [hd1] at h1
  exact one_ne_zero h1

omit [DecidableEq I] in
/-- The values `S x y / d x` are integral over `ℤ` (Proposition 8.13.11 (ii)). -/
theorem isIntegral_S_div_dim
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hone : ∀ x, S x one = d x) (hd : ∀ x, d x ≠ 0) (x y : I) :
    IsIntegral ℤ (S x y / d x) := by
  refine isIntegral_of_mul_eq_sum (χ := fun y => S x y / d x) (div_mul_div_eq_sum hS hd x) ?_ y
  intro h0
  have h1 : S x one / d x = 0 := congrFun h0 one
  rw [hone, div_self (hd x)] at h1
  exact one_ne_zero h1

/-- For an invertible `S`-matrix, `(∑ x, d x ^ 2) / d m ^ 2` is integral over `ℤ`
(Proposition 8.14.6). -/
theorem isIntegral_sum_dim_sq_div_sq (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (m : I) :
    IsIntegral ℤ ((∑ x, d x ^ 2) / d m ^ 2) := by
  have h1 : (S * S) m (dual m) = ∑ x, d x ^ 2 := by
    rw [S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1,
      if_pos (hdual m).symm]
  have h2 : (∑ x, d x ^ 2) / d m ^ 2 = ∑ y, S m y / d m * (S m (dual y) / d m) := by
    rw [← h1, Matrix.mul_apply, sum_div]
    refine sum_congr rfl fun y _ => ?_
    have h3 : S y (dual m) = S m (dual y) := by
      have h4 := hSdual m (dual y)
      rw [hdual y] at h4
      rw [hsymm y (dual m), h4]
    rw [h3, div_mul_div_comm, sq]
  rw [h2]
  exact IsIntegral.sum _ fun y _ =>
    (isIntegral_S_div_dim hS hone hd m y).mul (isIntegral_S_div_dim hS hone hd m (dual y))

end Values

section GlobalDimension

open Finset
open scoped ComplexConjugate

variable {I k : Type*} [Fintype I] [Field k] [CharZero k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {d : I → k}

/-- Over a field of characteristic zero the global dimension `∑ x, d x ^ 2` does not vanish. -/
theorem sum_dim_sq_ne_zero_of_charZero
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    ∑ x, d x ^ 2 ≠ 0 := by
  have hd0 : d ≠ 0 := fun h => by
    have h1 := congrFun h one
    rw [hd1] at h1
    exact one_ne_zero h1
  have hint : ∀ x, IsIntegral ℚ (d x) := fun x =>
    (isIntegral_of_mul_eq_sum hd hd0 x).tower_top
  -- the subfield generated by the values of `d`, and an embedding of it in `ℂ`
  let K : IntermediateField ℚ k := IntermediateField.adjoin ℚ (Set.range d)
  have halg : Algebra.IsAlgebraic ℚ K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨x, rfl⟩; exact hint x)
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let dK : I → K := fun x => ⟨d x, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self x)⟩
  let χ : I → ℂ := fun x => σ (dK x)
  have hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z := by
    intro x y
    have h1 : dK x * dK y = ∑ z, (N x y z : K) * dK z := by
      apply Subtype.ext
      simpa [dK] using hd x y
    simp only [χ]
    rw [← map_mul, h1, map_sum]
    exact sum_congr rfl fun z _ => by rw [map_mul, map_natCast]
  have hχ1 : χ one = 1 := by
    have h1 : dK one = 1 := Subtype.ext hd1
    simp only [χ]
    rw [h1, map_one]
  have hχ0 : χ ≠ 0 := fun h => by
    have h1 := congrFun h one
    rw [hχ1] at h1
    exact one_ne_zero h1
  have hre : ∀ x, χ x = ((χ x).re : ℂ) := by
    intro x
    have h1 := conj_apply_eq_apply_dual hdual hfrob hcomm hχ hχ0 x
    have h2 : χ (dual x) = χ x := by
      have h3 : dK (dual x) = dK x := Subtype.ext (hddual x)
      simp only [χ]
      rw [h3]
    rw [h2] at h1
    exact (Complex.conj_eq_iff_re.mp h1).symm
  have hpos : (0 : ℝ) < ∑ x, (χ x).re ^ 2 := by
    refine Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨one, Finset.mem_univ _, ?_⟩
    rw [hχ1]
    norm_num
  intro h0
  have h1 : (∑ x, dK x ^ 2 : K) = 0 := by
    apply Subtype.ext
    simpa [dK] using h0
  have h2 : ∑ x, χ x ^ 2 = 0 := by
    have h3 := congrArg σ h1
    simpa [χ, map_sum, map_pow] using h3
  have h4 : ((∑ x, (χ x).re ^ 2 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum, ← h2]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_pow, ← hre x]
  exact hpos.ne' (by exact_mod_cast h4)

end GlobalDimension

end ModularData
