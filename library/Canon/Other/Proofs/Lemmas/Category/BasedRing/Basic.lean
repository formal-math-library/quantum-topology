import Canon.Other.Proofs.Category.BasedRing.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Elementary properties of based rings

The functional `τ` is a trace fixed by the involution, `1` is the sum of the basis elements on
which `τ` is `1`, structure constants are cyclically symmetric, and in a fusion ring a product of
two basis elements is never zero.
-/

noncomputable section

namespace Canon.IsBasedInvolution

open Module

variable {ι A : Type*} [Ring A] {b : Basis ι ℤ A} {σ : ι → ι}

/-- The linear extension of an involution of the index set. -/
abbrev starMap (b : Basis ι ℤ A) (σ : ι → ι) : A →ₗ[ℤ] A :=
  b.constr ℤ fun k => b (σ k)

theorem constr_constr (h : IsBasedInvolution b σ) (x : A) : starMap b σ (starMap b σ x) = x := by
  have key : (starMap b σ).comp (starMap b σ) = LinearMap.id :=
    b.ext fun i => by simp [h.involutive i]
  exact LinearMap.congr_fun key x

theorem constr_mul_rev (h : IsBasedInvolution b σ) (x y : A) :
    starMap b σ (x * y) = starMap b σ y * starMap b σ x := by
  have key : (LinearMap.mul ℤ A).compr₂ (starMap b σ) =
      (LinearMap.mul ℤ A).flip.compl₁₂ (starMap b σ) (starMap b σ) :=
    LinearMap.ext_basis b b fun i j => by simpa using h.constr_mul i j
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

theorem constr_one (h : IsBasedInvolution b σ) : starMap b σ 1 = 1 := by
  have key : ∀ x, starMap b σ 1 * x = x := fun x => by
    conv_lhs => rw [← h.constr_constr x]
    rw [← h.constr_mul_rev, mul_one, h.constr_constr]
  simpa using key 1

theorem repr_constr (h : IsBasedInvolution b σ) (x : A) (i : ι) :
    b.repr (starMap b σ x) (σ i) = b.repr x i := by
  classical
  have key : (b.coord (σ i)).comp (starMap b σ) = b.coord i :=
    b.ext fun j => by simp [Finsupp.single_apply, h.involutive.injective.eq_iff]
  simpa using LinearMap.congr_fun key x

/-- The involution fixes the set of basis elements occurring in `1`. -/
theorem repr_one_dual (h : IsBasedInvolution b σ) (i : ι) : b.repr 1 (σ i) = b.repr 1 i := by
  simpa [h.constr_one] using h.repr_constr 1 i

theorem unitTrace_constr (h : IsBasedInvolution b σ) (x : A) :
    unitTrace b (starMap b σ x) = unitTrace b x := by
  classical
  have key : (unitTrace b).comp (starMap b σ) = unitTrace b :=
    b.ext fun i => by simp [unitTrace_apply, h.repr_one_dual]
  exact LinearMap.congr_fun key x

/-- `τ` is a trace. -/
theorem unitTrace_mul_comm (h : IsBasedInvolution b σ) (x y : A) :
    unitTrace b (x * y) = unitTrace b (y * x) := by
  classical
  have key : (LinearMap.mul ℤ A).compr₂ (unitTrace b) =
      (LinearMap.mul ℤ A).flip.compr₂ (unitTrace b) := by
    refine LinearMap.ext_basis b b fun i j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, LinearMap.flip_apply,
      h.unitTrace_mul]
    have : i = σ j ↔ j = σ i :=
      ⟨fun hij => by rw [hij, h.involutive j], fun hij => by rw [hij, h.involutive i]⟩
    simp only [this]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The coefficients of `1` are `0` or `1`; hence `1` is the sum of the basis elements in it. -/
theorem repr_one_of_ne_zero (h : IsBasedInvolution b σ) {i : ι} (hi : b.repr 1 i ≠ 0) :
    b.repr 1 i = 1 := by
  classical
  have := h.unitTrace_mul_dual 1 i
  rw [one_mul, unitTrace_apply, h.repr_one_dual, if_pos hi] at this
  exact this.symm

/-- `1` is the sum of the basis elements which occur in it.

-/
theorem one_eq_sum (h : IsBasedInvolution b σ) : (1 : A) = ∑ i ∈ (b.repr 1).support, b i := by
  conv_lhs => rw [← b.linearCombination_repr 1, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [h.repr_one_of_ne_zero (Finsupp.mem_support_iff.1 hi), one_smul]

theorem repr_mul_eq_unitTrace (h : IsBasedInvolution b σ) (i j k : ι) :
    b.repr (b i * b j) k = unitTrace b (b i * b j * b (σ k)) :=
  (h.unitTrace_mul_dual _ _).symm

/-- Cyclic symmetry of the structure constants `c i j k*`. -/
theorem repr_mul_cyclic (h : IsBasedInvolution b σ) (i j k : ι) :
    b.repr (b i * b j) (σ k) = b.repr (b j * b k) (σ i) := by
  rw [h.repr_mul_eq_unitTrace, h.repr_mul_eq_unitTrace, h.involutive, h.involutive,
    h.unitTrace_mul_comm (b j * b k) (b i), mul_assoc]

/-- Left multiplication by the dual basis element is the transpose of left multiplication. -/
theorem repr_dual_mul (h : IsBasedInvolution b σ) (i j k : ι) :
    b.repr (b (σ i) * b k) j = b.repr (b i * b j) k := by
  rw [h.repr_mul_eq_unitTrace, h.repr_mul_eq_unitTrace, ← h.unitTrace_constr]
  simp only [h.constr_mul_rev, Basis.constr_basis, h.involutive i, h.involutive j]
  rw [← mul_assoc, h.unitTrace_mul_comm, mul_assoc]

theorem repr_mul_dual_one (h : IsBasedInvolution b σ) {e : ι} (he : b e = 1) (i : ι) :
    b.repr (b i * b (σ i)) e = 1 := by
  classical
  have hfix : b (σ e) = 1 := by
    have := h.constr_one
    rwa [← he, Basis.constr_basis, he] at this
  rw [h.repr_mul_eq_unitTrace, hfix, mul_one, h.unitTrace_mul, h.involutive, if_pos rfl]

/-- In a unital based ring no product of two basis elements is zero. -/
theorem mul_ne_zero (h : IsBasedInvolution b σ) (hb : IsZPlusBasis b) {e : ι} (he : b e = 1)
    (i j : ι) : b i * b j ≠ 0 := by
  intro hzero
  set x := b (σ i) * b i
  set y := b j * b (σ j)
  have hxy : x * y = 0 := by
    rw [show x * y = b (σ i) * (b i * b j) * b (σ j) by simp only [x, y, mul_assoc], hzero,
      mul_zero, zero_mul]
  have hfix : σ e = e := by
    have := h.constr_one
    rw [← he, Basis.constr_basis] at this
    exact b.injective this
  have hsum : unitTrace b (x * y) = (b.repr y).sum fun m r => r * b.repr x (σ m) := by
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    conv_lhs => rw [← h.involutive m]
    exact h.unitTrace_mul_dual x (σ m)
  have hxe : b.repr x e = 1 := by
    simpa [x, h.involutive i] using h.repr_mul_dual_one he (σ i)
  have hye : b.repr y e = 1 := h.repr_mul_dual_one he j
  have hle : (1 : ℤ) ≤ (b.repr y).sum fun m r => r * b.repr x (σ m) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun m => b.repr y m * b.repr x (σ m))
      (fun m _ => mul_nonneg (hb _ _ _) (hb _ _ _))
      (Finsupp.mem_support_iff.2 (show b.repr y e ≠ 0 by simp [hye])))
    simp [hye, hfix, hxe]
  rw [← hsum, hxy, map_zero] at hle
  exact absurd hle (by decide)

end Canon.IsBasedInvolution
