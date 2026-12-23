import Canon.Lemmas.QuiverSeries.RationalForm.Closure
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.ZMod.Basic

/-!
# From a sequence in quiver form to a quiver

A framing shift multiplies the `r`-th term by `((-1) ^ r * a ^ r * q ^ (r * (r - 1))) ^ f`, which
adds `f` to every entry of the matrix, so for large `f` a sequence in quiver form is the series of
a symmetric quiver with a monomial substituted for each variable.
-/

open Finset Matrix

namespace QuiverSeries

variable {K : Type*} [Field K] {q a : K}

/-- Modulo two the quadratic form of a symmetric matrix is the linear form of its diagonal. -/
theorem quadForm_parity {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    (hC : C.IsSymm) (v : ι → ℤ) :
    ((v ⬝ᵥ C *ᵥ v : ℤ) : ZMod 2) = ((∑ i, C i i * v i : ℤ) : ZMod 2) := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not _ (fun p : ι × ι => p.1 = p.2)]
  have hoff : ∑ p ∈ (univ ×ˢ univ).filter (fun p : ι × ι => ¬p.1 = p.2),
      (v p.1 : ZMod 2) * ((C p.1 p.2 : ZMod 2) * (v p.2 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) (fun p _ => rfl)
    · dsimp only
      rw [hC.apply p.1 p.2]
      exact (congrArg _ (by ring)).trans (h2 _)
    · exact (mem_filter.1 hp).2 (congrArg Prod.fst h).symm
    · simpa [eq_comm] using hp
  rw [hoff, add_zero]
  refine Finset.sum_nbij' Prod.fst (fun i => (i, i)) (fun p _ => mem_univ _)
    (fun i _ => by simp) (fun p hp => Prod.ext rfl (mem_filter.1 hp).2) (fun i _ => rfl)
    (fun p hp => ?_)
  rw [← (mem_filter.1 hp).2, mul_left_comm, hsq]

/-- Integer powers of `-1` depend only on the parity of the exponent. -/
theorem neg_one_zpow_congr_of_zmod {u v : ℤ} (h : (u : ZMod 2) = v) :
    (-1 : K) ^ u = (-1) ^ v := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u v 2).1 h
  rw [show v = u + 2 * k by push_cast at hk; omega, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    zpow_mul]
  simp

/-- A sequence in quiver form is, in every large enough framing, the series of a symmetric quiver
with a signed monomial times `x` substituted for each variable. -/
theorem IsQuiverSeq.exists_quiver (hq0 : q ≠ 0) (ha : a ≠ 0) {P : ℕ → K}
    (hP : IsQuiverSeq q a P) :
    ∃ f₀ : ℤ, ∀ f, f₀ ≤ f → ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℕ) (σ : Fin m → ℕ)
      (α l : Fin m → ℤ), C.IsSymm ∧ (∀ i, σ i ≤ 1) ∧ ∀ r : ℕ,
        P r * ((-1) ^ r * a ^ r * q ^ (r * (r - 1))) ^ f =
          ∑ d ∈ piAntidiag univ r, (-q) ^ (∑ i, ∑ j, C i j * d i * d j) *
            (∏ i, ((-1) ^ σ i * a ^ α i * q ^ l i) ^ d i) /
            ∏ i, qPochhammerSelf (q ^ 2) (d i) := by
  obtain ⟨m, w, μ, ⟨S, A, E, hS, hA, hE, hμ⟩, h⟩ := hP
  obtain ⟨s, hs⟩ := hS
  obtain ⟨α, hα⟩ := hA
  obtain ⟨C, x, hC, hx⟩ := hE.exists_matrix
  refine ⟨∑ i, ∑ j, |C i j|, fun f hf => ?_⟩
  have hnn : ∀ i j, 0 ≤ C i j + f := fun i j => by
    have h1 : |C i j| ≤ ∑ i, ∑ j, |C i j| :=
      (Finset.single_le_sum (f := fun j => |C i j|) (fun j _ => abs_nonneg _) (mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (mem_univ i))
    have := neg_abs_le (C i j)
    omega
  refine ⟨m, Matrix.of fun i j => (C i j + f).toNat, fun i => ((s i + C i i) % 2).toNat,
    fun i => α i + f, fun i => x i - f, ?_, fun i => by dsimp only; omega, fun r => ?_⟩
  · ext i j; simp [Matrix.transpose_apply, hC.apply i j]
  have hfib : classFiber w (fun _ => r) = piAntidiag univ r := by
    ext d
    rw [mem_classFiber]
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true]
    have hw : ∀ s, classSum w d s = ∑ i, d i := fun s => by
      rw [classSum, Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _]
    constructor
    · intro hd; rw [← hw 0, hd]
    · intro hd; funext s; rw [hw, hd]
  have h' := h fun _ => r
  simp only at h'
  rw [h', hfib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hsum : (r : ℤ) = ∑ i, (d i : ℤ) := by
    rw [← (mem_piAntidiag.1 hd).1]; push_cast; rfl
  rw [quiverWeight, Finset.prod_inv_distrib, ← div_eq_mul_inv, div_mul_eq_mul_div]
  congr 1
  simp only [hμ, hs, hα, hx, Matrix.of_apply]
  have hr : ((r * (r - 1) : ℕ) : ℤ) = r * r - r := by
    rcases r with _ | r <;> [rfl; (push_cast [Nat.add_sub_cancel]; ring)]
  have hN : ((∑ i, ∑ j, (C i j + f).toNat * d i * d j : ℕ) : ℤ) =
      intVec d ⬝ᵥ C *ᵥ intVec d + f * ((r : ℤ) * r) := by
    push_cast
    rw [hsum, Finset.sum_mul_sum]
    simp only [dotProduct, Matrix.mulVec, intVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Int.toNat_of_nonneg (hnn i j)]
    ring
  have hprod : ∏ i, (((-1 : K) ^ ((s i + C i i) % 2).toNat * a ^ (α i + f) * q ^ (x i - f)) ^ d i) =
      (-1) ^ (∑ i, (((s i + C i i) % 2).toNat : ℤ) * d i) * a ^ (∑ i, (α i + f) * d i) *
        q ^ (∑ i, (x i - f) * d i) := by
    rw [zpow_sum (neg_ne_zero.2 one_ne_zero), zpow_sum ha, zpow_sum hq0,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, zpow_mul, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
      zpow_natCast]
  rw [hprod, ← zpow_natCast (-q), hN, neg_eq_neg_one_mul q, mul_zpow, ← zpow_natCast (-1 : K) r,
    ← zpow_natCast a r, ← zpow_natCast q, hr, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
    ← zpow_mul]
  have ea : ∑ i, (α i + f) * (d i : ℤ) = α ⬝ᵥ intVec d + r * f := by
    simp only [add_mul, Finset.sum_add_distrib, dotProduct, intVec, ← Finset.mul_sum, hsum]
    ring
  have eq' : ∑ i, (x i - f) * (d i : ℤ) = x ⬝ᵥ intVec d - r * f := by
    simp only [sub_mul, Finset.sum_sub_distrib, dotProduct, intVec, ← Finset.mul_sum, hsum]
    ring
  have hsign : ((-1 : K) ^ (s ⬝ᵥ intVec d)) * (-1) ^ ((r : ℤ) * f) =
      (-1) ^ (intVec d ⬝ᵥ C *ᵥ intVec d + f * ((r : ℤ) * r)) *
        (-1) ^ ∑ i, (((s i + C i i) % 2).toNat : ℤ) * (d i : ℤ) := by
    rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    refine neg_one_zpow_congr_of_zmod ?_
    have hpar := quadForm_parity C hC (intVec d)
    have hmod : ∀ z : ℤ, (((z % 2).toNat : ℤ) : ZMod 2) = (z : ZMod 2) := fun z => by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)]
      exact ZMod.intCast_mod z 2
    have hrr : ((r : ℤ) : ZMod 2) * (r : ℤ) = (r : ℤ) := (by decide : ∀ z : ZMod 2, z * z = z) _
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, hmod, dotProduct, intVec,
      add_mul, Finset.sum_add_distrib, hrr]
    simp only [Int.cast_mul, Int.cast_sum, dotProduct, intVec] at hpar
    linear_combination -(h2 (∑ i, (C i i : ZMod 2) * ((d i : ℤ) : ZMod 2))) - hpar
  rw [ea, eq', zpow_add₀ ha, zpow_add₀ hq0 (intVec d ⬝ᵥ C *ᵥ intVec d),
    zpow_add₀ hq0 (intVec d ⬝ᵥ C *ᵥ intVec d), zpow_sub₀ hq0, sub_mul, zpow_sub₀ hq0]
  rw [show (r : ℤ) * r * f = f * ((r : ℤ) * r) by ring]
  linear_combination (a ^ (α ⬝ᵥ intVec d) * a ^ ((r : ℤ) * f) *
    q ^ (intVec d ⬝ᵥ C *ᵥ intVec d) * q ^ (f * ((r : ℤ) * r)) * q ^ (x ⬝ᵥ intVec d) /
    q ^ ((r : ℤ) * f)) * hsign

end QuiverSeries
