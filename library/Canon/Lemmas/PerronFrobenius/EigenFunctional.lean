import Canon.Lemmas.PerronFrobenius.UnitalBased
import Canon.Lemmas.PerronFrobenius.ZPlusRing

/-!
# Non-negative eigenfunctionals of right multiplication

In a transitive ring `A` with a finite `ℤ₊`-basis `b`, let `g` be an element with coordinates
`≥ 0` whose powers contain every basis element, and let `φ : A →+ ℝ` be an additive map with
values `≥ 0` on the basis such that `φ (x * g) = lam * φ x` for all `x`. Then `φ` is a multiple
of the Frobenius–Perron dimension: `φ x = φ 1 * FPdim b x`.

This is the uniqueness half of the Frobenius–Perron theorem, for the transpose of the matrix of
right multiplication by `g`. The proof pairs `φ` with a regular vector, which gives
`lam = FPdim b g` unless `φ = 0`, subtracts the largest multiple of `FPdim b` that leaves the
values on the basis `≥ 0`, and spreads the zero of the difference over the basis along the
products `b i * g ^ n`.

## Main results

* `ZPlusRingB.repr_pow_nonneg`: powers of elements with coordinates `≥ 0`.
* `ZPlusRingB.eq_mul_FPdim_of_map_mul_right`: the uniqueness statement.
-/

open Module

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- An additive map to the reals on a ring with a finite `ℤ`-basis is the combination of its
values on the basis with the coordinates as coefficients. -/
theorem addMonoidHom_eq_sum [Fintype ι] (b : Basis ι ℤ A) (φ : A →+ ℝ) (x : A) :
    φ x = ∑ i, (b.repr x i : ℝ) * φ (b i) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

/-- The coordinates of a product `b i * y` in terms of the coordinates of `y` and of the
products of basis elements. -/
theorem repr_basis_mul_eq_sum [Fintype ι] (b : Basis ι ℤ A) (i : ι) (y : A) (k : ι) :
    b.repr (b i * y) k = ∑ j, b.repr y j * b.repr (b i * b j) k := by
  conv_lhs => rw [← b.sum_repr y]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

/-- In a ring with a `ℤ₊`-basis in which `1` has coordinates `≥ 0`, the powers of an element
with coordinates `≥ 0` have coordinates `≥ 0`. -/
theorem repr_pow_nonneg (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (h1 : ∀ i, 0 ≤ b.repr 1 i) {g : A} (hg : ∀ i, 0 ≤ b.repr g i) (n : ℕ) (k : ι) :
    0 ≤ b.repr (g ^ n) k := by
  induction n generalizing k with
  | zero => rw [pow_zero]; exact h1 k
  | succ n ih => rw [pow_succ]; exact repr_mul_nonneg b hb ih hg k

/-- **Uniqueness of the non-negative eigenfunctional.** In a transitive ring with a finite
`ℤ₊`-basis `b` in which `1` has coordinates `≥ 0`, let `g` have coordinates `≥ 0` and let every
basis element occur in some power of `g`. An additive map `φ` to the reals with values `≥ 0` on
the basis and `φ (x * g) = lam * φ x` for all `x` is `φ 1` times the Frobenius–Perron
dimension. -/
theorem eq_mul_FPdim_of_map_mul_right [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (h1 : ∀ i, 0 ≤ b.repr 1 i) {g : A}
    (hg : ∀ i, 0 ≤ b.repr g i) (hgen : ∀ j, ∃ n : ℕ, b.repr (g ^ n) j ≠ 0) (φ : A →+ ℝ)
    (hφ : ∀ i, 0 ≤ φ (b i)) {lam : ℝ} (hlam : ∀ x, φ (x * g) = lam * φ x) (x : A) :
    φ x = φ 1 * FPdim b x := by
  classical
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := subsingleton_of_isEmpty b
    rw [Subsingleton.elim x 0, map_zero, map_zero, mul_zero]
  -- the case `φ = 0`
  by_cases hzero : ∀ i, φ (b i) = 0
  · have h0 : ∀ y, φ y = 0 := fun y => by
      rw [addMonoidHom_eq_sum b φ y]
      exact Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]
    rw [h0 x, h0 1, zero_mul]
  -- pairing with a regular vector: `lam = FPdim b g`
  obtain ⟨r, hr, -, -, hrR⟩ := exists_regular_vector b hb ht
  have hP : 0 < ∑ i, r i * φ (b i) := by
    push Not at hzero
    obtain ⟨i, hi⟩ := hzero
    have h : 0 < r i * φ (b i) := mul_pos (hr i) (lt_of_le_of_ne (hφ i) (Ne.symm hi))
    exact lt_of_lt_of_le h
      (Finset.single_le_sum (fun j _ => mul_nonneg (hr j).le (hφ j)) (Finset.mem_univ i))
  have hA : lam = FPdim b g := by
    have e1 : ∑ j, r j * φ (b j * g) = lam * ∑ j, r j * φ (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hlam]
      ring
    have e2 : ∑ j, r j * φ (b j * g) = FPdim b g * ∑ i, r i * φ (b i) := by
      have h : ∀ j, φ (b j * g) = ∑ i, rightMulReal b g i j * φ (b i) := fun j => by
        rw [addMonoidHom_eq_sum b φ (b j * g)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rightMulReal_apply]
      simp_rw [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun (hrR g) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      calc ∑ j, r j * (rightMulReal b g i j * φ (b i))
          = (∑ j, rightMulReal b g i j * r j) * φ (b i) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = FPdim b g * (r i * φ (b i)) := by rw [hi]; ring
    exact mul_right_cancel₀ hP.ne' (e1.symm.trans e2)
  -- the largest multiple of `FPdim b` below `φ`
  have hdpos : ∀ i, 0 < FPdim b (b i) := fun i => FPdim_basis_pos b hb ht i
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ
    (fun i => φ (b i) / FPdim b (b i)) Finset.univ_nonempty
  set c : ℝ := φ (b i0) / FPdim b (b i0) with hc
  let ψ : A →+ ℝ := φ - (AddMonoidHom.mulLeft c).comp (FPdim b)
  have hψ : ∀ y, ψ y = φ y - c * FPdim b y := fun y => rfl
  have hψnn : ∀ i, 0 ≤ ψ (b i) := fun i => by
    rw [hψ]
    have h := hi0 i (Finset.mem_univ i)
    rw [le_div_iff₀ (hdpos i)] at h
    linarith
  have hψ0 : ψ (b i0) = 0 := by
    rw [hψ, hc, div_mul_cancel₀ _ (hdpos i0).ne', sub_self]
  have hψg : ∀ y, ψ (y * g) = FPdim b g * ψ y := fun y => by
    rw [hψ, hψ, hlam, hA, FPdim_mul b hb ht]
    ring
  have hpow : ∀ n : ℕ, ψ (b i0 * g ^ n) = 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one, hψ0]
    | succ n ih => rw [pow_succ, ← mul_assoc, hψg, ih, mul_zero]
  -- the zero at `i0` spreads over the basis
  have hall : ∀ j, ψ (b j) = 0 := by
    intro j
    obtain ⟨k, hk⟩ := (ht i0 j).1
    obtain ⟨n, hn⟩ := hgen k
    have hgn : ∀ i, 0 ≤ b.repr (g ^ n) i := repr_pow_nonneg b hb h1 hg n
    have hsum := addMonoidHom_eq_sum b ψ (b i0 * g ^ n)
    rw [hpow n] at hsum
    have hcoef : ∀ i, 0 ≤ b.repr (b i0 * g ^ n) i := fun i => by
      rw [repr_basis_mul_eq_sum]
      exact Finset.sum_nonneg fun k' _ => mul_nonneg (hgn k') (hb i0 k' i)
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ (b.repr (b i0 * g ^ n) i : ℝ) * ψ (b i) := fun i _ =>
      mul_nonneg (by exact_mod_cast hcoef i) (hψnn i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum.symm j (Finset.mem_univ j)
    have hpos : 0 < b.repr (b i0 * g ^ n) j := by
      rw [repr_basis_mul_eq_sum]
      have hk' : 0 < b.repr (g ^ n) k * b.repr (b i0 * b k) j :=
        mul_pos (lt_of_le_of_ne (hgn k) (Ne.symm hn)) (lt_of_le_of_ne (hb i0 k j) (Ne.symm hk))
      exact lt_of_lt_of_le hk'
        (Finset.single_le_sum (fun k' _ => mul_nonneg (hgn k') (hb i0 k' j)) (Finset.mem_univ k))
    rcases mul_eq_zero.1 hj with h | h
    · exact absurd (by exact_mod_cast h) hpos.ne'
    · exact h
  have hfin : ∀ y, φ y = c * FPdim b y := fun y => by
    have h := addMonoidHom_ext_basis b (f := ψ) (g := 0) (fun i => by rw [hall]; rfl) y
    rw [hψ, AddMonoidHom.zero_apply] at h
    linarith
  rw [hfin x, hfin 1, FPdim_one b hb ht, mul_one]

end ZPlusRingB
