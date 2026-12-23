/-
Complex valued rational functions of real coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic
import Mathlib.Analysis.Complex.Basic

/-!
# Complex rational functions in real coordinates

A complex function on a set of `σ → ℝ` is rational when, after multiplication by one real
polynomial without zeros on the set, its real and imaginary parts are polynomials.  These
functions are closed under products, inverses off their zeros, and integral powers, so the
monomials in complex coordinates with exponents of either sign are rational.

## Main definitions

* `SkeinStructure.Constructible.complexCoord`: a complex vector in real coordinates.
* `SkeinStructure.Constructible.IsRationalOn`: complex rational functions on a set.
-/

open Set MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {σ ι : Type}

/-- The complex vector with the real coordinates `z`. -/
def complexCoord (z : ι × Bool → ℝ) (i : ι) : ℂ :=
  ⟨z (i, false), z (i, true)⟩

/-- The real coordinates of a complex vector. -/
def realCoord (v : ι → ℂ) : ι × Bool → ℝ :=
  fun p => if p.2 then (v p.1).im else (v p.1).re

/-- Complex coordinates invert real ones. -/
@[simp]
theorem complexCoord_realCoord (v : ι → ℂ) : complexCoord (realCoord v) = v := by
  ext i
  simp [complexCoord, realCoord]

/-- Real coordinates invert complex ones. -/
@[simp]
theorem realCoord_complexCoord (z : ι × Bool → ℝ) : realCoord (complexCoord z) = z := by
  ext ⟨i, b⟩
  cases b <;> simp [complexCoord, realCoord]

/-- A complex function is rational on `X` when it is a quotient of polynomial real and imaginary
parts by one polynomial without zeros on `X`. -/
def IsRationalOn (φ : (σ → ℝ) → ℂ) (X : Set (σ → ℝ)) : Prop :=
  ∃ P P' Q : MvPolynomial σ ℝ, ∀ x ∈ X, eval x Q ≠ 0 ∧ (φ x).re * eval x Q = eval x P ∧
    (φ x).im * eval x Q = eval x P'

namespace IsRationalOn

variable {φ ψ : (σ → ℝ) → ℂ} {X : Set (σ → ℝ)}

/-- Rationality depends on the values on the set alone. -/
theorem congr (h : IsRationalOn φ X) (he : EqOn ψ φ X) : IsRationalOn ψ X := by
  obtain ⟨P, P', Q, h⟩ := h
  exact ⟨P, P', Q, fun x hx => he hx ▸ h x hx⟩

/-- Rationality passes to subsets. -/
theorem mono (h : IsRationalOn φ X) {Y : Set (σ → ℝ)} (hY : Y ⊆ X) : IsRationalOn φ Y := by
  obtain ⟨P, P', Q, h⟩ := h
  exact ⟨P, P', Q, fun x hx => h x (hY hx)⟩

/-- Constants are rational. -/
theorem const (c : ℂ) (X : Set (σ → ℝ)) : IsRationalOn (fun _ => c) X :=
  ⟨C c.re, C c.im, 1, fun x _ => by simp⟩

/-- Two real coordinates make a rational complex one. -/
theorem coord (X : Set (σ → ℝ)) (a b : σ) : IsRationalOn (fun x => ⟨x a, x b⟩) X :=
  ⟨MvPolynomial.X a, MvPolynomial.X b, 1, fun x _ => by simp⟩

/-- Products of rational functions are rational. -/
theorem mul (hφ : IsRationalOn φ X) (hψ : IsRationalOn ψ X) :
    IsRationalOn (fun x => φ x * ψ x) X := by
  obtain ⟨P, P', Q, h⟩ := hφ
  obtain ⟨R, R', S, h'⟩ := hψ
  refine ⟨P * R - P' * R', P * R' + P' * R, Q * S, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h x hx
  obtain ⟨k0, k1, k2⟩ := h' x hx
  simp only [map_mul, map_sub, map_add, Complex.mul_re, Complex.mul_im, ← h1, ← h2, ← k1, ← k2]
  exact ⟨mul_ne_zero h0 k0, by ring, by ring⟩

/-- Sums of rational functions are rational. -/
theorem add (hφ : IsRationalOn φ X) (hψ : IsRationalOn ψ X) :
    IsRationalOn (fun x => φ x + ψ x) X := by
  obtain ⟨P, P', Q, h⟩ := hφ
  obtain ⟨R, R', S, h'⟩ := hψ
  refine ⟨P * S + R * Q, P' * S + R' * Q, Q * S, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h x hx
  obtain ⟨k0, k1, k2⟩ := h' x hx
  simp only [map_mul, map_add, Complex.add_re, Complex.add_im, ← h1, ← h2, ← k1, ← k2]
  exact ⟨mul_ne_zero h0 k0, by ring, by ring⟩

/-- Differences of rational functions are rational. -/
theorem sub (hφ : IsRationalOn φ X) (hψ : IsRationalOn ψ X) :
    IsRationalOn (fun x => φ x - ψ x) X :=
  (hφ.add ((IsRationalOn.const (-1) X).mul hψ)).congr fun x _ => by ring

/-- Complex conjugates of rational functions are rational. -/
theorem conj (hφ : IsRationalOn φ X) : IsRationalOn (fun x => starRingEnd ℂ (φ x)) X := by
  obtain ⟨P, P', Q, h⟩ := hφ
  exact ⟨P, -P', Q, fun x hx => ⟨(h x hx).1, by simpa using (h x hx).2.1,
    by simpa using (h x hx).2.2⟩⟩

/-- The inverse of a rational function without zeros is rational. -/
theorem inv (hφ : IsRationalOn φ X) (h0 : ∀ x ∈ X, φ x ≠ 0) :
    IsRationalOn (fun x => (φ x)⁻¹) X := by
  obtain ⟨P, P', Q, h⟩ := hφ
  refine ⟨P * Q, -(P' * Q), P ^ 2 + P' ^ 2, fun x hx => ?_⟩
  obtain ⟨hQ, h1, h2⟩ := h x hx
  have hn : (φ x).re * (φ x).re + (φ x).im * (φ x).im ≠ 0 := by
    simpa [Complex.normSq_apply] using (Complex.normSq_pos.2 (h0 x hx)).ne'
  simp only [map_mul, map_add, map_pow, map_neg, ← h1, ← h2, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((φ x).re * eval x Q) ^ 2 + ((φ x).im * eval x Q) ^ 2 =
      ((φ x).re * (φ x).re + (φ x).im * (φ x).im) * eval x Q ^ 2 by ring]
    exact mul_ne_zero hn (pow_ne_zero 2 hQ)
  all_goals
    rw [div_mul_eq_mul_div, div_eq_iff hn]
    ring

/-- Finite sums of rational functions are rational. -/
theorem sum {κ : Type*} (T : Finset κ) {f : κ → (σ → ℝ) → ℂ}
    (h : ∀ i ∈ T, IsRationalOn (f i) X) : IsRationalOn (fun x => ∑ i ∈ T, f i x) X := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using IsRationalOn.const 0 X
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The zeros in `X` of a rational function form an algebraic subset of `X`. -/
theorem exists_isAlgebraic_zeros (hφ : IsRationalOn φ X) :
    ∃ B, IsAlgebraic B ∧ X ∩ {x | φ x = 0} = X ∩ B := by
  obtain ⟨P, P', Q, h⟩ := hφ
  refine ⟨{x | eval x P = 0} ∩ {x | eval x P' = 0}, IsAlgebraic.inter ⟨P, rfl⟩ ⟨P', rfl⟩, ?_⟩
  ext x
  refine and_congr_right fun hx => ?_
  obtain ⟨hQ, h1, h2⟩ := h x hx
  simp [← h1, ← h2, Complex.ext_iff, hQ]

/-- Powers of rational functions are rational. -/
theorem pow (hφ : IsRationalOn φ X) (k : ℕ) : IsRationalOn (fun x => φ x ^ k) X := by
  induction k with
  | zero => simpa using IsRationalOn.const 1 X
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hφ

/-- Integer powers of rational functions without zeros are rational. -/
theorem zpow (hφ : IsRationalOn φ X) (h0 : ∀ x ∈ X, φ x ≠ 0) (k : ℤ) :
    IsRationalOn (fun x => φ x ^ k) X := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa only [zpow_natCast] using hφ.pow n
  · simpa only [zpow_neg, zpow_natCast] using (hφ.pow n).inv fun x hx => pow_ne_zero n (h0 x hx)

/-- Finite products of rational functions are rational. -/
theorem prod {κ : Type*} (T : Finset κ) {f : κ → (σ → ℝ) → ℂ}
    (h : ∀ i ∈ T, IsRationalOn (f i) X) : IsRationalOn (fun x => ∏ i ∈ T, f i x) X := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using IsRationalOn.const 1 X
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IsRationalOn

/-- Finitely many complex rational functions have one denominator. -/
theorem exists_denominator [Finite ι] {X : Set (σ → ℝ)} {f : (σ → ℝ) → ι → ℂ}
    (h : ∀ i, IsRationalOn (fun x => f x i) X) :
    ∃ (P : ι × Bool → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ),
      (∀ x ∈ X, eval x Q ≠ 0) ∧ ∀ x ∈ X, ∀ p, realCoord (f x) p * eval x Q = eval x (P p) := by
  classical
  have := Fintype.ofFinite ι
  choose P P' Q h using h
  refine ⟨fun p => (if p.2 then P' p.1 else P p.1) * ∏ i ∈ Finset.univ.erase p.1, Q i, ∏ i, Q i,
    fun x hx => ?_, fun x hx p => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (h i x hx).1
  · obtain ⟨-, h1, h2⟩ := h p.1 x hx
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1), map_mul, map_mul]
    obtain ⟨i, b⟩ := p
    cases b <;> simp only [realCoord, Bool.false_eq_true, if_false, if_true] <;>
      [rw [← h1]; rw [← h2]] <;> ring

end SkeinStructure.Constructible

end
