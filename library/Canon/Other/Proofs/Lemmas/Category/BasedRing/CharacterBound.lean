import Canon.Other.Proofs.Lemmas.Category.BasedRing.FPDim
import Mathlib.Analysis.Complex.Basic

/-!
# Complex characters are bounded by the Frobenius–Perron dimension

Every complex character of a fusion ring has absolute value at most the Frobenius–Perron dimension
on each basis element. When the sum of the squares of a family of complex numbers bounded by
non-negative reals has the largest possible absolute value, and one of them is `1`, every square
equals the square of its bound.
-/

noncomputable section

namespace Canon.BasedRing

open Module Finset

variable {ι A : Type*} [Ring A] [Finite ι] {b : Basis ι ℤ A}

/-- A complex character has absolute value at most the dimension on the basis. -/
theorem norm_le_fpDim (h : IsFusionRing b) (φ : A →+* ℂ) (i : ι) :
    ‖φ (b i)‖ ≤ fpDim b (b i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := h.one_mem_basis
  have : Nonempty ι := ⟨e⟩
  set d : ι → ℝ := fun j => fpDim b (b j) with hd
  have hpos : ∀ j, 0 < d j := fun j => one_pos.trans_le (one_le_fpDim_basis h j)
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun l => ‖φ (b l)‖ / d l) univ_nonempty
  set c := ‖φ (b j)‖ / d j
  have hc : 0 < c := lt_of_lt_of_le (by rw [he, map_one, norm_one]; exact div_pos one_pos (hpos e))
    (hj e (mem_univ e))
  have hle : ∀ l, ‖φ (b l)‖ ≤ c * d l := fun l => (div_le_iff₀ (hpos l)).1 (hj l (mem_univ l))
  have hcj : ‖φ (b j)‖ = c * d j := (div_mul_cancel₀ _ (hpos j).ne').symm
  refine le_of_mul_le_mul_right ?_ (mul_pos hc (hpos j))
  calc ‖φ (b i)‖ * (c * d j) = ‖φ (b i * b j)‖ := by rw [map_mul, norm_mul, hcj]
    _ ≤ ∑ l, ‖(b.repr (b i * b j) l : ℂ) * φ (b l)‖ := by
      conv_lhs => rw [← b.sum_repr (b i * b j), map_sum]
      simp only [zsmul_eq_mul, map_mul, map_intCast]
      exact norm_sum_le _ _
    _ ≤ ∑ l, (b.repr (b i * b j) l : ℝ) * (c * d l) := by
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (Int.cast_nonneg (h.isZPlusBasis i j l))]
      exact mul_le_mul_of_nonneg_left (hle l) (Int.cast_nonneg (h.isZPlusBasis i j l))
    _ = c * fpDim b (b i * b j) := by
      rw [fpDim_eq_sum, mul_sum]
      exact sum_congr rfl fun l _ => by rw [hd]; ring
    _ = fpDim b (b i) * (c * d j) := by rw [fpDim_mul h, hd]; ring

end Canon.BasedRing

namespace Canon

open Finset

/-- If bounded complex numbers, one of them `1` with bound `1`, have a sum of squares of the
largest possible absolute value, their squares are the squares of the bounds. -/
theorem sq_eq_sq_of_norm_sum_sq {ι : Type*} [Fintype ι] {x : ι → ℂ} {d : ι → ℝ}
    (hle : ∀ i, ‖x i‖ ≤ d i) (hsum : ‖∑ i, x i ^ 2‖ = ∑ i, d i ^ 2) {e : ι} (hx : x e = 1)
    (hd : d e = 1) (i : ι) : x i ^ 2 = (d i : ℂ) ^ 2 := by
  set S := ∑ i, x i ^ 2
  set D := ∑ i, d i ^ 2
  have hD : 0 < D := lt_of_lt_of_le (by rw [hd]; norm_num)
    (single_le_sum (f := fun i => d i ^ 2) (fun j _ => sq_nonneg _) (mem_univ e))
  set ω : ℂ := starRingEnd ℂ S / D
  have hω : ‖ω‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hD.le, hsum,
      div_self hD.ne']
  have hωS : ω * S = (D : ℂ) := by
    rw [div_mul_eq_mul_div, Complex.conj_mul', hsum, sq, mul_div_assoc,
      div_self (Complex.ofReal_ne_zero.2 hD.ne'), mul_one]
  have hterm : ∀ j, (ω * x j ^ 2).re ≤ d j ^ 2 := fun j =>
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, hω, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle j) 2)
  have heq : ∀ j, (ω * x j ^ 2).re = d j ^ 2 := fun j =>
    (sum_eq_sum_iff_of_le fun l _ => hterm l).1
      (by rw [← Complex.re_sum, ← mul_sum, hωS, Complex.ofReal_re]) j (mem_univ j)
  have key : ∀ (z : ℂ) (r : ℝ), z.re = r → ‖z‖ ≤ r → z = (r : ℂ) := fun z r h1 h2 => by
    refine Complex.ext h1 ?_
    have hz := Complex.re_add_im z
    have hn := pow_le_pow_left₀ (norm_nonneg z) h2 2
    rw [Complex.sq_norm, Complex.normSq_apply, h1] at hn
    have : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
    simpa using this
  have hω1 : ω = 1 := by
    have := key ω 1 (by simpa [hx, hd] using heq e) hω.le
    simpa using this
  rw [← Complex.ofReal_pow]
  exact key _ _ (by simpa [hω1] using heq i)
    (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hle i) 2)

end Canon
