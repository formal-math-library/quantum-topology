import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleCorner

/-!
# The corner of the square of the quadruple spoke `4442`

After a gauge the corner at the centre of the square of `4442` is fixed by a matrix of size three
with three phases and six phases scaled by a real `g > 2`, in a Latin pattern, all rows and
columns of which have the sum `-3`. One orthogonality relation of two rows makes the three phases
`-1` and the matrix circulant, and fixes the sum of the two other phases at `-2 / g`.

## Main results

* `FarTopology.Subfactor.four_four_four_two_corner`: the classification.
-/

open scoped ComplexConjugate
open SmallIndexSubfactors

namespace FarTopology.Subfactor

/-- A phase times its conjugate is one. -/
private theorem mul_conj_eq_one {p : ℂ} (hp : ‖p‖ = 1) : p * conj p = 1 := by
  rw [Complex.mul_conj', hp]
  norm_num

/-- Two equal phases cannot share a row: `3 + 2 g p` is too long to be a phase. -/
private theorem false_of_equal {e p : ℂ} {g : ℝ} (hg : 2 < g) (he : ‖e‖ = 1) (hp : ‖p‖ = 1)
    (h : e + (g : ℂ) * (p + p) + 3 = 0) : False := by
  have h1 : ‖(g : ℂ) * (p + p)‖ = 2 * g := by
    rw [← two_mul, norm_mul, norm_mul, hp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    norm_num
    ring
  have h2 := norm_add_le (-e) (-(3 : ℂ))
  rw [show -e + -(3 : ℂ) = (g : ℂ) * (p + p) by linear_combination -h, h1, norm_neg, norm_neg,
    he] at h2
  norm_num at h2
  linarith

/-- Two phases in a row do not cancel. -/
private theorem add_ne_zero_of_row {e p q : ℂ} {g : ℝ} (he : ‖e‖ = 1)
    (h : e + (g : ℂ) * (p + q) + 3 = 0) : p + q ≠ 0 := by
  intro h0
  rw [h0, mul_zero, add_zero] at h
  rw [eq_neg_of_add_eq_zero_left h] at he
  norm_num at he

/-- **The classification of the corner.** With three phases `e₀, e₁, e₂` and six phases in the
rows `(e₀, g a, g b)`, `(g c, g h, e₁)`, `(g k, e₂, g l)`, all rows and columns of sum `-3` and
the first two rows orthogonal up to the real `-K`, the matrix is circulant, `e₀ = e₁ = e₂ = -1`
and `g (a + b) = -2`. -/
theorem four_four_four_two_corner {e₀ e₁ e₂ a b c h k l : ℂ} {g K : ℝ} (hg : 2 < g)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hh : ‖h‖ = 1) (hk : ‖k‖ = 1) (hl : ‖l‖ = 1)
    (r₀ : e₀ + (g : ℂ) * (a + b) + 3 = 0) (c₀ : e₀ + (g : ℂ) * (c + k) + 3 = 0)
    (r₁ : e₁ + (g : ℂ) * (c + h) + 3 = 0) (c₁ : e₂ + (g : ℂ) * (a + h) + 3 = 0)
    (r₂ : e₂ + (g : ℂ) * (k + l) + 3 = 0) (c₂ : e₁ + (g : ℂ) * (b + l) + 3 = 0)
    (ho : (g : ℂ) * (e₀ * conj c + b * conj e₁) + (g : ℂ) ^ 2 * (a * conj h) + K = 0) :
    (c = a ∧ k = b ∧ h = b ∧ l = a ∧ e₀ = -1 ∧ e₁ = -1 ∧ e₂ = -1) ∧
      (g : ℂ) * (a + b) = -2 := by
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have na := mul_conj_eq_one ha
  have nb := mul_conj_eq_one hb
  have ho' : (g : ℂ) * (conj e₀ * c + conj b * e₁) + (g : ℂ) ^ 2 * (conj a * h) + K = 0 := by
    simpa using congrArg conj ho
  have hsum : a + b = c + k := mul_left_cancel₀ hgc (by linear_combination r₀ - c₀)
  have hsum₁ : c + h = b + l := mul_left_cancel₀ hgc (by linear_combination r₁ - c₂)
  have e0' : conj e₀ + (g : ℂ) * (conj a + conj b) + 3 = 0 := by
    simpa [map_ofNat] using congrArg conj r₀
  rcases eq_or_eq_swap_of_add_eq ha hb hc hk hsum (add_ne_zero_of_row he₀ r₀) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases eq_or_eq_swap_of_add_eq ha hh hb hl hsum₁ (add_ne_zero_of_row he₁ r₁) with
      ⟨hab, -⟩ | ⟨hal, hhb⟩
    · exact (false_of_equal hg he₀ hb (by simpa [hab] using r₀)).elim
    · subst l h
      have he1 : e₁ = e₀ := by linear_combination r₁ - r₀
      have he2 : e₂ = e₀ := by linear_combination c₁ - r₀
      rw [he1] at ho ho'
      have hD : (g : ℂ) * (a * conj b - conj a * b) + (a - b) - (conj a - conj b) = 0 := by
        apply mul_left_cancel₀ (mul_ne_zero (three_ne_zero (α := ℂ)) hgc)
        linear_combination ho - ho' - (g : ℂ) * conj a * r₀ - (g : ℂ) * b * e0' +
          (g : ℂ) * a * e0' + (g : ℂ) * conj b * r₀
      have hne : a - b ≠ 0 := fun h0 =>
        false_of_equal hg he₀ hb (by simpa [sub_eq_zero.1 h0] using r₀)
      have hP : (g : ℂ) * (a + b) + a * b + 1 = 0 :=
        (mul_eq_zero.1 (show (a - b) * ((g : ℂ) * (a + b) + a * b + 1) = 0 by
          linear_combination (a * b) * hD - ((g : ℂ) * a ^ 2 + a) * nb +
            ((g : ℂ) * b ^ 2 + b) * na)).resolve_left hne
      have hN : ((g : ℂ) * (a + b) + 3) * ((g : ℂ) * (conj a + conj b) + 3) - 1 = 0 := by
        linear_combination mul_conj_eq_one he₀ + ((g : ℂ) * (conj a + conj b) + 3) * r₀ -
          e₀ * e0'
      have hu : (g : ℂ) * (a + b) = -2 := by
        have h0 : ((g : ℂ) * (a + b) + 2) ^ 2 = 0 := by
          linear_combination (3 * ((g : ℂ) * (a + b)) + 8) / 2 * hP - a * b / 2 * hN +
            ((g : ℂ) * (a + b) + 3) * (g : ℂ) / 2 * (a * nb + b * na)
        linear_combination pow_eq_zero_iff two_ne_zero |>.1 h0
      have h0 : e₀ = -1 := by linear_combination r₀ - hu
      exact ⟨⟨rfl, rfl, rfl, rfl, h0, he1.trans h0, he2.trans h0⟩, hu⟩
  · obtain rfl : h = l := by linear_combination hsum₁
    have e1' : conj e₁ + (g : ℂ) * (conj b + conj h) + 3 = 0 := by
      simpa [map_ofNat] using congrArg conj r₁
    have hI : a * conj h - conj a * h - a * conj b + conj a * b - b * conj h + conj b * h = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hgc)
      linear_combination ho - ho' - (g : ℂ) * conj b * r₀ - (g : ℂ) * b * e1' +
        (g : ℂ) * b * e0' + (g : ℂ) * conj b * r₁
    have nh := mul_conj_eq_one hh
    have h0 : (a - b) * ((h - a) * (h - b)) = 0 := by
      linear_combination (a * b * h) * hI + (b * h ^ 2 - b ^ 2 * h) * na +
        (a ^ 2 * h - a * h ^ 2) * nb + (a * b ^ 2 - a ^ 2 * b) * nh
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact (false_of_equal hg he₀ hb (by simpa [sub_eq_zero.1 h1] using r₀)).elim
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact (false_of_equal hg he₂ ha (by simpa [sub_eq_zero.1 h2] using c₁)).elim
      · exact (false_of_equal hg he₁ hb (by simpa [sub_eq_zero.1 h2] using r₁)).elim

end FarTopology.Subfactor
