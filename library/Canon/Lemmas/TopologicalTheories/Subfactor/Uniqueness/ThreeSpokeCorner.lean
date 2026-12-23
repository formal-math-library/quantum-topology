import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleCorner
import Mathlib.Data.Fintype.Perm

/-!
# The corner of the square of two spokes `3333`

After a gauge the corner at the centre of the square of two spokes with four arms of length three
is a matrix of size three with diagonal entries of absolute value `1` and the others of absolute
value `P`, all rows and columns of sum `-1`, and rows orthogonal up to `P²`. Such matrices form
curves: two diagonal entries are `-1`, the third is free. Two turns through the matrix that send
some difference of two branches away from the third branch single out one point of each curve, so
the matrix is `-1` on the diagonal and antisymmetric circulant, with entries `± P`, off it.

## Main definitions

* `FarTopology.Subfactor.IsSpokeCorner`: the relations.
* `FarTopology.Subfactor.cornerSquare`: a turn through the matrix.

## Main results

* `FarTopology.Subfactor.IsSpokeCorner.exists_sign`: the classification.
-/

open scoped ComplexConjugate
open SmallIndexSubfactors

namespace FarTopology.Subfactor

/-- The relations of the corner: absolute values, sums of rows and columns, orthogonal rows. -/
structure IsSpokeCorner (P : ℝ) (M : Fin 3 → Fin 3 → ℂ) : Prop where
  norm_diag : ∀ i, ‖M i i‖ = 1
  norm_off : ∀ i j, i ≠ j → ‖M i j‖ = P
  sum_row : ∀ i, ∑ j, M i j = -1
  sum_col : ∀ j, ∑ i, M i j = -1
  ortho : ∀ i j, i ≠ j → ∑ k, M i k * conj (M j k) + (P : ℂ) ^ 2 = 0

/-- A turn through a matrix: out along the rows and back. -/
def cornerSquare (M : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  ∑ k, M i k * M j k

/-- The matrix with rows and columns permuted together. -/
theorem IsSpokeCorner.perm {P : ℝ} {M : Fin 3 → Fin 3 → ℂ} (h : IsSpokeCorner P M)
    (π : Equiv.Perm (Fin 3)) : IsSpokeCorner P fun i j => M (π i) (π j) :=
  ⟨fun i => h.norm_diag _, fun i j hij => h.norm_off _ _ (π.injective.ne hij),
    fun i => (Equiv.sum_comp π (M (π i))).trans (h.sum_row _),
    fun j => (Equiv.sum_comp π fun i => M i (π j)).trans (h.sum_col _),
    fun i j hij => by
      rw [Equiv.sum_comp π fun k => M (π i) k * conj (M (π j) k)]
      exact h.ortho _ _ (π.injective.ne hij)⟩

/-- A phase times its conjugate is one. -/
private theorem mul_conj_eq_one {p : ℂ} (hp : ‖p‖ = 1) : p * conj p = 1 := by
  rw [Complex.mul_conj', hp]
  norm_num

/-- Two entries of a row cannot agree: `1 + 2 P p` is too long to be a phase. -/
private theorem false_of_equal {e p : ℂ} {P : ℝ} (hP : 2 < P) (he : ‖e‖ = 1) (hp : ‖p‖ = 1)
    (h : e + (P : ℂ) * (p + p) + 1 = 0) : False := by
  have h1 : ‖(P : ℂ) * (p + p)‖ = 2 * P := by
    rw [← two_mul, norm_mul, norm_mul, hp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    norm_num
    ring
  have h2 := norm_add_le (-e) (-(1 : ℂ))
  rw [show -e + -(1 : ℂ) = (P : ℂ) * (p + p) by linear_combination -h, h1, norm_neg, norm_neg,
    he] at h2
  norm_num at h2
  linarith

/-- Two entries of a row cancel only if the third is `-1`. -/
private theorem add_ne_zero_of_ne {e p q : ℂ} {P : ℝ} (he : e ≠ -1)
    (h : e + (P : ℂ) * (p + q) + 1 = 0) : p + q ≠ 0 :=
  fun h0 => he (by linear_combination h - (P : ℂ) * h0)

/-- The relations among the phases of the entries. -/
private structure IsPhases (P : ℝ) (e₀ e₁ e₂ a b c h k l : ℂ) : Prop where
  norms : ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖h‖ = 1 ∧ ‖k‖ = 1 ∧
    ‖l‖ = 1
  rows : e₀ + (P : ℂ) * (a + b) + 1 = 0 ∧ e₁ + (P : ℂ) * (c + h) + 1 = 0 ∧
    e₂ + (P : ℂ) * (k + l) + 1 = 0
  cols : e₀ + (P : ℂ) * (c + k) + 1 = 0 ∧ e₁ + (P : ℂ) * (a + l) + 1 = 0 ∧
    e₂ + (P : ℂ) * (b + h) + 1 = 0
  ortho₁ : e₀ * conj c + a * conj e₁ + (P : ℂ) * (b * conj h) + P = 0
  ortho₂ : e₀ * conj k + b * conj e₂ + (P : ℂ) * (a * conj l) + P = 0

/-- The phases of a corner. -/
private theorem exists_isPhases {P : ℝ} (hP : 2 < P) {M : Fin 3 → Fin 3 → ℂ}
    (hM : IsSpokeCorner P M) :
    ∃ a b c h k l : ℂ, IsPhases P (M 0 0) (M 1 1) (M 2 2) a b c h k l ∧
      M 0 1 = P * a ∧ M 0 2 = P * b ∧ M 1 0 = P * c ∧ M 1 2 = P * h ∧ M 2 0 = P * k ∧
      M 2 1 = P * l := by
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have ph : ∀ i j, i ≠ j → ∃ p : ℂ, ‖p‖ = 1 ∧ M i j = P * p := fun i j hij =>
    ⟨M i j / P, by
      rw [norm_div, hM.norm_off i j hij, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), div_self (by linarith)], by field_simp⟩
  obtain ⟨a, ha, e01⟩ := ph 0 1 (by decide)
  obtain ⟨b, hb, e02⟩ := ph 0 2 (by decide)
  obtain ⟨c, hc, e10⟩ := ph 1 0 (by decide)
  obtain ⟨h, hh, e12⟩ := ph 1 2 (by decide)
  obtain ⟨k, hk, e20⟩ := ph 2 0 (by decide)
  obtain ⟨l, hl, e21⟩ := ph 2 1 (by decide)
  refine ⟨a, b, c, h, k, l, ?_, e01, e02, e10, e12, e20, e21⟩
  have r := fun i => hM.sum_row i
  have q := fun j => hM.sum_col j
  have r₀ := r 0
  have r₁ := r 1
  have r₂ := r 2
  have q₀ := q 0
  have q₁ := q 1
  have q₂ := q 2
  have o₁ := hM.ortho 0 1 (by decide)
  have o₂ := hM.ortho 0 2 (by decide)
  simp only [Fin.sum_univ_three, e01, e02, e10, e12, e20, e21, map_mul, Complex.conj_ofReal]
    at r₀ r₁ r₂ q₀ q₁ q₂ o₁ o₂
  exact ⟨⟨hM.norm_diag 0, hM.norm_diag 1, hM.norm_diag 2, ha, hb, hc, hh, hk, hl⟩,
    ⟨by linear_combination r₀, by linear_combination r₁, by linear_combination r₂⟩,
    ⟨by linear_combination q₀, by linear_combination q₁, by linear_combination q₂⟩,
    mul_left_cancel₀ hPc (by linear_combination o₁),
    mul_left_cancel₀ hPc (by linear_combination o₂)⟩

/-- Some diagonal entry is `-1`. -/
private theorem IsPhases.exists_neg_one {P : ℝ} (hP : 2 < P) {e₀ e₁ e₂ a b c h k l : ℂ}
    (H : IsPhases P e₀ e₁ e₂ a b c h k l) : e₀ = -1 ∨ e₁ = -1 ∨ e₂ = -1 := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hn₀, hn₁, -⟩ := hne
  obtain ⟨⟨he₀, he₁, he₂, ha, hb, hc, hh, hk, hl⟩, ⟨r₀, r₁, r₂⟩, ⟨q₀, q₁, q₂⟩, o₁, -⟩ := H
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have na := mul_conj_eq_one ha
  have nb := mul_conj_eq_one hb
  have hsum : a + b = c + k := mul_left_cancel₀ hPc (by linear_combination r₀ - q₀)
  have hsum₁ : c + h = a + l := mul_left_cancel₀ hPc (by linear_combination r₁ - q₁)
  have e0' : conj e₀ + (P : ℂ) * (conj a + conj b) + 1 = 0 := by
    simpa using congrArg conj r₀
  have o₁' : conj e₀ * c + conj a * e₁ + (P : ℂ) * (conj b * h) + P = 0 := by
    simpa using congrArg conj o₁
  rcases eq_or_eq_swap_of_add_eq ha hb hc hk hsum (add_ne_zero_of_ne hn₀ r₀) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : h = l := by linear_combination hsum₁
    have e1' : conj e₁ + (P : ℂ) * (conj a + conj h) + 1 = 0 := by
      simpa using congrArg conj r₁
    have hI : b * conj h - conj b * h - b * conj a + conj b * a - a * conj h + conj a * h = 0 := by
      apply mul_left_cancel₀ hPc
      linear_combination o₁ - o₁' - conj a * r₀ - a * e1' + a * e0' + conj a * r₁
    have nh := mul_conj_eq_one hh
    have h0 : (a - b) * ((h - a) * (h - b)) = 0 := by
      linear_combination -(a * b * h) * hI + (b ^ 2 * -h + b * h ^ 2) * na +
        (a ^ 2 * h - a * h ^ 2) * nb + (a * b ^ 2 - a ^ 2 * b) * nh
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact false_of_equal hP he₀ hb (by simpa [sub_eq_zero.1 h1] using r₀)
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact false_of_equal hP he₁ ha (by simpa [sub_eq_zero.1 h2] using r₁)
      · exact false_of_equal hP he₂ hb (by simpa [sub_eq_zero.1 h2] using r₂)
  · rcases eq_or_eq_swap_of_add_eq hb hh ha hl hsum₁ (add_ne_zero_of_ne hn₁ r₁) with
      ⟨hba, -⟩ | ⟨hbl, hha⟩
    · exact false_of_equal hP he₀ ha (by simpa [hba] using r₀)
    · subst h l
      have he1 : e₁ = e₀ := by linear_combination r₁ - r₀
      rw [he1] at o₁ o₁'
      have hD : 3 * (P : ℂ) * (conj a * b - a * conj b) - (conj b - b + a - conj a) = 0 := by
        linear_combination o₁ - o₁' - conj b * r₀ - a * e0' + b * e0' + conj a * r₀
      have hne : a - b ≠ 0 := fun h0 =>
        false_of_equal hP he₀ hb (by simpa [sub_eq_zero.1 h0] using r₀)
      have hab : 3 * (P : ℂ) * (a + b) + a * b + 1 = 0 :=
        (mul_eq_zero.1 (show (a - b) * (3 * (P : ℂ) * (a + b) + a * b + 1) = 0 by
          linear_combination -(a * b) * hD + (3 * (P : ℂ) * b ^ 2 + b) * na -
            (3 * (P : ℂ) * a ^ 2 + a) * nb)).resolve_left hne
      have hN : ((P : ℂ) * (a + b) + 1) * ((P : ℂ) * (conj a + conj b) + 1) - 1 = 0 := by
        linear_combination mul_conj_eq_one he₀ + ((P : ℂ) * (conj a + conj b) + 1) * r₀ -
          e₀ * e0'
      have h0 : ((P : ℂ) * (a + b)) ^ 2 = 0 := by
        linear_combination (P : ℂ) * (a + b) / 2 * hab - a * b / 2 * hN +
          ((P : ℂ) * (a + b) + 1) * (P : ℂ) / 2 * (a * nb + b * na)
      exact hn₀ (by linear_combination r₀ - (pow_eq_zero_iff two_ne_zero).1 h0)

/-- With one diagonal entry `-1` a second is. -/
private theorem IsPhases.neg_one_or {P : ℝ} (hP : 2 < P) {e₀ e₁ e₂ a b c h k l : ℂ}
    (H : IsPhases P e₀ e₁ e₂ a b c h k l) (he : e₀ = -1) : e₁ = -1 ∨ e₂ = -1 := by
  subst he
  obtain ⟨⟨-, -, -, ha, -, hc, hh, -, hl⟩, ⟨r₀, r₁, r₂⟩, ⟨q₀, q₁, q₂⟩, o₁, o₂⟩ := H
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  obtain rfl : b = -a := mul_left_cancel₀ hPc (by linear_combination r₀)
  obtain rfl : k = -c := mul_left_cancel₀ hPc (by linear_combination q₀)
  have na := mul_conj_eq_one ha
  have nc := mul_conj_eq_one hc
  have nh := mul_conj_eq_one hh
  have nl := mul_conj_eq_one hl
  have hD : h - l = a - c := mul_left_cancel₀ hPc (by linear_combination r₁ - q₁)
  have hD' : conj h - conj l = conj a - conj c := by
    rw [← map_sub, ← map_sub, hD]
  simp only [map_neg] at o₁ o₂
  have e1' : conj e₁ + (P : ℂ) * (conj c + conj h) + 1 = 0 := by
    simpa using congrArg conj r₁
  have e2' : conj e₂ + (P : ℂ) * (-conj c + conj l) + 1 = 0 := by
    simpa using congrArg conj r₂
  have hu₀ : conj c + a + (P : ℂ) * (a * (conj h + conj l)) = 0 := by
    linear_combination (o₂ - o₁ + a * e1' + a * e2') / 2
  have hu : a * c + 1 + (P : ℂ) * (h + l) = 0 := by
    have h0 : c + conj a + (P : ℂ) * (conj a * (h + l)) = 0 := by
      simpa using congrArg conj hu₀
    linear_combination a * h0 - (1 + (P : ℂ) * (h + l)) * na
  have hne : a - c ≠ 0 := fun h0 => by
    rw [h0, sub_eq_zero] at hD
    have h1 : (P : ℂ) * (h + h) = -(a * c + 1) := by
      rw [← hD] at hu
      linear_combination hu
    have h2 := congrArg (‖·‖) h1
    have h3 := norm_add_le (a * c) 1
    simp only [← two_mul, norm_mul, norm_neg, hh, ha, hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < P by linarith)] at h2 h3
    norm_num at h2 h3
    linarith
  have hprod : h * l = a * c := by
    have h0 : (a - c) * (h * l - a * c) = 0 := by
      linear_combination (a * c * h * l) * hD' - a * c * l * nh + a * c * h * nl + c * h * l * na -
        a * h * l * nc + a * c * hD
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hne)
  rcases mul_eq_zero.1 (show (h + l - (a + c)) * (h + l + (a + c)) = 0 by
      linear_combination (h - l + a - c) * hD + 4 * hprod) with h0 | h0
  · obtain rfl : h = a := by linear_combination (h0 + hD) / 2
    exact .inr (by linear_combination q₂)
  · obtain rfl : h = -c := by linear_combination (h0 + hD) / 2
    exact .inl (by linear_combination r₁)

/-- With two diagonal entries `-1` one of three equalities of turns makes the third `-1`. -/
private theorem IsPhases.eq_neg_one {P : ℝ} (hP : 2 < P) {e₀ e₁ e₂ a b c h k l : ℂ}
    (H : IsPhases P e₀ e₁ e₂ a b c h k l) (he₀ : e₀ = -1) (he₁ : e₁ = -1) :
    let S₀₁ := e₀ * (P * c) + P * a * e₁ + P * b * (P * h)
    let S₀₂ := e₀ * (P * k) + P * a * (P * l) + P * b * e₂
    let S₁₂ := P * c * (P * k) + e₁ * (P * l) + P * h * e₂
    S₀₁ + S₀₂ + S₁₂ = 1 ∨ S₀₁ = S₀₂ ∨ S₀₁ = S₁₂ ∨ S₀₂ = S₁₂ → e₂ = -1 := by
  subst he₀ he₁
  obtain ⟨⟨-, -, he₂, ha, -, hc, -, -, -⟩, ⟨r₀, r₁, r₂⟩, ⟨q₀, q₁, q₂⟩, o₁, -⟩ := H
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  obtain rfl : b = -a := mul_left_cancel₀ hPc (by linear_combination r₀)
  obtain rfl : k = -c := mul_left_cancel₀ hPc (by linear_combination q₀)
  obtain rfl : h = -c := mul_left_cancel₀ hPc (by linear_combination r₁)
  obtain rfl : l = -a := mul_left_cancel₀ hPc (by linear_combination q₁)
  have nc := mul_conj_eq_one hc
  simp only [map_neg, map_one] at o₁
  have hs : (P : ℂ) * (a + c) = 1 + a * c := by
    linear_combination c * o₁ + (1 - (P : ℂ) * a) * nc
  obtain rfl : e₂ = a * c := by linear_combination r₂ + hs
  intro S₀₁ S₀₂ S₁₂ hor
  have h01 : S₀₁ = (P : ℂ) ^ 2 * (a * c) - (1 + a * c) := by
    linear_combination (norm := (simp only [S₀₁]; ring)) -hs
  have h02 : S₀₂ = P * c - (P : ℂ) ^ 2 * a ^ 2 - P * a * (a * c) := by
    simp only [S₀₂]; ring
  have h12 : S₁₂ = P * a - (P : ℂ) ^ 2 * c ^ 2 - P * c * (a * c) := by
    simp only [S₁₂]; ring
  rw [h01, h02, h12] at hor
  have hne : a ≠ c := by
    rintro rfl
    have h2 := congrArg (‖·‖) hs
    have h3 := norm_add_le 1 (a * a)
    simp only [← two_mul, norm_mul, ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < P by linarith)] at h2 h3
    norm_num at h2 h3
    linarith
  rcases hor with hor | hor | hor | hor
  · exfalso
    have h1 : (3 * (P : ℂ) ^ 2 - 3) * (a * c) = 2 + 2 * (a * c) ^ 2 := by
      linear_combination hor + ((P : ℂ) * (a + c) + 1 + a * c - 1 + a * c) * hs
    have h2 := congrArg (‖·‖) h1
    have h3 := norm_add_le (2 : ℂ) (2 * (a * c) ^ 2)
    rw [show (3 * (P : ℂ) ^ 2 - 3) = ((3 * P ^ 2 - 3 : ℝ) : ℂ) by push_cast; ring] at h2
    simp only [norm_mul, norm_pow, ha, hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 3 * P ^ 2 - 3 by nlinarith)] at h2 h3
    norm_num at h2 h3
    nlinarith
  · have ha2 : a ^ 2 = 1 := by
      have h0 : c * (a ^ 2 - 1) = 0 := by
        apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hPc)
        linear_combination hor + (1 - (P : ℂ) * a - 2) * hs
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rw [h1, norm_zero] at hc
        exact absurd hc zero_ne_one
      · linear_combination h1
    have h0 : (a + c) * ((P : ℂ) - a) = 0 := by linear_combination hs - ha2
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linear_combination a * h1 - ha2
    · rw [← sub_eq_zero.1 h1, Complex.norm_real, Real.norm_eq_abs] at ha
      linarith [le_abs_self P]
  · have hc2 : c ^ 2 = 1 := by
      have h0 : a * (c ^ 2 - 1) = 0 := by
        apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hPc)
        linear_combination hor + (1 - (P : ℂ) * c - 2) * hs
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rw [h1, norm_zero] at ha
        exact absurd ha zero_ne_one
      · linear_combination h1
    have h0 : (a + c) * ((P : ℂ) - c) = 0 := by linear_combination hs - hc2
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linear_combination c * h1 - hc2
    · rw [← sub_eq_zero.1 h1, Complex.norm_real, Real.norm_eq_abs] at hc
      linarith [le_abs_self P]
  · have h0 : (a - c) * (1 + a * c) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hPc)
      linear_combination -hor - (P : ℂ) * (a - c) * hs
    linear_combination (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)

/-- **The classification of the corner.** If for some three different branches two turns of the
difference of two of them pair to zero with the third, the diagonal is `-1` and the rest is
`± P`, with one sign along the cycle `0, 1, 2` and the other against it. -/
theorem IsSpokeCorner.exists_sign {P : ℝ} (hP : 2 < P) {M : Fin 3 → Fin 3 → ℂ}
    (hM : IsSpokeCorner P M) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ∑ m, cornerSquare M i m * cornerSquare M m k =
      ∑ m, cornerSquare M j m * cornerSquare M m k) :
    ∃ t : ℂ, (t = 1 ∨ t = -1) ∧ ∀ r, M r r = -1 ∧ M r (r + 1) = P * t ∧
      M r (r + 2) = -(P * t) := by
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have symm : ∀ (M : Fin 3 → Fin 3 → ℂ) r s, cornerSquare M r s = cornerSquare M s r := fun M r s =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- the turns have row sums one, so the hypothesis makes two of them equal or their sum one
  have rowSum : ∀ r, cornerSquare M r 0 + cornerSquare M r 1 + cornerSquare M r 2 = 1 := by
    intro r
    have h := hM.sum_row r
    have q := fun s => hM.sum_col s
    simp only [cornerSquare, Fin.sum_univ_three] at h q ⊢
    linear_combination M r 0 * q 0 + M r 1 * q 1 + M r 2 * q 2 - h
  have key : cornerSquare M i k = cornerSquare M j k ∨
      cornerSquare M 0 1 + cornerSquare M 0 2 + cornerSquare M 1 2 = 1 := by
    have h0 : (cornerSquare M i k - cornerSquare M j k) *
        (1 - (cornerSquare M 0 1 + cornerSquare M 0 2 + cornerSquare M 1 2)) = 0 := by
      have s₀ := rowSum 0
      have s₁ := rowSum 1
      have s₂ := rowSum 2
      rw [symm M 1 0] at s₁
      rw [symm M 2 0, symm M 2 1] at s₂
      have d₀ : cornerSquare M 0 0 = 1 - cornerSquare M 0 1 - cornerSquare M 0 2 := by
        linear_combination s₀
      have d₁ : cornerSquare M 1 1 = 1 - cornerSquare M 0 1 - cornerSquare M 1 2 := by
        linear_combination s₁
      have d₂ : cornerSquare M 2 2 = 1 - cornerSquare M 0 2 - cornerSquare M 1 2 := by
        linear_combination s₂
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hik
        | exact absurd rfl hjk
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three, symm M 1 0,
            symm M 2 0, symm M 2 1, d₀, d₁, d₂] at hT ⊢
           linear_combination hT / 2)
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl (sub_eq_zero.1 h)
    · exact .inr (by linear_combination -h)
  have key' : (cornerSquare M 0 1 = cornerSquare M 0 2 ∨ cornerSquare M 0 1 = cornerSquare M 1 2 ∨
      cornerSquare M 0 2 = cornerSquare M 1 2) ∨
      cornerSquare M 0 1 + cornerSquare M 0 2 + cornerSquare M 1 2 = 1 := by
    refine key.imp_left fun h => ?_
    revert h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, symm M 1 0, symm M 2 0, symm M 2 1]
         intro h
         simp [h])
  -- all diagonal entries are `-1`
  have hdiag : ∀ r, M r r = -1 := by
    obtain ⟨a, b, c, h, q, l, H, -⟩ := exists_isPhases hP hM
    obtain ⟨r, hr⟩ : ∃ r, M r r = -1 := by
      rcases H.exists_neg_one hP with h | h | h <;> exact ⟨_, h⟩
    obtain ⟨s, hsr, hs⟩ : ∃ s, s ≠ r ∧ M s s = -1 := by
      set π : Equiv.Perm (Fin 3) := Equiv.swap 0 r with hπ
      have hπ0 : π 0 = r := Equiv.swap_apply_left 0 r
      obtain ⟨a, b, c, h, q, l, H, -⟩ := exists_isPhases hP (hM.perm π)
      have h0 : M (π 0) (π 0) = -1 := by rw [hπ0]; exact hr
      rcases H.neg_one_or hP h0 with h1 | h1
      · exact ⟨π 1, fun e => absurd (π.injective (e.trans hπ0.symm)) (by decide), h1⟩
      · exact ⟨π 2, fun e => absurd (π.injective (e.trans hπ0.symm)) (by decide), h1⟩
    obtain ⟨π, hπ0, hπ1⟩ : ∃ π : Equiv.Perm (Fin 3), π 0 = r ∧ π 1 = s := by
      clear * - hsr; revert r s; decide
    have htwo : M (π 2) (π 2) = -1 := by
      have hcs : ∀ x y, cornerSquare (fun u v => M (π u) (π v)) x y =
          cornerSquare M (π x) (π y) := fun x y =>
        Equiv.sum_comp π fun m => M (π x) m * M (π y) m
      obtain ⟨a, b, c, h, q, l, H, e01, e02, e10, e12, e20, e21⟩ := exists_isPhases hP (hM.perm π)
      refine H.eq_neg_one hP (by rw [hπ0]; exact hr) (by rw [hπ1]; exact hs) ?_
      have f01 := hcs 0 1
      have f02 := hcs 0 2
      have f12 := hcs 1 2
      simp only [cornerSquare, Fin.sum_univ_three, e01, e02, e10, e12, e20, e21] at f01 f02 f12
      rw [f01, f02, f12]
      have hcases : (π 0, π 1, π 2) ∈ ([(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1),
          (2, 1, 0)] : List (Fin 3 × Fin 3 × Fin 3)) := by
        clear * -; revert π; decide
      have hS : ∀ r s, M r 0 * M s 0 + M r 1 * M s 1 + M r 2 * M s 2 = cornerSquare M r s :=
        fun r s => (Fin.sum_univ_three fun m => M r m * M s m).symm
      simp only [hS]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hcases
      rcases hcases with ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ <;>
        simp only [u, v, w, symm M 1 0, symm M 2 0, symm M 2 1] <;>
        rcases key' with (h | h | h) | h <;>
        first
        | exact .inr (by simp [h])
        | exact .inl (by linear_combination h)
    intro m
    rcases (show m = π 0 ∨ m = π 1 ∨ m = π 2 by clear * -; revert m π; decide) with
      rfl | rfl | rfl
    · rw [hπ0]; exact hr
    · rw [hπ1]; exact hs
    · exact htwo
  -- the entries
  obtain ⟨a, b, c, h, q, l, H, e01, e02, e10, e12, e20, e21⟩ := exists_isPhases hP hM
  obtain ⟨⟨-, -, -, ha, -, hc, -, -, -⟩, ⟨r₀, r₁, r₂⟩, ⟨q₀, q₁, -⟩, o₁, -⟩ := H
  rw [hdiag 0] at r₀ q₀ o₁
  rw [hdiag 1] at r₁ q₁ o₁
  rw [hdiag 2] at r₂
  obtain rfl : b = -a := mul_left_cancel₀ hPc (by linear_combination r₀)
  obtain rfl : q = -c := mul_left_cancel₀ hPc (by linear_combination q₀)
  obtain rfl : h = -c := mul_left_cancel₀ hPc (by linear_combination r₁)
  obtain rfl : l = -a := mul_left_cancel₀ hPc (by linear_combination q₁)
  obtain rfl : c = -a := mul_left_cancel₀ hPc (by linear_combination -r₂)
  simp only [map_neg, map_one] at o₁
  have na := mul_conj_eq_one ha
  have ha2 : a ^ 2 = 1 := by
    linear_combination -a * o₁ + (1 - (P : ℂ) * a) * na
  refine ⟨a, sq_eq_one_iff.1 ha2, fun r => ⟨hdiag r, ?_⟩⟩
  fin_cases r <;> simp [e01, e02, e10, e12, e20, e21]

end FarTopology.Subfactor
