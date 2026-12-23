import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# The corner of size three of the square of `ℤ/4 < AGL(1,5)`

A matrix of size three with diagonal entries of absolute value `1`, the others of absolute value
`√5`, rows and columns with the sum `1` and rows orthogonal up to `-5` has, after a permutation,
two diagonal entries `1` and depends on the third, `c`. The diagonal of `k kᵀ k` then forces
`c = -1`, and the matrix is the Gaussian one.

## Main definitions

* `SmallIndexSubfactors.IsAffineShape`, `SmallIndexSubfactors.IsAffineCorner`: the hypotheses.
* `SmallIndexSubfactors.affineGauss`: the matrix.

## Main results

* `SmallIndexSubfactors.IsAffineCorner.exists_perm_eq`: the classification.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- The linear and quadratic relations of the corner of the square of `ℤ/4 < AGL(1,5)`. -/
structure IsAffineShape (k : Fin 3 → Fin 3 → ℂ) : Prop where
  /-- A diagonal entry has norm one. -/
  diag : ∀ i, k i i * conj (k i i) = 1
  /-- An entry off the diagonal has squared norm five. -/
  off : ∀ i j, i ≠ j → k i j * conj (k i j) = 5
  /-- Each row has sum one. -/
  row : ∀ i, ∑ j, k i j = 1
  /-- Each column has sum one. -/
  col : ∀ j, ∑ i, k i j = 1
  /-- Two rows have inner product `-5`. -/
  ortho : ∀ i l, i ≠ l → ∑ j, k i j * conj (k l j) = -5

/-- The corner of the square of `ℤ/4 < AGL(1,5)` of a lattice: the relations and the integrality
that comes from the half turn. -/
structure IsAffineCorner (k : Fin 3 → Fin 3 → ℂ) : Prop extends IsAffineShape k where
  /-- The diagonal of `k kᵀ k` comes from a permutation. -/
  turn : ∀ i, ∃ n : ℤ, 3 * ∑ a, ∑ b, k i a * k b a * k b i = 1 + 64 * (n : ℂ)

/-- The Gaussian corner. -/
def affineGauss : Fin 3 → Fin 3 → ℂ :=
  ![![1, 1 + 2 * Complex.I, -(1 + 2 * Complex.I)],
    ![1 - 2 * Complex.I, -1, 1 + 2 * Complex.I],
    ![-(1 - 2 * Complex.I), 1 - 2 * Complex.I, 1]]

/-- Three numbers of absolute value one at one distance from a number other than zero are not
distinct. -/
theorem eq_or_eq_of_mem_circle {z u v w r : ℂ} (hz : z ≠ 0) (hu : u * conj u = 1)
    (hv : v * conj v = 1) (hw : w * conj w = 1) (h1 : z * conj u + conj z * u = r)
    (h2 : z * conj v + conj z * v = r) (h3 : z * conj w + conj z * w = r) :
    u = v ∨ u = w ∨ v = w := by
  have hq : ∀ p : ℂ, p * conj p = 1 → z * conj p + conj z * p = r →
      conj z * p ^ 2 - r * p + z = 0 := fun p hp hr => by
    linear_combination p * hr - z * hp
  have e : ∀ p q : ℂ, conj z * p ^ 2 - r * p + z = 0 → conj z * q ^ 2 - r * q + z = 0 →
      p ≠ q → conj z * (p + q) = r := fun p q hp hq hne =>
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hp - hq)
  by_contra hn
  push Not at hn
  obtain ⟨huv, huw, hvw⟩ := hn
  refine hvw (mul_left_cancel₀ (b := v) (c := w) ((map_ne_zero (starRingEnd ℂ)).2 hz) ?_)
  linear_combination e u v (hq u hu h1) (hq v hv h2) huv -
    e u w (hq u hu h1) (hq w hw h3) huw

/-- A complex number times its conjugate is `1` only on the unit circle. -/
theorem norm_eq_one_of_mul_conj {p : ℂ} (hp : p * conj p = 1) : ‖p‖ = 1 := by
  rw [Complex.mul_conj'] at hp
  exact (sq_eq_one_iff.1 (by exact_mod_cast hp : ‖p‖ ^ 2 = 1)).resolve_right fun h => by
    linarith [norm_nonneg p]

/-- All three diagonal entries equal: the common value is `1`. -/
theorem affine_eq_one_of_eq_diag {d z w : ℂ} (dd : d * conj d = 1)
    (cz : (z + d) * (conj z + conj d) = 5) (hsum : z + w = 1 - 3 * d)
    (ho : d * (conj w + conj d) + (z + d) * conj d + (w + d) * (conj z + conj d) = -5) :
    d = 1 := by
  obtain ⟨F, hF⟩ : ∃ F, F = (z + d) * conj d := ⟨_, rfl⟩
  have hFc : conj F = (conj z + conj d) * d := by
    rw [hF, map_mul, map_add, Complex.conj_conj]
  have hG : (w + d) * conj d = conj d - 1 - F := by
    rw [hF]
    linear_combination conj d * hsum - dd
  have hGc : (conj w + conj d) * d = d - 1 - conj F := by
    have := congrArg conj hG
    simpa only [map_mul, map_add, map_sub, map_one, Complex.conj_conj] using this
  have key : F + d - 1 + (conj d - 2) * conj F = 0 := by
    have hFF : F * conj F = 5 := by
      rw [hF, map_mul, map_add, Complex.conj_conj]
      linear_combination (z + d) * (conj z + conj d) * dd + cz
    have hGF : (w + d) * (conj z + conj d) = (conj d - 1 - F) * conj F := by
      rw [← hG, hFc]
      linear_combination -((w + d) * (conj z + conj d)) * dd
    linear_combination ho - hGc - hGF + hFF + hF
  have key' : conj F + conj d - 1 + (d - 2) * F = 0 := by
    have := congrArg conj key
    simpa [map_ofNat, Complex.conj_conj] using this
  by_contra hne
  have hd1 : d - 1 ≠ 0 := sub_ne_zero.2 hne
  have hcube : (d - 1) ^ 2 * (2 * d * F - (1 - d)) = 0 := by
    linear_combination d ^ 2 * key - d ^ 2 * (conj d - 2) * key' +
      ((d * conj d + 1) + (d ^ 2 * F - 2 * d * F - 3 * d)) * dd
  have h2 : 2 * d * F = 1 - d :=
    sub_eq_zero.1 ((mul_eq_zero.1 hcube).resolve_left (pow_ne_zero 2 hd1))
  have hn := congrArg (fun t : ℂ => t * conj t) h2
  simp only [hF, map_mul, map_sub, map_one, map_ofNat, map_add, Complex.conj_conj] at hn
  have hre : d.re = -9 := by
    have := congrArg Complex.re
      (show d + conj d = -18 by linear_combination hn +
        (1 - 4 * (z + d) * (conj z + conj d) * (d * conj d + 1)) * dd - 4 * cz)
    simp at this
    linarith
  linarith [(abs_le.1 (Complex.abs_re_le_norm d)).1, norm_eq_one_of_mul_conj dd]

/-- The two shifts of a repeated diagonal entry cannot be equal. -/
theorem affine_not_eq_shifts {d e z : ℂ} (dd : d * conj d = 1) (ee : e * conj e = 1)
    (h2z : 2 * z = 1 - 2 * d - e) (hrel : z * conj z - (d * conj e + conj d * e) = 14) :
    False := by
  have hd := norm_eq_one_of_mul_conj dd
  have he := norm_eq_one_of_mul_conj ee
  have b1 : ‖z‖ ≤ 2 := by
    have h1 : ‖2 * z‖ ≤ 4 := by
      rw [h2z]
      have := norm_sub_le (1 - 2 * d) e
      have := norm_sub_le (1 : ℂ) (2 * d)
      rw [norm_mul, hd, norm_one, show ‖(2 : ℂ)‖ = 2 by simp] at this
      linarith
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at h1
    linarith
  have b2 : |(d * conj e).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, Complex.norm_conj, hd, he, mul_one])
  have := congrArg Complex.re hrel
  rw [Complex.mul_conj', show conj d * e = conj (d * conj e) by simp,
    Complex.sub_re, Complex.add_re, Complex.conj_re] at this
  norm_cast at this
  nlinarith [norm_nonneg z, abs_le.1 b2]

/-- The columns are orthogonal like the rows. -/
theorem IsAffineShape.col_ortho {k : Fin 3 → Fin 3 → ℂ} (h : IsAffineShape k) (j l : Fin 3) :
    ∑ i, conj (k i j) * k i l = (if j = l then 16 else 0) - 5 := by
  have hrow' : ∀ i, ∑ j, conj (k i j) = 1 := fun i => by rw [← map_sum, h.row, map_one]
  have hcol' : ∀ j, ∑ i, conj (k i j) = 1 := fun j => by rw [← map_sum, h.col, map_one]
  set N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (k i j + 1) / 4
  have hN : N * N.conjTranspose = 1 := by
    ext i l
    simp only [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      star_div₀, star_add, star_one, star_ofNat, RCLike.star_def]
    have e : ∑ j, k i j * conj (k l j) = if i = l then 11 else -5 := by
      split_ifs with hil
      · subst hil
        rw [Fin.sum_univ_three]
        fin_cases i <;>
          simp [h.diag, h.off] <;> norm_num
      · exact h.ortho i l hil
    have hr := h.row i
    have hr' := hrow' l
    simp only [Fin.sum_univ_three] at e hr hr' ⊢
    split_ifs with hil
    · rw [if_pos hil] at e; linear_combination (e + hr + hr') / 16
    · rw [if_neg hil] at e; linear_combination (e + hr + hr') / 16
  have hN' : N.conjTranspose * N = 1 := mul_eq_one_comm.1 hN
  have hM := congrFun (congrFun hN' j) l
  simp only [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    star_div₀, star_add, star_one, star_ofNat, RCLike.star_def] at hM
  have hc := h.col l
  have hc' := hcol' j
  simp only [Fin.sum_univ_three] at hM hc hc' ⊢
  split_ifs with hjl
  · rw [if_pos hjl] at hM; linear_combination 16 * hM - hc - hc'
  · rw [if_neg hjl] at hM; linear_combination 16 * hM - hc - hc'

namespace IsAffineCorner

variable {k : Fin 3 → Fin 3 → ℂ} (h : IsAffineCorner k)
include h

/-- The conditions are invariant under a permutation of the indices. -/
theorem perm (π : Equiv.Perm (Fin 3)) : IsAffineCorner fun i j => k (π i) (π j) where
  diag i := h.diag _
  off i j hij := h.off _ _ (π.injective.ne hij)
  row i := (Equiv.sum_comp π fun j => k (π i) j).trans (h.row _)
  col j := (Equiv.sum_comp π fun i => k i (π j)).trans (h.col _)
  ortho i l hil := (Equiv.sum_comp π fun j => k (π i) j * conj (k (π l) j)).trans
    (h.ortho _ _ (π.injective.ne hil))
  turn i := by
    obtain ⟨n, hn⟩ := h.turn (π i)
    refine ⟨n, Eq.trans ?_ hn⟩
    rw [← Equiv.sum_comp π fun a => ∑ b, k (π i) a * k b a * k b (π i)]
    simp only [← Equiv.sum_comp π fun b => k (π i) (π _) * k b (π _) * k b (π i)]

/-- Two diagonal entries are equal. -/
theorem exists_diag_eq : k 0 0 = k 1 1 ∨ k 0 0 = k 2 2 ∨ k 1 1 = k 2 2 := by
  have r := h.row
  have c := h.col
  simp only [Fin.sum_univ_three] at r c
  set z := k 0 1 - k 2 2
  have h12 : k 1 2 = z + k 0 0 := by linear_combination c 2 - r 0
  have h20 : k 2 0 = z + k 1 1 := by linear_combination r 2 - c 1
  have hz : z ≠ 0 := by
    intro hz
    have := h.off 0 1 (by decide)
    rw [show k 0 1 = k 2 2 by linear_combination hz, h.diag 2] at this
    norm_num at this
  have e : ∀ p q : ℂ, q = z + p → p * conj p = 1 → q * conj q = 5 →
      z * conj p + conj z * p = 4 - z * conj z := by
    rintro p q rfl hp hq
    rw [map_add] at hq
    linear_combination hq - hp
  exact eq_or_eq_of_mem_circle hz (h.diag 0) (h.diag 1) (h.diag 2)
    (e _ _ h12 (h.diag 0) (h.off 1 2 (by decide)))
    (e _ _ h20 (h.diag 1) (h.off 2 0 (by decide)))
    (e _ _ (by ring) (h.diag 2) (h.off 0 1 (by decide)))

/-- A diagonal entry that occurs twice is `1`. -/
theorem diag_eq_one (h02 : k 0 0 = k 2 2) : k 0 0 = 1 := by
  have r := h.row
  have c := h.col
  simp only [Fin.sum_univ_three] at r c
  set d := k 0 0 with hd
  set e := k 1 1 with he
  set z := k 0 1 - d with hz
  set w := k 1 0 - d with hw
  have h01 : k 0 1 = z + d := by ring
  have h10 : k 1 0 = w + d := by ring
  have h12 : k 1 2 = z + d := by linear_combination c 2 - r 0 + h02
  have hsum : z + w = 1 - 2 * d - e := by
    linear_combination r 1 - h12
  have h02' : k 0 2 = w + e := by linear_combination r 0 - hsum - h01
  have h20 : k 2 0 = z + e := by linear_combination c 0 - hsum - h10
  have dd : d * conj d = 1 := h.diag 0
  have ee : e * conj e = 1 := h.diag 1
  have cz : (z + d) * conj (z + d) = 5 := h01 ▸ h.off 0 1 (by decide)
  have cze : (z + e) * conj (z + e) = 5 := h20 ▸ h.off 2 0 (by decide)
  have cw : (w + d) * conj (w + d) = 5 := h10 ▸ h.off 1 0 (by decide)
  have cwe : (w + e) * conj (w + e) = 5 := h02' ▸ h.off 0 2 (by decide)
  simp only [map_add] at cz cze cw cwe
  by_cases hde : d = e
  · have ho := h.ortho 0 1 (by decide)
    rw [Fin.sum_univ_three, ← hd, ← he, h01, h10, h02', h12, ← hde, map_add, map_add] at ho
    exact affine_eq_one_of_eq_diag dd cz (by linear_combination hsum + hde) ho
  · have hde' : d - e ≠ 0 := sub_ne_zero.2 hde
    have mk : ∀ u : ℂ, (u + d) * (conj u + conj d) = 5 → (u + e) * (conj u + conj e) = 5 →
        conj u * d * e = u ∧ u * conj u + conj u * (d + e) = 4 := fun u h1 h2 => by
      have hu : conj u * d * e = u := mul_left_cancel₀ hde' (by
        linear_combination d * e * (h1 - h2) - (d * e + e * u) * dd + (d * e + d * u) * ee)
      exact ⟨hu, by linear_combination h1 + conj d * hu - (conj u * e + 1) * dd⟩
    obtain ⟨hzu, hzq⟩ := mk z cz cze
    obtain ⟨hwu, hwq⟩ := mk w cw cwe
    -- the two shifts are reflected in the bisector of the two values
    have hprod : (z - w) * (z + w + d + e) = 0 := by
      linear_combination d * e * (hzq - hwq) - (z + d + e) * hzu + (w + d + e) * hwu
    rcases mul_eq_zero.1 hprod with hzw | hzw
    · have hw' : w = z := (sub_eq_zero.1 hzw).symm
      have ho := h.ortho 0 2 (by decide)
      rw [Fin.sum_univ_three, ← hd, h01, h02', h20, ← h02,
        show k 2 1 = z + d by linear_combination r 2 - h20 + h02 - hsum + hw', hw', map_add,
        map_add] at ho
      exact (affine_not_eq_shifts (z := z) dd ee (by linear_combination hsum - hw')
        (by linear_combination -ho + 2 * cz - dd)).elim
    · linear_combination hsum - hzw

/-- With two diagonal entries `1` the matrix is the Gaussian one or its transpose in the two
indices. -/
theorem eq_or_eq_swap (h0 : k 0 0 = 1) (h2 : k 2 2 = 1) :
    (∀ i j, k i j = affineGauss i j) ∨
      ∀ i j, k (Equiv.swap 0 2 i) (Equiv.swap 0 2 j) = affineGauss i j := by
  have r := h.row
  have c := h.col
  simp only [Fin.sum_univ_three] at r c
  set a := k 0 1 with ha
  set b := k 1 0 with hb
  set e := k 1 1 with he
  have e02 : k 0 2 = -a := by linear_combination r 0 - h0
  have e12 : k 1 2 = a := by linear_combination c 2 - e02 - h2
  have e20 : k 2 0 = -b := by linear_combination c 0 - h0
  have e21 : k 2 1 = b := by linear_combination r 2 - e20 - h2
  have hab : a + b = 1 - e := by linear_combination r 1 - e12
  have ho := h.ortho 0 1 (by decide)
  rw [Fin.sum_univ_three, h0, e02, e12, ← ha, ← hb, ← he] at ho
  have aa : a * conj a = 5 := h.off 0 1 (by decide)
  have ee : e * conj e = 1 := h.diag 1
  have hb' : b = -(conj a) * e := by
    have h' : conj b + a * conj e = 0 := by linear_combination ho + aa
    have := congrArg conj h'
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at this
    linear_combination this
  have hprod : a * b = -5 * e := by linear_combination a * hb' - e * aa
  obtain ⟨n, hn⟩ := h.turn 0
  simp only [Fin.sum_univ_three, h0, h2, e02, e12, e20, e21, ← ha, ← hb, ← he] at hn
  have hn' : 3 * (3 + 16 * e - 8 * e ^ 2) = 1 + 64 * (n : ℂ) := by
    linear_combination hn -
      3 * (2 * (a + b + 1 - e) + 5 * e) * hab - 3 * (-3 + e - a - b) * hprod
  have him : e.im = 0 ∨ e.re = 1 := by
    have := congrArg Complex.im hn'
    simp [pow_two] at this
    rcases mul_eq_zero.1 (show e.im * (1 - e.re) = 0 by linarith) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  have hnorm : e.re * e.re + e.im * e.im = 1 := by
    simpa [Complex.mul_re] using congrArg Complex.re ee
  have him0 : e.im = 0 := him.elim id fun h' => mul_self_eq_zero.1 (by rw [h'] at hnorm; linarith)
  have hee : e = 1 ∨ e = -1 := by
    rw [him0, mul_zero, add_zero] at hnorm
    rcases mul_self_eq_one_iff.1 hnorm with h' | h'
    · exact Or.inl (Complex.ext h' him0)
    · exact Or.inr (Complex.ext h' (by simp [him0]))
  have hm : e = -1 := hee.resolve_left fun h1 => by
    rw [h1] at hn'
    have h33 : ((32 : ℤ) : ℂ) = ((64 * n : ℤ) : ℂ) := by
      push_cast; linear_combination hn'
    have := Int.cast_injective h33
    omega
  have hsq : (a - 1 - 2 * Complex.I) * (a - 1 + 2 * Complex.I) = 0 := by
    linear_combination a * hab - hprod + (5 - a) * hm - 4 * Complex.I_mul_I
  rcases mul_eq_zero.1 hsq with h' | h'
  · have ha' : a = 1 + 2 * Complex.I := by linear_combination h'
    have hb'' : b = 1 - 2 * Complex.I := by linear_combination hab - ha' - hm
    exact Or.inl fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [affineGauss, h0, h2, e02, e12, e20, e21, ← ha, ← hb, ← he, ha', hb'', hm]
  · have ha' : a = 1 - 2 * Complex.I := by linear_combination h'
    have hb'' : b = 1 + 2 * Complex.I := by linear_combination hab - ha' - hm
    exact Or.inr fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [affineGauss, h0, h2, e02, e12, e20, e21, ← ha, ← hb, ← he, ha', hb'', hm,
          Equiv.swap_apply_def]

/-- **The corner is Gaussian after a permutation.** -/
theorem exists_perm_eq :
    ∃ π : Equiv.Perm (Fin 3), ∀ i j, k (π i) (π j) = affineGauss i j := by
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), k (π 0) (π 0) = k (π 2) (π 2) := by
    rcases h.exists_diag_eq with h' | h' | h'
    · exact ⟨Equiv.swap 1 2, by simpa [Equiv.swap_apply_def] using h'⟩
    · exact ⟨1, h'⟩
    · exact ⟨Equiv.swap 0 1, by simpa [Equiv.swap_apply_def] using h'⟩
  have hp := h.perm π
  have h1 := hp.diag_eq_one hπ
  rcases hp.eq_or_eq_swap h1 (hπ.symm.trans h1) with hk | hk
  · exact ⟨π, hk⟩
  · exact ⟨π * Equiv.swap 0 2, hk⟩

end IsAffineCorner

end SmallIndexSubfactors
