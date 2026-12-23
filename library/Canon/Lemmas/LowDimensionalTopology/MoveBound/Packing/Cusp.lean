/-
Counting in a discrete group normalised at a cusp.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Hyperbolic.MoebiusAction

/-!
# Packing in a discrete group normalised at a cusp

Let a discrete subgroup of `SL(2, ℂ)` contain the translation by one up to sign and let the
translations in it be those by a lattice `ℤ + ℤ τ`.  By the inequality of Shimizu two of its
elements with small entries that are close are equal, so there are boundedly many of them, with an
explicit bound.

## Main results

* `LowDimensionalTopology.CuspPacking.eq_of_close`: the separation.
* `LowDimensionalTopology.CuspPacking.card_le_of_norm_le`: the count by entries.
* `LowDimensionalTopology.CuspPacking.card_le_of_dist_le`: the count by displacement of the base point.
-/

open Complex Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace LowDimensionalTopology.CuspPacking

/-- A subgroup normalised at infinity with cusp lattice `ℤ + ℤ τ`. -/
structure IsNormalised (H : Subgroup (SL(2, ℂ))) (τ : ℂ) : Prop where
  im_ne : τ.im ≠ 0
  translation_mem : ∃ (s : ℂ) (hs : s ^ 2 = 1), Jorgensen.jordanBlock s hs ∈ H
  diag : ∀ g ∈ H, g 1 0 = 0 → g 0 0 = 1 ∨ g 0 0 = -1
  lattice : ∀ g ∈ H, g 1 0 = 0 → g 0 0 = 1 → ∃ m k : ℤ, g 0 1 = m + k * τ

/-- The least length of a translation is at least this. -/
noncomputable def gap (τ : ℂ) : ℝ := min 1 |τ.im|

/-- The number of matrices with entries at most `B`. -/
noncomputable def countBound (τ : ℂ) (B : ℝ) : ℕ := (2 * ⌈8 * B ^ 2 / gap τ⌉₊ + 2) ^ 8

variable {H : Subgroup (SL(2, ℂ))} {τ : ℂ}

/-- The gap is positive. -/
theorem IsNormalised.gap_pos (h : IsNormalised H τ) : 0 < gap τ :=
  lt_min one_pos (abs_pos.2 h.im_ne)

/-- A vector of the lattice shorter than the gap is zero. -/
theorem eq_zero_of_norm_lt_gap {m k : ℤ} (h : ‖(m : ℂ) + k * τ‖ < gap τ) :
    (m : ℂ) + k * τ = 0 := by
  by_cases hk : k = 0
  · subst hk
    have hm : ‖(m : ℂ)‖ < 1 := by simpa using h.trans_le (min_le_left _ _)
    rw [Complex.norm_intCast] at hm
    have : |m| < 1 := by exact_mod_cast hm
    simp [show m = 0 by rw [abs_lt] at this; omega]
  · exfalso
    have h1 : |τ.im| ≤ ‖(m : ℂ) + k * τ‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hk)
    exact absurd (h.trans_le ((min_le_right _ _).trans h1)) (lt_irrefl _)

/-- **Separation.**  Two elements with entries at most `B` whose entries differ by less than the
gap over `4 B` are equal. -/
theorem eq_of_close [DiscreteTopology H] (h : IsNormalised H τ) {B : ℝ} (hB : 1 ≤ B)
    {g g' : SL(2, ℂ)} (hg : g ∈ H) (hg' : g' ∈ H) (hgB : ∀ i j, ‖g i j‖ ≤ B)
    (hclose : ∀ i j, ‖g' i j - g i j‖ ≤ gap τ / (4 * B)) : g = g' := by
  have hB0 : 0 < B := one_pos.trans_le hB
  have hgap := h.gap_pos
  have hgap1 : gap τ ≤ 1 := min_le_left _ _
  have hk : g⁻¹ * g' ∈ H := H.mul_mem (H.inv_mem hg) hg'
  obtain ⟨i00, i01, i10, i11⟩ := Jorgensen.inv_apply_two g
  have hdet := Jorgensen.det_eq g
  have hsub : ∀ a b c d x y : ℂ, ‖a‖ ≤ B → ‖b‖ ≤ B → ‖x‖ ≤ gap τ / (4 * B) →
      ‖y‖ ≤ gap τ / (4 * B) → c = a * x - b * y + d → ‖c - d‖ < gap τ := by
    intro a b c d x y ha hb hx hy hc
    rw [hc, add_sub_cancel_right]
    calc ‖a * x - b * y‖ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ := by
          simpa [norm_mul] using norm_sub_le (a * x) (b * y)
      _ ≤ B * (gap τ / (4 * B)) + B * (gap τ / (4 * B)) := by gcongr
      _ < gap τ := by
          field_simp
          linarith
  have e10 : ‖(g⁻¹ * g') 1 0 - 0‖ < gap τ := hsub (g 0 0) (g 1 0) _ _ _ _ (hgB 0 0) (hgB 1 0)
    (hclose 1 0) (hclose 0 0) (by rw [Jorgensen.mul_apply_two, i10, i11]; ring)
  have e00 : ‖(g⁻¹ * g') 0 0 - 1‖ < gap τ := hsub (g 1 1) (g 0 1) _ _ _ _ (hgB 1 1) (hgB 0 1)
    (hclose 0 0) (hclose 1 0) (by
      rw [Jorgensen.mul_apply_two, i00, i01]; linear_combination hdet)
  have e01 : ‖(g⁻¹ * g') 0 1 - 0‖ < gap τ := hsub (g 1 1) (g 0 1) _ _ _ _ (hgB 1 1) (hgB 0 1)
    (hclose 0 1) (hclose 1 1) (by rw [Jorgensen.mul_apply_two, i00, i01]; ring)
  rw [sub_zero] at e10 e01
  obtain ⟨s, hs, hs'⟩ := h.translation_mem
  have h10 : (g⁻¹ * g') 1 0 = 0 := Jorgensen.jordan_degenerate hs hs' hk
    (e10.trans_le hgap1)
  have h00 : (g⁻¹ * g') 0 0 = 1 := (h.diag _ hk h10).resolve_right fun hm => by
    rw [hm] at e00
    norm_num at e00
    linarith
  obtain ⟨m, k, hmk⟩ := h.lattice _ hk h10 h00
  have h01 : (g⁻¹ * g') 0 1 = 0 := by
    rw [hmk]
    exact eq_zero_of_norm_lt_gap (hmk ▸ e01)
  have h11 : (g⁻¹ * g') 1 1 = 1 := by
    have := Jorgensen.det_eq (g⁻¹ * g')
    rw [h00, h01, h10] at this
    simpa using this
  exact inv_mul_eq_one.1 (Jorgensen.ext_two (by simpa using h00) (by simpa using h01)
    (by simpa using h10) (by simpa using h11))

/-- **The count by entries.** -/
theorem card_le_of_norm_le [DiscreteTopology H] (h : IsNormalised H τ) {B : ℝ} (hB : 1 ≤ B)
    {S : Finset (SL(2, ℂ))} (hS : ∀ g ∈ S, g ∈ H) (hSB : ∀ g ∈ S, ∀ i j, ‖g i j‖ ≤ B) :
    S.card ≤ countBound τ B := by
  classical
  have hB0 : 0 < B := one_pos.trans_le hB
  have hgap := h.gap_pos
  set s : ℝ := 8 * B / gap τ
  have hs : 0 < s := by positivity
  set N := ⌈8 * B ^ 2 / gap τ⌉₊
  let cell : SL(2, ℂ) → Fin 2 × Fin 2 × Bool → ℤ := fun g p =>
    ⌊s * if p.2.2 then (g p.1 p.2.1).re else (g p.1 p.2.1).im⌋
  have hmaps : ∀ g ∈ S, cell g ∈
      Fintype.piFinset fun _ : Fin 2 × Fin 2 × Bool => Finset.Icc (-(N : ℤ) - 1) N := by
    intro g hg
    refine Fintype.mem_piFinset.2 fun p => ?_
    have hx : |if p.2.2 then (g p.1 p.2.1).re else (g p.1 p.2.1).im| ≤ B := by
      split
      · exact (abs_re_le_norm _).trans (hSB g hg _ _)
      · exact (abs_im_le_norm _).trans (hSB g hg _ _)
    have hN : s * B ≤ N := le_trans (le_of_eq (by simp only [s]; ring)) (Nat.le_ceil _)
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
    · push_cast
      nlinarith
    · push_cast
      nlinarith
  refine (Finset.card_le_card_of_injOn cell hmaps fun g hg g' hg' he => ?_).trans_eq ?_
  · refine eq_of_close h hB (hS g hg) (hS g' hg') (hSB g hg) fun i j => ?_
    have hcl : ∀ x y : ℝ, ⌊s * x⌋ = ⌊s * y⌋ → |y - x| ≤ 1 / s := fun x y e => by
      have h' := (Int.abs_sub_lt_one_of_floor_eq_floor e.symm).le
      rw [← mul_sub, abs_mul, abs_of_pos hs] at h'
      rwa [le_div_iff₀ hs, mul_comm]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hre := hcl _ _ (congrFun he (i, j, true))
    have him := hcl _ _ (congrFun he (i, j, false))
    simp only [if_true, Bool.false_eq_true, if_false] at hre him
    rw [sub_re, sub_im, show gap τ / (4 * B) = 1 / s + 1 / s by simp only [s]; field_simp; ring]
    linarith
  · simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, countBound]
    congr 1
    omega

/-- The entries are bounded by twice the exponential of the displacement of the base point. -/
theorem norm_apply_le_exp {g : SL(2, ℂ)} {R : ℝ} (hR : dist basePoint (g • basePoint) ≤ R)
    (i j : Fin 2) : ‖g i j‖ ≤ 2 * Real.exp R := by
  have hd : (0 : ℝ) ≤ dist basePoint (g • basePoint) := dist_nonneg
  have h := normSq_entries_eq g
  have hc : Real.cosh (dist basePoint (g • basePoint)) ≤ Real.exp R := by
    rw [Real.cosh_eq]
    have : Real.exp (-dist basePoint (g • basePoint)) ≤ Real.exp R :=
      Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_le_exp.2 hR]
  have h1 : 1 ≤ Real.exp R := Real.one_le_exp (hd.trans hR)
  have hij : normSq (g i j) ≤ 2 * Real.exp R := by
    have := normSq_nonneg (g 0 0); have := normSq_nonneg (g 0 1)
    have := normSq_nonneg (g 1 0); have := normSq_nonneg (g 1 1)
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  rw [normSq_eq_norm_sq] at hij
  nlinarith [norm_nonneg (g i j)]

/-- **The count by displacement of the base point.** -/
theorem card_le_of_dist_le [DiscreteTopology H] (h : IsNormalised H τ) {R : ℝ} (hR : 0 ≤ R)
    {S : Finset (SL(2, ℂ))} (hS : ∀ g ∈ S, g ∈ H)
    (hSR : ∀ g ∈ S, dist basePoint (g • basePoint) ≤ R) :
    S.card ≤ countBound τ (2 * Real.exp R) :=
  card_le_of_norm_le h (by linarith [Real.one_le_exp hR]) hS fun g hg =>
    norm_apply_le_exp (hSR g hg)

end LowDimensionalTopology.CuspPacking
