/-
How often the common eigenvalues for a surface of genus two occur, and in which parity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GenusTwo

/-!
# Common eigenspaces for a surface of genus two

The values of a surface of genus two and of a point are those of a space of dimension eight.  The
largest value occurs once.  So the dimensions of all common generalised eigenspaces are known.  If
the space is the sum of an even and an odd part of the same dimension, then the eigenspaces for
neighbouring values have different parities.

## Main results

* `Supplements.maxGenEigenspace_two_eq`: the largest value.
* `Supplements.finrank_jointEigenspace_eq`: the dimensions.
* `Supplements.exists_jointEigenspace_le`: the parities.
-/

open Module FurtherProofs.InstantonKnot

noncomputable section

namespace Supplements

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {R P : End ℂ V}
  {T : V ≃ₗ[ℂ] V} (h : Commute R P) (hv : HasValues R P 2)

include h hv in
/-- The largest value of a surface of genus two only occurs with the value `2` of a point. -/
theorem maxGenEigenspace_two_eq : End.maxGenEigenspace R 2 = jointEigenspace R P 2 2 := by
  refine le_antisymm ?_ inf_le_left
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (p := End.maxGenEigenspace R 2) (f := P)
    (fun _ hx => End.mapsTo_maxGenEigenspace_of_comm h 2 hx) (End.iSup_maxGenEigenspace_eq_top P)]
  refine iSup_le fun p => ?_
  by_cases h0 : jointEigenspace R P 2 p = ⊥
  · exact h0.le.trans bot_le
  · obtain ⟨k, -, ⟨-, rfl⟩ | ⟨hk, -⟩⟩ := hv 2 p h0
    · exact le_rfl
    · have h2 := congrArg Complex.re hk
      simp at h2

variable (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hT' : ∀ x, T (P x) = -P (T x))
include hT hT'

/-- The turns of the largest value occur as often, in each invariant subspace. -/
private theorem finrank_turn {E : Submodule ℂ V} (hE : ∀ x ∈ E, T x ∈ E) :
    finrank ℂ ↥(jointEigenspace R P (-2) 2 ⊓ E) = finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E) ∧
      finrank ℂ ↥(jointEigenspace R P (2 * Complex.I) (-2) ⊓ E) =
        finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E) ∧
      finrank ℂ ↥(jointEigenspace R P (-(2 * Complex.I)) (-2) ⊓ E) =
        finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E) ∧
      finrank ℂ ↥(jointEigenspace R P 0 (-2) ⊓ E) = finrank ℂ ↥(jointEigenspace R P 0 2 ⊓ E) := by
  have h1 := finrank_jointEigenspace_inf_eq hT hT' hE 2 2
  have h2 := finrank_jointEigenspace_inf_eq hT hT' hE (-(2 * Complex.I)) (-2)
  have h3 := finrank_jointEigenspace_inf_eq hT hT' hE (-2) 2
  have h4 := finrank_jointEigenspace_inf_eq hT hT' hE 0 2
  rw [show -Complex.I * 2 = -(2 * Complex.I) by ring] at h1
  rw [neg_neg, show -Complex.I * -(2 * Complex.I) = -2 by linear_combination 2 * Complex.I_mul_I]
    at h2
  rw [show -Complex.I * -2 = 2 * Complex.I by ring] at h3
  rw [mul_zero] at h4
  exact ⟨h2.trans h1, h3.trans (h2.trans h1), h1, h4⟩

include h hv

/-- **How often the values of a surface of genus two occur**: the values `(0, 2)` and `(0, -2)`
twice and the others once. -/
theorem finrank_jointEigenspace_eq (h8 : finrank ℂ V = 8)
    (h1 : finrank ℂ ↥(jointEigenspace R P 2 2) = 1) (i : ℤ) :
    finrank ℂ ↥(jointEigenspace R P (2 * i) 2) = (if i = 0 then 2 else if |i| = 1 then 1 else 0) ∧
      finrank ℂ ↥(jointEigenspace R P (2 * i * Complex.I) (-2)) =
        if i = 0 then 2 else if |i| = 1 then 1 else 0 := by
  have h2 := finrank_eq_of_hasValues_two h hv hT hT' (E := ⊤) (by simp) (by simp) (by simp)
  obtain ⟨h3, h4, h5, h6⟩ := finrank_turn hT hT' (E := ⊤) (by simp)
  have h7 {z p : ℂ} (hz : finrank ℂ ↥(jointEigenspace R P z p) ≠ 0) :
      ∃ k : ℤ, |k| < (2 : ℕ) ∧ (z = 2 * k ∧ p = 2 ∨ z = 2 * k * Complex.I ∧ p = -2) :=
    hv z p fun h0 => hz (by rw [h0, finrank_bot])
  obtain ⟨N, hN⟩ : ∃ N : ℂ → ℂ → ℕ, ∀ z p, finrank ℂ ↥(jointEigenspace R P z p) = N z p :=
    ⟨_, fun _ _ => rfl⟩
  have hN' (z p : ℂ) : finrank ℂ ↥(jointEigenspace R P z p ⊓ ⊤) = N z p := by rw [inf_top_eq, hN]
  rw [finrank_top, h8] at h2
  simp only [hN, hN'] at h1 h2 h3 h4 h5 h6 h7 ⊢
  obtain rfl | rfl | rfl | hi : i = 0 ∨ i = 1 ∨ i = -1 ∨ 1 < |i| := by
    obtain hi | hi := le_or_gt |i| 1
    · rw [abs_le] at hi
      omega
    · simp [hi]
  · simp only [Int.cast_zero, mul_zero, zero_mul, if_true]
    omega
  · simp
    omega
  · simp
    omega
  · have h0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    have h9 {k : ℤ} (hk : |k| < (2 : ℕ)) : (2 * i : ℂ) ≠ 2 * k := fun h => by
      obtain rfl : i = k := by exact_mod_cast mul_left_cancel₀ two_ne_zero h
      omega
    rw [if_neg h0, if_neg hi.ne']
    refine ⟨by_contra fun h8 => ?_, by_contra fun h8 => ?_⟩
    · obtain ⟨k, hk, ⟨h, -⟩ | ⟨-, h⟩⟩ := h7 h8
      · exact h9 hk h
      · norm_num at h
    · obtain ⟨k, hk, ⟨-, h⟩ | ⟨h, -⟩⟩ := h7 h8
      · norm_num at h
      · exact h9 hk (mul_right_cancel₀ Complex.I_ne_zero h)

/-- **The parities of the values of a surface of genus two** alternate, if the even and the odd part
have the same dimension. -/
theorem exists_jointEigenspace_le (h8 : finrank ℂ V = 8)
    (h1 : finrank ℂ ↥(jointEigenspace R P 2 2) = 1) {E : ZMod 2 → Submodule ℂ V}
    (hE : Disjoint (E 0) (E 1)) (h4 : ∀ q, finrank ℂ (E q) = 4) (hER : ∀ q, ∀ x ∈ E q, R x ∈ E q)
    (hEP : ∀ q, ∀ x ∈ E q, P x ∈ E q) (hET : ∀ q, ∀ x ∈ E q, T x ∈ E q) :
    ∃ q : ZMod 2, ∀ i : ℤ, jointEigenspace R P (2 * i) 2 ≤ E (q + i) := by
  have h2 (i : ℤ) := (finrank_jointEigenspace_eq h hv hT hT' h8 h1 i).1
  have h3 (z : ℂ) : finrank ℂ ↥(jointEigenspace R P z 2 ⊓ E 0) +
      finrank ℂ ↥(jointEigenspace R P z 2 ⊓ E 1) ≤ finrank ℂ ↥(jointEigenspace R P z 2) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq,
      (hE.mono inf_le_right inf_le_right).eq_bot, finrank_bot, add_zero]
    exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have h5 (q : ZMod 2) := finrank_eq_of_hasValues_two h hv hT hT' (hER q) (hEP q) (hET q)
  have h6 (q : ZMod 2) := (finrank_turn hT hT' (hET q)).1
  simp only [h4] at h5
  have hle {z : ℂ} {q : ZMod 2} (h7 : finrank ℂ ↥(jointEigenspace R P z 2) ≤
      finrank ℂ ↥(jointEigenspace R P z 2 ⊓ E q)) : jointEigenspace R P z 2 ≤ E q :=
    inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left h7)
  have h7 := h2 0
  rw [Int.cast_zero, mul_zero, if_pos rfl] at h7
  have h9 := h2 (-1)
  rw [show 2 * ((-1 : ℤ) : ℂ) = -2 by norm_num, if_neg (by decide), if_pos (by decide)] at h9
  have key {q : ZMod 2} (h10 : finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E q) = 0)
      (h11 : finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E (q + 1)) = 1) (i : ℤ) :
      jointEigenspace R P (2 * i) 2 ≤ E (q + i) := by
    have h12 := h5 q
    have h13 := h6 (q + 1)
    obtain rfl | rfl | rfl | hi : i = 0 ∨ i = 1 ∨ i = -1 ∨ 1 < |i| := by
      obtain hi | hi := le_or_gt |i| 1
      · rw [abs_le] at hi
        omega
      · simp [hi]
    · simpa using hle (z := 0) (q := q) (by omega)
    · simpa using hle (z := 2) (q := q + 1) (by omega)
    · simpa using hle (z := -2) (q := q + 1) (by omega)
    · have h14 := h2 i
      rw [if_neg (by rintro rfl; simp at hi), if_neg hi.ne', Submodule.finrank_eq_zero] at h14
      exact h14.le.trans bot_le
  have h10 := h3 0
  have h11 := h3 2
  have h12 := h5 0
  have h13 := h5 1
  by_cases h14 : finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E 0) = 0
  · exact ⟨0, key h14 (by rw [zero_add]; omega)⟩
  · exact ⟨1, key (by omega) (by rw [show (1 : ZMod 2) + 1 = 0 by decide]; omega)⟩

end Supplements
