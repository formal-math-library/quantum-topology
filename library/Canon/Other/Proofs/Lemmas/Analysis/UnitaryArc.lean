import Canon.Other.Proofs.Lemmas.LinearAlgebra.UnitaryDiagonal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Diagonalised one-parameter subgroups of the special unitary group

`t ↦ U diag (exp (i t θ)) Uᴴ` for unitary `U` and real `θ` of sum zero. Every element of `SU(n)`
is on one of these arcs, and is the ratio of two conjugate ends of arcs, so a commutator.

## Main results

* `Canon.exists_unitaryArc_eq`, `Canon.exists_mul_unitaryArc_eq_conj`
-/

noncomputable section

open Matrix
open scoped ContDiff

namespace Canon

variable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} {θ : Fin n → ℝ}

/-- The one-parameter group with eigenbasis `U` and angular speeds `θ`. -/
def unitaryArc (U : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * diagonal (fun j ↦ Complex.exp ((t * θ j : ℝ) * Complex.I)) * Uᴴ

/-- The generator of the one-parameter group with eigenbasis `U` and angular speeds `θ`. -/
def arcGenerator (U : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  U * diagonal (fun j ↦ (θ j : ℂ) * Complex.I) * Uᴴ

theorem conj_mul_conj (hU : U ∈ unitaryGroup (Fin n) ℂ) (D D' : Matrix (Fin n) (Fin n) ℂ) :
    U * D * Uᴴ * (U * D' * Uᴴ) = U * (D * D') * Uᴴ := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  calc U * D * Uᴴ * (U * D' * Uᴴ) = U * D * (Uᴴ * U) * D' * Uᴴ := by simp only [mul_assoc]
    _ = U * (D * D') * Uᴴ := by rw [h, mul_one, mul_assoc U D D']

theorem unitaryArc_zero (hU : U ∈ unitaryGroup (Fin n) ℂ) : unitaryArc U θ 0 = 1 := by
  have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  simp [unitaryArc, h]

theorem unitaryArc_mem (hU : U ∈ unitaryGroup (Fin n) ℂ) (hθ : ∑ j, θ j = 0) (t : ℝ) :
    unitaryArc U θ t ∈ specialUnitaryGroup (Fin n) ℂ := by
  have hD : diagonal (fun j ↦ Complex.exp ((t * θ j : ℝ) * Complex.I)) ∈
      unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem (mul_mem hU hD) (Unitary.star_mem hU), ?_⟩
  have h : U.det * Uᴴ.det = 1 := by
    rw [← det_mul, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU, det_one]
  rw [unitaryArc, det_mul, det_mul, det_diagonal, mul_right_comm, h, one_mul, ← Complex.exp_sum,
    ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, hθ]
  simp

/-- The derivative of an arc is the arc times its generator. -/
theorem hasDerivAt_unitaryArc (hU : U ∈ unitaryGroup (Fin n) ℂ) (t : ℝ) (a b : Fin n) :
    HasDerivAt (fun s ↦ unitaryArc U θ s a b) ((unitaryArc U θ t * arcGenerator U θ) a b) t := by
  have e : ∀ d : Fin n → ℂ, (U * diagonal d * Uᴴ) a b = ∑ j, U a j * d j * star (U b j) := by
    intro d
    simp [Matrix.mul_apply, diagonal, mul_assoc]
  rw [unitaryArc, arcGenerator, conj_mul_conj hU, diagonal_mul_diagonal, e]
  simp only [unitaryArc, e]
  refine HasDerivAt.fun_sum fun j _ ↦ ((HasDerivAt.const_mul _ ?_).mul_const _)
  have h : HasDerivAt (fun s : ℝ ↦ ((s * θ j : ℝ) : ℂ) * Complex.I) ((θ j : ℂ) * Complex.I) t := by
    simpa using (((hasDerivAt_id t).mul_const (θ j)).ofReal_comp).mul_const Complex.I
  exact h.cexp

theorem contDiff_unitaryArc (a b : Fin n) : ContDiff ℝ ∞ fun s ↦ unitaryArc U θ s a b := by
  simp only [unitaryArc, Matrix.mul_apply, diagonal_apply]
  refine ContDiff.sum fun j _ ↦ (ContDiff.sum fun k _ ↦ contDiff_const.mul ?_).mul contDiff_const
  split_ifs
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul
      contDiff_const).cexp
  · exact contDiff_const

/-- A unitary matrix times a unit scalar is special unitary. -/
theorem exists_smul_mem_specialUnitaryGroup {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ unitaryGroup (Fin n) ℂ) :
    ∃ c : ℂ, star c * c = 1 ∧ c • u ∈ specialUnitaryGroup (Fin n) ℂ := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact ⟨1, by simp, by simp [mem_specialUnitaryGroup_iff, hu]⟩
  have hd : ‖u.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hu)
  set c := Complex.exp ((-Complex.arg u.det / n : ℝ) * Complex.I) with hc
  have hcc : star c * c = 1 := by
    rw [hc, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  refine ⟨c, hcc, mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩⟩
  · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_comm c, hcc,
      mem_unitaryGroup_iff.1 hu, one_smul]
  · have he := Complex.norm_mul_exp_arg_mul_I u.det
    rw [hd, Complex.ofReal_one, one_mul] at he
    rw [det_smul, Fintype.card_fin, hc, ← Complex.exp_nat_mul]
    nth_rw 2 [← he]
    rw [← Complex.exp_add]
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    convert Complex.exp_zero using 2
    push_cast
    field_simp
    ring

/-- Every element of `SU(n)` is the end of an arc. -/
theorem exists_unitaryArc_eq {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ specialUnitaryGroup (Fin n) ℂ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ), U ∈ unitaryGroup (Fin n) ℂ ∧
      ∑ j, θ j = 0 ∧ unitaryArc U θ 1 = W := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact ⟨1, 0, one_mem _, by simp, Subsingleton.elim _ _⟩
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hW
  obtain ⟨V', d, hd⟩ := exists_unitary_diagonal hu
  have hV : (V' : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ := V'.2
  generalize (V' : Matrix (Fin n) (Fin n) ℂ) = V at hd hV
  have hexp : ∀ j, Complex.exp ((Complex.arg (d j : ℂ) : ℝ) * Complex.I) = (d j : ℂ) := fun j ↦ by
    have h := Complex.norm_mul_exp_arg_mul_I (d j : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  have h : V.det * Vᴴ.det = 1 := by
    rw [← det_mul, show V * Vᴴ = 1 from mem_unitaryGroup_iff.1 hV, det_one]
  rw [hd, det_mul, det_mul, det_diagonal, mul_right_comm] at hdet
  rw [← star_eq_conjTranspose] at h
  rw [h, one_mul, ← Finset.prod_congr rfl fun j _ ↦ hexp j, ← Complex.exp_sum,
    Complex.exp_eq_one_iff] at hdet
  obtain ⟨m, hm⟩ := hdet
  have hsum : ∑ j, Complex.arg (d j : ℂ) = m * (2 * Real.pi) := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum] at hm
    have := congrArg Complex.im hm
    simpa using this
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨V, fun j ↦ Complex.arg (d j : ℂ) - if j = i₀ then m * (2 * Real.pi) else 0, hV,
    by simp [Finset.sum_sub_distrib, hsum], ?_⟩
  rw [hd, unitaryArc, star_eq_conjTranspose]
  congr 3
  funext j
  split_ifs
  · rw [one_mul, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp]
    rw [show Complex.exp (((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 by
      rw [Complex.exp_eq_one_iff]
      exact ⟨m, by push_cast; ring⟩, div_one]
  · simpa using hexp j

/-- Every element of `SU(n)` times the end of some arc is conjugate to that end in `SU(n)`. -/
theorem exists_mul_unitaryArc_eq_conj {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ specialUnitaryGroup (Fin n) ℂ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℂ),
      U ∈ unitaryGroup (Fin n) ℂ ∧ ∑ j, θ j = 0 ∧ Q ∈ specialUnitaryGroup (Fin n) ℂ ∧
      W * unitaryArc U θ 1 = Q * unitaryArc U θ 1 * Qᴴ := by
  obtain ⟨U, α, hU, hα, rfl⟩ := exists_unitaryArc_eq hW
  obtain rfl | ⟨m, rfl⟩ : n = 0 ∨ ∃ m, n = m + 1 := by
    obtain _ | m := n
    · exact .inl rfl
    · exact .inr ⟨m, rfl⟩
  · exact ⟨1, 0, 1, one_mem _, by simp, one_mem _, Subsingleton.elim _ _⟩
  set s : Fin (m + 1) → ℝ := fun j ↦ ∑ i ∈ Finset.Iio j, α i with hs
  set θ : Fin (m + 1) → ℝ := fun j ↦ s j - (∑ i, s i) / (m + 1) with hθ
  set σ := finRotate (m + 1) with hσ
  have hrot : ∀ j, θ (σ j) = α j + θ j := by
    intro j
    suffices s (σ j) = α j + s j by simp only [hθ, this]; ring
    obtain hj | rfl := (Fin.le_last j).lt_or_eq
    · have he : Finset.Iio (σ j) = insert j (Finset.Iio j) := by
        ext i
        rw [hσ, finRotate_apply, Finset.mem_Iio, Finset.mem_insert, Finset.mem_Iio,
          Fin.lt_def, Fin.val_add_one_of_lt hj, Fin.ext_iff, Fin.lt_def]
        omega
      simp only [hs, he]
      rw [Finset.sum_insert (by simp)]
    · have he : (Finset.univ : Finset (Fin (m + 1))) =
          insert (Fin.last m) (Finset.Iio (Fin.last m)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]
        exact (Fin.le_last i).eq_or_lt
      rw [he, Finset.sum_insert (by simp)] at hα
      have h0 : Finset.Iio (σ (Fin.last m)) = ∅ := by
        ext i
        simp [hσ]
      simpa [hs, h0] using hα.symm
  have hθ0 : ∑ j, θ j = 0 := by
    simp only [hθ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  set P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦ if σ i = j then 1 else 0
    with hP
  have hPd : ∀ d : Fin (m + 1) → ℂ, P * diagonal d * Pᴴ = diagonal fun i ↦ d (σ i) := by
    intro d
    ext i l
    simp [hP, Matrix.mul_apply, diagonal_apply, ite_mul, σ.injective.eq_iff, eq_comm]
    split_ifs with h <;> simp [h]
  have hPu : P ∈ unitaryGroup (Fin (m + 1)) ℂ := mem_unitaryGroup_iff.2 <| by
    simpa [star_eq_conjTranspose] using hPd fun _ ↦ 1
  obtain ⟨c, hc, hcP⟩ := exists_smul_mem_specialUnitaryGroup hPu
  have hQ : U * (c • P) * Uᴴ ∈ specialUnitaryGroup (Fin (m + 1)) ℂ := by
    obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hcP
    refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem (mul_mem hU hu) (Unitary.star_mem hU), ?_⟩
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU,
      det_one, one_mul, hd]
  refine ⟨U, θ, _, hU, hθ0, hQ, ?_⟩
  have hQs : (U * (c • P) * Uᴴ)ᴴ = U * (c • P)ᴴ * Uᴴ := by
    simp [Matrix.conjTranspose_mul, mul_assoc]
  rw [hQs, unitaryArc, unitaryArc, conj_mul_conj hU, conj_mul_conj hU, conj_mul_conj hU,
    conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, hc, one_smul, hPd, diagonal_mul_diagonal]
  congr 3
  funext j
  rw [hrot, ← Complex.exp_add]
  push_cast
  ring_nf

end Canon

end
