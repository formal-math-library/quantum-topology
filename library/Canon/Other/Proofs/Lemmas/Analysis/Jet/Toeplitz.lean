import Canon.Other.Proofs.Lemmas.Analysis.Jet
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series over an algebra as triangular matrices

Cutting a power series after `N` terms and placing its coefficients along the diagonals of a
matrix is a ring homomorphism. All of them together are injective, so an identity of series may be
checked in the nilpotent algebras of triangular matrices.

## Main definitions

* `Canon.Jet.toeplitz`: the homomorphism.
-/

noncomputable section

open Finset

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Canon.Jet

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {N : ℕ}

/-- The matrix of the coefficients below order `N` of a series. -/
def toeplitz (N : ℕ) : PowerSeries 𝔸 →+* Matrix (Fin N) (Fin N) 𝔸 where
  toFun f := Matrix.of fun i j => if i ≤ j then PowerSeries.coeff ((j : ℕ) - i) f else 0
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, PowerSeries.coeff_one, Matrix.one_apply, Fin.le_def, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  map_mul' f g := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
      PowerSeries.coeff_mul]
    by_cases hij : i ≤ j
    · rw [if_pos hij, Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g)]
      have hij' : (i : ℕ) ≤ j := hij
      refine Finset.sum_bij_ne_zero
        (fun m hm _ => ⟨i + m, by rw [Finset.mem_range] at hm; omega⟩) (fun _ _ _ => mem_univ _)
        (fun a _ _ b _ _ h => by simpa using congrArg Fin.val h)
        (fun k _ hk => ?_) fun m hm _ => ?_
      · have hk' : (i : ℕ) ≤ k ∧ (k : ℕ) ≤ j := by
          simp only [Fin.le_def] at hk
          split_ifs at hk with h₁ h₂ <;> first | exact absurd rfl hk | exact ⟨‹_›, ‹_›⟩
        refine ⟨(k : ℕ) - i, by rw [Finset.mem_range]; omega, ?_, Fin.ext (by simp; omega)⟩
        simp only [Fin.le_def, hk'.1, hk'.2, if_true] at hk
        rwa [show (j : ℕ) - i - ((k : ℕ) - i) = (j : ℕ) - k by omega]
      · rw [Finset.mem_range] at hm
        rw [if_pos (by simp [Fin.le_def]; omega), if_pos (by simp [Fin.le_def])]
        congr 3 <;> simp only <;> omega
    · rw [if_neg hij]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      split_ifs with h₁ h₂ <;> first
        | rfl
        | exact absurd (h₁.trans h₂) hij
        | exact absurd (h₂.trans h₁) hij
  map_zero' := by ext i j; simp
  map_add' f g := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, map_add]
    split_ifs <;> simp

omit [NormedAlgebra ℂ 𝔸] in
/-- The entries of the matrix of a series. -/
theorem toeplitz_apply (f : PowerSeries 𝔸) (i j : Fin N) :
    toeplitz N f i j = if i ≤ j then PowerSeries.coeff ((j : ℕ) - i) f else 0 := rfl

omit [NormedAlgebra ℂ 𝔸] in
/-- Series with the same matrices are equal. -/
theorem toeplitz_ext {f g : PowerSeries 𝔸} (h : ∀ N, toeplitz N f = toeplitz N g) : f = g :=
  PowerSeries.ext fun m => by
    simpa [toeplitz_apply] using congrFun (congrFun (h (m + 1)) 0) (Fin.last m)

omit [NormedAlgebra ℂ 𝔸] in
/-- A constant series gives a diagonal matrix. -/
theorem toeplitz_C (x : 𝔸) :
    toeplitz N (PowerSeries.C x) = Matrix.diagonal fun _ : Fin N => x := by
  ext i j
  simp only [toeplitz_apply, PowerSeries.coeff_C, Matrix.diagonal_apply, Fin.le_def, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The Taylor series gives the jet. -/
theorem toeplitz_mk_taylor (f : ℂ → 𝔸) :
    toeplitz N (PowerSeries.mk (taylor f)) = jet N f := by
  ext i j
  simp [toeplitz_apply, jet_apply]

/-- The matrix as a continuous function of the coefficients below the order. -/
def toeplitzCLM (N : ℕ) : (Fin N → 𝔸) →L[ℂ] Matrix (Fin N) (Fin N) 𝔸 where
  toFun a := Matrix.of fun i j =>
    if i ≤ j then a ⟨(j : ℕ) - i, (Nat.sub_le _ _).trans_lt j.isLt⟩ else 0
  map_add' a b := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  cont := continuous_matrix fun i j => by
    by_cases h : i ≤ j
    · simpa [h] using continuous_apply _
    · simpa [h] using continuous_const

/-- The matrix of a series depends only on the coefficients below the order. -/
theorem toeplitzCLM_apply (f : PowerSeries 𝔸) :
    toeplitzCLM N (fun m : Fin N => PowerSeries.coeff (m : ℕ) f) = toeplitz N f := rfl

omit [NormedAlgebra ℂ 𝔸] in
/-- The shift times the matrix of a series. -/
theorem shift_mul_toeplitz (x : 𝔸) (f : PowerSeries 𝔸) :
    shift N x * toeplitz N f = toeplitz N (PowerSeries.C x * PowerSeries.X * f) := by
  have e : toeplitz N (PowerSeries.C x * PowerSeries.X) = shift N x := by
    ext i j
    simp only [toeplitz_apply, shift_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      Fin.le_def]
    split_ifs <;> first | omega | simp
  rw [map_mul _ (PowerSeries.C x * PowerSeries.X) f, e]

variable [CompleteSpace 𝔸]

/-- Taylor series multiply as the functions do. -/
theorem mk_taylor_mul {f g : ℂ → 𝔸} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    PowerSeries.mk (taylor fun z => f z * g z) =
      PowerSeries.mk (taylor f) * PowerSeries.mk (taylor g) :=
  toeplitz_ext fun N => by
    simp only [map_mul, toeplitz_mk_taylor, jet_mul hf hg]

omit [CompleteSpace 𝔸] in
/-- The Taylor series of a constant is constant. -/
theorem mk_taylor_const (x : 𝔸) :
    PowerSeries.mk (taylor fun _ : ℂ => x) = PowerSeries.C x :=
  toeplitz_ext fun N => by rw [toeplitz_mk_taylor, jet_const, toeplitz_C]

end Canon.Jet
