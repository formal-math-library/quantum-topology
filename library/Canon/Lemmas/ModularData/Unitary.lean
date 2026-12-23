import Canon.Lemmas.ModularData.SMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Unitarity of complex modular data

Over the complex numbers the data of `Canon.Lemmas.ModularData.SMatrix` satisfy reality and
unitarity relations (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.17.4 (iii); Etingof–Nikshych–Ostrik,
Proposition 2.12).  A function that is multiplicative for commutative structure constants with
Frobenius reciprocity takes complex conjugate values on dual labels.  Consequently the numbers
`d x` are real, `conj (S x y) = S x (dual y)`, the product of an invertible `S` with its conjugate
transpose is `(∑ x, d x ^ 2) • 1`, the sum `∑ x, d x ^ 2` is a positive real number and `S`
divided by either of its square roots is a unitary matrix.  A diagonal matrix of complex numbers
of absolute value one is unitary as well.
-/

namespace ModularData

open Finset Matrix
open scoped ComplexConjugate

variable {I : Type*} [Fintype I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d : I → ℂ}

/-- A nonzero complex function that is multiplicative for commutative structure constants with
Frobenius reciprocity takes conjugate values on dual labels: `conj (χ y) = χ (dual y)`. -/
theorem conj_apply_eq_apply_dual
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ0 : χ ≠ 0) (y : I) :
    conj (χ y) = χ (dual y) := by
  have hN : ∀ z w, N (dual y) w z = N y z w := by
    intro z w
    rw [hcomm (dual y) w z, hfrob w (dual y) z, hdual y, hcomm z y w]
  have hP : (∑ w, conj (χ w) * χ w) ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hχ0
    have hre : ∀ w, conj (χ w) * χ w = ((Complex.normSq (χ w) : ℝ) : ℂ) := fun w => by
      rw [mul_comm, Complex.mul_conj]
    simp_rw [hre]
    rw [← Complex.ofReal_sum]
    have hpos : 0 < ∑ w, Complex.normSq (χ w) :=
      Finset.sum_pos' (fun w _ => Complex.normSq_nonneg _)
        ⟨w₀, Finset.mem_univ _, Complex.normSq_pos.mpr hw₀⟩
    exact_mod_cast hpos.ne'
  have h1 : ∑ w, ∑ z, conj (χ w) * ((N y z w : ℂ) * χ z) = χ (dual y) * ∑ w, conj (χ w) * χ w := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, mul_left_comm, hχ (dual y) w]
    congr 1
    exact sum_congr rfl fun z _ => by rw [hN z w]
  have h2 : ∑ w, ∑ z, conj (χ w) * ((N y z w : ℂ) * χ z) = conj (χ y) * ∑ w, conj (χ w) * χ w := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have h3 : conj (χ y) * conj (χ z) = ∑ w, (N y z w : ℂ) * conj (χ w) := by
      rw [← map_mul, hχ y z, map_sum]
      exact sum_congr rfl fun w _ => by rw [map_mul, Complex.conj_natCast]
    calc ∑ w, conj (χ w) * ((N y z w : ℂ) * χ z)
        = (∑ w, (N y z w : ℂ) * conj (χ w)) * χ z := by
          rw [sum_mul]
          exact sum_congr rfl fun w _ => by ring
      _ = conj (χ y) * (conj (χ z) * χ z) := by rw [← h3]; ring
  exact mul_right_cancel₀ hP (h2.symm.trans h1)

/-- The numbers `d x` of complex modular data are real. -/
theorem conj_dim
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (x : I) :
    conj (d x) = d x := by
  have hd0 : d ≠ 0 := fun h => by
    have := congrFun h one
    rw [hd1] at this
    exact one_ne_zero this
  rw [conj_apply_eq_apply_dual hdual hfrob hcomm (dim_mul_dim_eq_sum hS hsymm hone hd1) hd0 x,
    hddual]

/-- Complex conjugation of an entry of `S` amounts to dualising one label. -/
theorem conj_S_apply
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (x y : I) :
    conj (S x y) = S x (dual y) := by
  have hx := hd x
  have hχ0 : (fun y => S x y / d x) ≠ 0 := fun h => by
    have := congrFun h one
    simp only [Pi.zero_apply] at this
    rw [hone, div_self hx] at this
    exact one_ne_zero this
  have h : conj (S x y / d x) = S x (dual y) / d x :=
    conj_apply_eq_apply_dual hdual hfrob hcomm (div_mul_div_eq_sum hS hd x) hχ0 y
  rw [map_div₀, conj_dim hdual hfrob hcomm hS hsymm hone hddual hd1 x] at h
  exact (div_left_inj' hx).mp h

/-- Dualising both labels does not change an entry of `S`. -/
theorem S_dual_dual
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) (x y : I) :
    S (dual x) (dual y) = S x y := by
  have h1 := conj_S_apply hdual hfrob hcomm hS hsymm hone hd hddual hd1 (dual x) y
  have h2 := conj_S_apply hdual hfrob hcomm hS hsymm hone hd hddual hd1 y (dual x)
  rw [hdual x, hsymm y (dual x), h1] at h2
  rw [h2, hsymm y x]

/-- The sum `∑ x, d x ^ 2` of complex modular data is a positive real number. -/
theorem exists_pos_eq_sum_dim_sq
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    ∃ r : ℝ, 0 < r ∧ ∑ x, d x ^ 2 = (r : ℂ) := by
  have hre : ∀ x, d x = ((d x).re : ℂ) := fun x =>
    (Complex.conj_eq_iff_re.mp (conj_dim hdual hfrob hcomm hS hsymm hone hddual hd1 x)).symm
  refine ⟨∑ x, (d x).re ^ 2, ?_, ?_⟩
  · refine Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨one, Finset.mem_univ _, ?_⟩
    rw [hd1]
    norm_num
  · rw [Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_pow, ← hre x]

variable [DecidableEq I]

/-- The product of an invertible complex `S`-matrix with its conjugate transpose is the scalar
matrix `(∑ x, d x ^ 2) • 1`. -/
theorem S_mul_conjTranspose (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    S * Sᴴ = (∑ x, d x ^ 2) • (1 : Matrix I I ℂ) := by
  have hSdual := S_dual_dual hdual hfrob hcomm hS hsymm hone hd hddual hd1
  ext x z
  have h := S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 x (dual z)
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ y, S x y * Sᴴ y z = S x y * S y (dual z) := by
    intro y
    rw [Matrix.conjTranspose_apply, Complex.star_def,
      conj_S_apply hdual hfrob hcomm hS hsymm hone hd hddual hd1 z y, ← hSdual y (dual z),
      hdual z, hsymm (dual y) z]
  rw [sum_congr rfl fun y _ => hterm y, h, hdual z]
  split_ifs <;> simp

/-- An invertible complex `S`-matrix divided by a square root `D` of `∑ x, d x ^ 2` is unitary
(either sign of the square root is allowed). -/
theorem inv_smul_S_mem_unitaryGroup (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {D : ℂ} (hD : D ^ 2 = ∑ x, d x ^ 2) :
    D⁻¹ • S ∈ Matrix.unitaryGroup I ℂ := by
  obtain ⟨r, hr, hsum⟩ := exists_pos_eq_sum_dim_sq hdual hfrob hcomm hS hsymm hone hddual hd1
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [hsum] at hD
    norm_num at hD
    exact hr.ne' (by exact_mod_cast hD.symm)
  have hDconj : conj D = D := by
    rw [hsum] at hD
    have him : D.im = 0 := by
      have h1 := congrArg Complex.re hD
      have h2 := congrArg Complex.im hD
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
      by_contra hne
      have hre : D.re = 0 := by
        have : D.re * D.im = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hne
      rw [hre] at h1
      nlinarith [sq_nonneg D.im]
    exact Complex.conj_eq_iff_im.mpr him
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul,
    S_mul_conjTranspose hdet hdual hN1 hfrob hcomm hS hsymm hone hd hddual hd1, ← hD,
    Complex.star_def, map_inv₀, hDconj, smul_smul, smul_smul]
  have : D⁻¹ * D⁻¹ * D ^ 2 = 1 := by field_simp
  rw [this, one_smul]

/-- A diagonal matrix whose entries are complex numbers of absolute value one is unitary. -/
theorem diagonal_mem_unitaryGroup {θ : I → ℂ} (hθ : ∀ x, ‖θ x‖ = 1) :
    Matrix.diagonal θ ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ x]
  norm_num

/-- A diagonal matrix whose entries are complex roots of unity is unitary. -/
theorem diagonal_mem_unitaryGroup_of_pow_eq_one {θ : I → ℂ}
    (hθ : ∀ x, ∃ n : ℕ, 0 < n ∧ θ x ^ n = 1) :
    Matrix.diagonal θ ∈ Matrix.unitaryGroup I ℂ :=
  diagonal_mem_unitaryGroup fun x => by
    obtain ⟨n, hn, hx⟩ := hθ x
    exact Complex.norm_eq_one_of_pow_eq_one hx hn.ne'

end ModularData
