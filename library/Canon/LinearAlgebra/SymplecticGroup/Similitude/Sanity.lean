import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Helpers

variable {R : Type*} [CommRing R]

theorem toBilin'_toLin' {n : Type*} [Fintype n] [DecidableEq n] (S A : Matrix n n R)
    (u v : n → R) :
    Matrix.toBilin' S (Matrix.toLin' A u) (Matrix.toLin' A v) = Matrix.toBilin' (Aᵀ * S * A) u v := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]

end Helpers

/-- Agreement with the matrix definition: for the form with Gram matrix `S` on `Rⁿ`, `(g, c)` is a
similitude iff `gᵀ S g = c S` (the multiplier on the right-hand side, not its inverse). -/
theorem mem_similitudeGroup_toBilin' {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (S : Matrix n n R) (g : GeneralLinearGroup R (n → R)) (c : Rˣ) :
    (g, c) ∈ similitudeGroup (Matrix.toBilin' S) ↔
      (LinearMap.toMatrix' (g : Module.End R (n → R)))ᵀ * S *
        LinearMap.toMatrix' (g : Module.End R (n → R)) = (c : R) • S := by
  show (∀ u v, _ = _) ↔ _
  generalize hA : LinearMap.toMatrix' (g : Module.End R (n → R)) = A
  have hg : (g : Module.End R (n → R)) = Matrix.toLin' A := by
    rw [← hA, Matrix.toLin'_toMatrix']
  simp only [hg, toBilin'_toLin']
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.toBilin'_single, Matrix.toBilin'_single] at this
    rw [this, Matrix.smul_apply, smul_eq_mul]
  · intro h u v
    simp only [h, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The standard form `ψ₂(u, v) = u₀ v₁ - u₁ v₀` on `R²`. -/
local notation "ψ₂" R:max => Matrix.toBilin' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R)

/-- The standard basis of `R^{ι ⊕ ι}` is symplectic for the form with Gram matrix
`fromBlocks 0 1 (-1) 0`, so `ψ(e_i, e_{-i}) = +1` (Milne's sign, not Mathlib's `J`). -/
theorem isSymplecticBasis_basisFun {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] :
    (Matrix.toBilin' (fromBlocks 0 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R)).IsSymplecticBasis
      (Pi.basisFun R (ι ⊕ ι)) := by
  intro x y
  rw [Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toBilin'_single]

/-- The standard basis of the symmetric hyperbolic plane `ψ(e₁, e₋₁) = ψ(e₋₁, e₁) = 1` over `ℝ`
is not symplectic, although `ψ(e₁, e₋₁) = 1` and `ψ(e_{±1}, e_{±1}) = 0`. -/
theorem not_isSymplecticBasis_hyperbolic :
    ¬ (Matrix.toBilin' (fromBlocks 0 1 1 0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)).IsSymplecticBasis
      (Pi.basisFun ℝ (Unit ⊕ Unit)) := by
  intro h
  have := h (Sum.inr ()) (Sum.inl ())
  rw [Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toBilin'_single] at this
  norm_num at this

/-- In dimension `2`, `(g, c) ∈ GSp(ψ₂)` iff `c = det g`; so `GSp(ψ₂) ≅ GL₂`. -/
theorem mem_similitudeGroup_two_iff {R : Type*} [CommRing R]
    (g : GeneralLinearGroup R (Fin 2 → R)) (c : Rˣ) :
    (g, c) ∈ similitudeGroup (ψ₂ R) ↔ (c : R) = LinearMap.det (g : Module.End R (Fin 2 → R)) := by
  rw [mem_similitudeGroup_toBilin', ← LinearMap.det_toMatrix']
  generalize LinearMap.toMatrix' (g : Module.End R (Fin 2 → R)) = A
  have key : Aᵀ * !![0, 1; -1, 0] * A = A.det • !![(0 : R), 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  rw [key]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simpa using this.symm
  · intro h
    rw [h]

/-- In dimension `2` the multiplier is the determinant. -/
theorem multiplier_two {R : Type*} [CommRing R] (x : similitudeGroup (ψ₂ R)) :
    (multiplier (ψ₂ R) x : R) = LinearMap.det (x.1.1 : Module.End R (Fin 2 → R)) := by
  obtain ⟨⟨g, c⟩, hx⟩ := x
  exact (mem_similitudeGroup_two_iff g c).1 hx

/-- Degenerate case: on the zero space every `(g, c)` is a similitude, so `GSp₀ = 𝔾_m`. -/
theorem mem_similitudeGroup_zero {R : Type*} [CommRing R] (ψ : BilinForm R (Fin 0 → R))
    (g : GeneralLinearGroup R (Fin 0 → R)) (c : Rˣ) : (g, c) ∈ similitudeGroup ψ := by
  show ∀ u v, _ = _
  intro u v
  simp only [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, mul_zero]

/-- In dimension `2`, `Sp(ψ₂) = SL₂`. -/
theorem mem_symplecticGroup_two_iff {R : Type*} [CommRing R]
    (g : GeneralLinearGroup R (Fin 2 → R)) :
    g ∈ symplecticGroup (ψ₂ R) ↔ LinearMap.det (g : Module.End R (Fin 2 → R)) = 1 := by
  show (g, 1) ∈ similitudeGroup _ ↔ _
  rw [mem_similitudeGroup_two_iff, Units.val_one, eq_comm]

/-- Agreement: for the form with Gram matrix `fromBlocks 0 1 (-1) 0`, `Sp(ψ)` is Mathlib's
`Matrix.symplecticGroup` (defined with `J = fromBlocks 0 (-1) 1 0`). -/
theorem mem_symplecticGroup_iff_matrix {R l : Type*} [CommRing R] [Fintype l] [DecidableEq l]
    (g : GeneralLinearGroup R (l ⊕ l → R)) :
    g ∈ symplecticGroup (Matrix.toBilin' (fromBlocks 0 1 (-1) 0 : Matrix (l ⊕ l) (l ⊕ l) R)) ↔
      LinearMap.toMatrix' (g : Module.End R (l ⊕ l → R)) ∈ Matrix.symplecticGroup l R := by
  have hS : (fromBlocks 0 1 (-1) 0 : Matrix (l ⊕ l) (l ⊕ l) R) = -Matrix.J l R := by
    rw [Matrix.J, Matrix.fromBlocks_neg]
    simp
  show (g, 1) ∈ similitudeGroup _ ↔ _
  rw [mem_similitudeGroup_toBilin', Units.val_one, one_smul,
    SymplecticGroup.mem_iff', hS, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- The complex structure `J e₀ = e₁`, `J e₁ = -e₀` attached to the standard basis. -/
local notation "Jₛ" => Matrix.toLin' (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

/-- The endomorphism `K = [[1, -1], [1, 0]]` of `ℝ²`. -/
local notation "Kₘ" => Matrix.toLin' (!![1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

theorem stdJ_mul_self : Jₛ * Jₛ = -1 := by
  apply LinearMap.ext
  intro u
  funext i
  fin_cases i <;> simp [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem stdJ_compat (u v : Fin 2 → ℝ) : (ψ₂ ℝ) (Jₛ u) (Jₛ v) = (ψ₂ ℝ) u v := by
  simp [Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem stdJ_pos (u : Fin 2 → ℝ) (hu : u ≠ 0) : 0 < (ψ₂ ℝ) u (Jₛ u) := by
  have h : (ψ₂ ℝ) u (Jₛ u) = u 0 * u 0 + u 1 * u 1 := by
    simp [Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  rw [h]
  by_contra hle
  rw [not_lt] at hle
  have h0 : u 0 * u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
  have h1 : u 1 * u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
  apply hu
  funext i
  fin_cases i
  · simpa using mul_self_eq_zero.mp h0
  · simpa using mul_self_eq_zero.mp h1

/-- Test (Milne, p. 68): the complex structure of a symplectic basis, `J e₁ = e₋₁`,
`J e₋₁ = -e₁`, is positive: `J ∈ X⁺`. -/
theorem stdJ_mem_pos : Jₛ ∈ posComplexStructures (ψ₂ ℝ) := by
  rw [posComplexStructures, Set.mem_ofPred_eq]
  exact ⟨stdJ_mul_self, stdJ_compat, stdJ_pos⟩

/-- Its negative `-J` is a negative complex structure: `-J ∈ X⁻`. -/
theorem neg_stdJ_mem_neg : -Jₛ ∈ negComplexStructures (ψ₂ ℝ) := by
  rw [negComplexStructures, Set.mem_ofPred_eq]
  refine ⟨(neg_mul_neg _ _).trans stdJ_mul_self, fun u v => ?_, fun u hu => ?_⟩
  · simp only [LinearMap.neg_apply, map_neg, neg_neg, stdJ_compat]
  · rw [LinearMap.neg_apply, map_neg]
    exact neg_lt_zero.mpr (stdJ_pos u hu)

/-- Both `J` and `-J` lie in `X = X⁺ ⊔ X⁻`, and `J ∉ X⁻`. -/
theorem stdJ_mem_definite : Jₛ ∈ definiteComplexStructures (ψ₂ ℝ) ∧
    -Jₛ ∈ definiteComplexStructures (ψ₂ ℝ) ∧ Jₛ ∉ negComplexStructures (ψ₂ ℝ) := by
  refine ⟨Set.mem_union_left _ stdJ_mem_pos, Set.mem_union_right _ neg_stdJ_mem_neg, ?_⟩
  rw [negComplexStructures, Set.mem_ofPred_eq]
  rintro ⟨-, -, h⟩
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 0
  have h1 := h ![1, 0] hne
  have h2 := stdJ_pos ![1, 0] hne
  linarith

/-- Non-instance: `K = [[1, -1], [1, 0]]` preserves `ψ₂` and `ψ₂(u, Ku) > 0` for `u ≠ 0`, but
`K² ≠ -1`, so `K ∉ X⁺`. -/
theorem not_mem_pos_of_sq_ne :
    (∀ u v, (ψ₂ ℝ) (Kₘ u) (Kₘ v) =
        (ψ₂ ℝ) u v) ∧
      (∀ u, u ≠ 0 → 0 < (ψ₂ ℝ) u (Kₘ u)) ∧
      Kₘ ∉ posComplexStructures (ψ₂ ℝ) := by
  refine ⟨fun u v => ?_, fun u hu => ?_, ?_⟩
  · simp [Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  · have h : (ψ₂ ℝ) u (Kₘ u) = u 0 * u 0 - u 0 * u 1 + u 1 * u 1 := by
      simp [Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    rw [h]
    by_contra hle
    rw [not_lt] at hle
    have h0 : u 0 * u 0 = 0 := by
      nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 0 - u 1)]
    have h1 : u 1 * u 1 = 0 := by
      nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 0 - u 1)]
    apply hu
    funext i
    fin_cases i
    · simpa using mul_self_eq_zero.mp h0
    · simpa using mul_self_eq_zero.mp h1
  · rw [posComplexStructures, Set.mem_ofPred_eq]
    rintro ⟨h, -, -⟩
    have := congrFun (LinearMap.congr_fun h ![1, 0]) 0
    norm_num [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- Degenerate case: on the zero space `X⁺ = X⁻ = {0}` (the zero endomorphism squares to `-1`). -/
theorem complexStructures_zero (ψ : BilinForm ℝ (Fin 0 → ℝ)) :
    posComplexStructures ψ = {0} ∧ negComplexStructures ψ = {0} := by
  have hJ : ∀ J : Module.End ℝ (Fin 0 → ℝ), J = 0 := fun J =>
    LinearMap.ext fun u => Subsingleton.elim _ _
  have hsq : (0 : Module.End ℝ (Fin 0 → ℝ)) * 0 = -1 := LinearMap.ext fun u => Subsingleton.elim _ _
  have hc : ∀ u v : Fin 0 → ℝ,
      ψ ((0 : Module.End ℝ (Fin 0 → ℝ)) u) ((0 : Module.End ℝ (Fin 0 → ℝ)) v) = ψ u v := by
    intro u v
    simp [Subsingleton.elim u 0, Subsingleton.elim v 0]
  constructor
  · ext J
    rw [posComplexStructures, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun _ => hJ J, fun h => ?_⟩
    subst h
    exact ⟨hsq, hc, fun u hu => absurd (Subsingleton.elim u 0) hu⟩
  · ext J
    rw [negComplexStructures, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun _ => hJ J, fun h => ?_⟩
    subst h
    exact ⟨hsq, hc, fun u hu => absurd (Subsingleton.elim u 0) hu⟩

/-- The standard form on `ℝ⁴ = ℝ^{Fin 2 ⊕ Fin 2}`. -/
local notation "ψ₄" => Matrix.toBilin' (fromBlocks 0 1 (-1) 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)

/-- `D = diag(1, 1, -1, -1)`, an involution. -/
noncomputable abbrev diagD : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 0 0 (-1)

theorem diagD_mul_self : diagD * diagD = 1 := by
  rw [diagD, fromBlocks_multiply]
  simp [← fromBlocks_one]

/-- `D` as an element of `GL(ℝ⁴)`. -/
noncomputable def gD : GeneralLinearGroup ℝ (Fin 2 ⊕ Fin 2 → ℝ) :=
  ⟨Matrix.toLin' diagD, Matrix.toLin' diagD,
    LinearMap.ext fun u => by
      rw [Module.End.mul_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        diagD_mul_self, Matrix.one_mulVec, Module.End.one_apply],
    LinearMap.ext fun u => by
      rw [Module.End.mul_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        diagD_mul_self, Matrix.one_mulVec, Module.End.one_apply]⟩

theorem gD_mem : (gD, -1) ∈ similitudeGroup ψ₄ := by
  rw [mem_similitudeGroup_toBilin']
  have hg : (gD : Module.End ℝ (Fin 2 ⊕ Fin 2 → ℝ)) = Matrix.toLin' diagD := rfl
  rw [hg, LinearMap.toMatrix'_toLin', diagD, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, Units.val_neg, Units.val_one, fromBlocks_smul]
  simp

/-- Non-instance in dimension `4`: `(diag(1, 1, -1, -1), -1)` is a similitude with
`det = 1 > 0` but multiplier `-1`, so it is not in `G(ℝ)⁺` (positivity of `ν`, not of `det`). -/
theorem gD_not_mem_pos : LinearMap.det (gD : Module.End ℝ (Fin 2 ⊕ Fin 2 → ℝ)) = 1 ∧
    (⟨(gD, -1), gD_mem⟩ : similitudeGroup ψ₄) ∉ similitudeGroupPos ψ₄ := by
  constructor
  · have hg : (gD : Module.End ℝ (Fin 2 ⊕ Fin 2 → ℝ)) = Matrix.toLin' diagD := rfl
    rw [hg, LinearMap.det_toLin', diagD, Matrix.det_fromBlocks_zero₂₁]
    norm_num [Matrix.det_neg]
  · rw [similitudeGroupPos, Subgroup.mem_comap, Units.mem_posSubgroup]
    show ¬ (0 : ℝ) < ((-1 : ℝˣ) : ℝ)
    norm_num

end LinearMap.BilinForm
