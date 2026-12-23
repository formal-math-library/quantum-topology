/-
Unitary comultiplicative matrices: unitarisation, compressions and Kronecker products.
-/
import Canon.Lemmas.QuantumGroup.Haar.Convolution
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner

/-!
# Unitary comultiplicative matrices

With an invariant state every invertible comultiplicative matrix is similar to a unitary one.
Unitary comultiplicative matrices whose entrywise adjoint is invertible are closed under
compressions by isometries with intertwining range projection and under Kronecker products.

## Main definitions

* `QuantumHaar.IsGood Δ v`: comultiplicative, unitary, with invertible entrywise adjoint.

## Main results

* `QuantumHaar.exists_unitarise`: unitarisation.
* `QuantumHaar.IsGood.compress`, `QuantumHaar.IsGood.kronecker`.
-/

noncomputable section

open Matrix FreeOrth CStarAlgebra CStarMinTensor
open scoped Kronecker ComplexOrder

universe u

namespace QuantumHaar

section Scalar

variable {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
variable {ι κ μ : Type*}

/-- Algebra homomorphisms fix scalar matrices. -/
theorem scalarMat_map (φ : R →ₐ[ℂ] S) (T : Matrix κ ι ℂ) :
    (scalarMat R T).map φ = scalarMat S T := by
  ext i j
  simp [scalarMat_apply]

/-- Algebra homomorphisms carry intertwiners to intertwiners. -/
theorem map_mem_intertwiners [Fintype ι] [Fintype κ] (φ : R →ₐ[ℂ] S) {v : Matrix ι ι R}
    {w : Matrix κ κ R} {T : Matrix κ ι ℂ} (hT : T ∈ intertwiners v w) :
    T ∈ intertwiners (v.map φ) (w.map φ) := by
  rw [mem_intertwiners, ← scalarMat_map φ, ← Matrix.map_mul, ← Matrix.map_mul, hT]

variable [StarRing R] [StarModule ℂ R]

/-- The entrywise conjugate of a product of complex matrices. -/
theorem map_star_mul [Fintype κ] (S : Matrix μ κ ℂ) (T : Matrix κ ι ℂ) :
    (S * T).map star = S.map star * T.map star := by
  ext i j
  simp [Matrix.mul_apply]

/-- The entrywise adjoint of a product with a scalar matrix on the left. -/
theorem map_star_scalarMat_mul [Fintype κ] (T : Matrix μ κ ℂ) (v : Matrix κ ι R) :
    (scalarMat R T * v).map star = scalarMat R (T.map star) * v.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul, scalarMat_apply,
    ← algebraMap_star_comm, Algebra.commutes]

/-- The entrywise adjoint of a product with a scalar matrix on the right. -/
theorem map_star_mul_scalarMat [Fintype κ] (v : Matrix μ κ R) (T : Matrix κ ι ℂ) :
    (v * scalarMat R T).map star = v.map star * scalarMat R (T.map star) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul, scalarMat_apply,
    ← algebraMap_star_comm, Algebra.commutes]

/-- The conjugate of an intertwiner intertwines the entrywise adjoints. -/
theorem map_star_mem_intertwiners [Fintype ι] [Fintype κ] {v : Matrix ι ι R}
    {w : Matrix κ κ R} {T : Matrix κ ι ℂ}
    (hT : T ∈ intertwiners v w) : T.map star ∈ intertwiners (v.map star) (w.map star) := by
  rw [mem_intertwiners, ← map_star_scalarMat_mul, ← map_star_mul_scalarMat, hT]

end Scalar

section Kronecker

variable {R : Type*} [Ring R] [StarRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

omit [StarRing R] in
/-- A Kronecker product over a noncommutative ring factors through the two embeddings. -/
theorem kronecker_eq_mul (v : Matrix ι ι R) (w : Matrix κ κ R) :
    v ⊗ₖ w = (v ⊗ₖ (1 : Matrix κ κ R)) * ((1 : Matrix ι ι R) ⊗ₖ w) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

variable (R κ) in
/-- The embedding `v ↦ v ⊗ 1`. -/
def kroneckerLeft : Matrix ι ι R →* Matrix (ι × κ) (ι × κ) R where
  toFun v := v ⊗ₖ (1 : Matrix κ κ R)
  map_one' := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  map_mul' v w := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

variable (R ι) in
/-- The embedding `w ↦ 1 ⊗ w`. -/
def kroneckerRight : Matrix κ κ R →* Matrix (ι × κ) (ι × κ) R where
  toFun w := (1 : Matrix ι ι R) ⊗ₖ w
  map_one' := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : i = j <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  map_mul' v w := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : i = j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

omit [StarRing R] in
/-- The Kronecker product of two invertible matrices is invertible. -/
theorem isUnit_kronecker {v : Matrix ι ι R} {w : Matrix κ κ R} (hv : IsUnit v) (hw : IsUnit w) :
    IsUnit (v ⊗ₖ w) := by
  rw [kronecker_eq_mul]
  exact (hv.map (kroneckerLeft R κ)).mul (hw.map (kroneckerRight R ι))

/-- The Kronecker product of unitary matrices is unitary. -/
theorem kronecker_mem_unitary {v : Matrix ι ι R} {w : Matrix κ κ R}
    (hv : v ∈ unitary (Matrix ι ι R)) (hw : w ∈ unitary (Matrix κ κ R)) :
    v ⊗ₖ w ∈ unitary (Matrix (ι × κ) (ι × κ) R) := by
  rw [kronecker_eq_mul]
  refine mul_mem ?_ ?_
  · have h : star (v ⊗ₖ (1 : Matrix κ κ R)) = star v ⊗ₖ (1 : Matrix κ κ R) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases h : k = l <;>
        simp [Matrix.star_apply, Matrix.kroneckerMap_apply, h, Ne.symm]
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [h]
    · exact ((map_mul (kroneckerLeft R κ) _ _).symm.trans (by rw [hv.1, map_one]))
    · exact ((map_mul (kroneckerLeft R κ) _ _).symm.trans (by rw [hv.2, map_one]))
  · have h : star ((1 : Matrix ι ι R) ⊗ₖ w) = (1 : Matrix ι ι R) ⊗ₖ star w := by
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases h : i = j <;>
        simp [Matrix.star_apply, Matrix.kroneckerMap_apply, h, Ne.symm]
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [h]
    · exact ((map_mul (kroneckerRight R ι) _ _).symm.trans (by rw [hw.1, map_one]))
    · exact ((map_mul (kroneckerRight R ι) _ _).symm.trans (by rw [hw.2, map_one]))

end Kronecker

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {v : Matrix ι ι A}

/-- Comultiplicativity as an identity between matrices over `A ⊗ A`. -/
theorem isComulMat_iff : IsComulMat Δ v ↔ v.map Δ = v.map (inl A A) * v.map (inr A A) := by
  simp only [IsComulMat, ← Matrix.ext_iff, Matrix.map_apply, Matrix.mul_apply, inl_mul_inr]

/-- Compression along `T S` that commutes with `v` and fixes `S` keeps comultiplicativity. -/
theorem IsComulMat.scalarMat_mul_mul (hv : IsComulMat Δ v) (S : Matrix κ ι ℂ) (T : Matrix ι κ ℂ)
    (hP : T * S ∈ intertwiners v v) (hS : S * (T * S) = S) :
    IsComulMat Δ (scalarMat A S * v * scalarMat A T) := by
  rw [isComulMat_iff] at *
  have e : ∀ φ : A →⋆ₐ[ℂ] CStarMinTensor A A, (scalarMat A S * v * scalarMat A T).map φ =
      scalarMat (CStarMinTensor A A) S * v.map φ * scalarMat (CStarMinTensor A A) T := fun φ => by
    rw [Matrix.map_mul, Matrix.map_mul]
    exact congrArg₂ (fun X Y => X * _ * Y) (scalarMat_map φ.toAlgHom S)
      (scalarMat_map φ.toAlgHom T)
  have hc : scalarMat _ (T * S) * v.map (inl A A) = v.map (inl A A) * scalarMat _ (T * S) :=
    map_mem_intertwiners (inl A A).toAlgHom hP
  rw [e, e, e, hv]
  calc scalarMat (CStarMinTensor A A) S * (v.map (inl A A) * v.map (inr A A)) *
          scalarMat (CStarMinTensor A A) T
      = scalarMat (CStarMinTensor A A) S *
          (scalarMat (CStarMinTensor A A) (T * S) * v.map (inl A A)) * v.map (inr A A) *
          scalarMat (CStarMinTensor A A) T := by
        rw [← Matrix.mul_assoc (scalarMat (CStarMinTensor A A) S)
          (scalarMat (CStarMinTensor A A) (T * S)), ← scalarMat_mul, hS]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hc, scalarMat_mul]
        simp only [Matrix.mul_assoc]

variable [DecidableEq ι] [DecidableEq κ]

/-- A unitary comultiplicative matrix with invertible entrywise adjoint. -/
structure IsGood (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (v : Matrix ι ι A) : Prop where
  comul : IsComulMat Δ v
  mem_unitary : v ∈ unitary (Matrix ι ι A)
  isUnit_map_star : IsUnit (v.map star)

/-- An isometry whose range projection is a self-intertwiner compresses to a good matrix. -/
theorem IsGood.compress (hv : IsGood Δ v) {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1)
    (hP : V * Vᴴ ∈ intertwiners v v) : IsGood Δ (compress V v) := by
  refine ⟨hv.comul.scalarMat_mul_mul Vᴴ V hP (by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]),
    (compress_mem hv.mem_unitary hV hP).1, ?_⟩
  obtain ⟨x, hx⟩ := hv.isUnit_map_star
  set X := V.map star
  have hX' : Vᴴ.map star = Xᴴ := by ext i j; simp [X]
  have hX : Xᴴ * X = 1 := by
    rw [← hX', ← map_star_mul, hV, Matrix.map_one _ (star_zero _) (star_one _)]
  have hXP : X * Xᴴ ∈ intertwiners (v.map star) (v.map star) := by
    have := map_star_mem_intertwiners hP
    rwa [show (V * Vᴴ).map star = X * Xᴴ by rw [← hX', map_star_mul]]
      at this
  rw [show (FreeOrth.compress V v).map star = scalarMat A Xᴴ * v.map star * scalarMat A X by
    rw [FreeOrth.compress, map_star_mul_scalarMat, map_star_scalarMat_mul, hX']]
  set M := v.map star
  set N := (↑x⁻¹ : Matrix ι ι A)
  have h1 : M * N = 1 := by rw [← hx]; exact x.mul_inv
  have h2 : N * M = 1 := by rw [← hx]; exact x.inv_mul
  have hM : scalarMat A (X * Xᴴ) * M = M * scalarMat A (X * Xᴴ) := hXP
  have hN : scalarMat A (X * Xᴴ) * N = N * scalarMat A (X * Xᴴ) := by
    calc scalarMat A (X * Xᴴ) * N = N * (M * scalarMat A (X * Xᴴ)) * N := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = N * scalarMat A (X * Xᴴ) := by
          rw [← hM, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hprod : ∀ P Q : Matrix ι ι A, P * Q = 1 →
      scalarMat A (X * Xᴴ) * P = P * scalarMat A (X * Xᴴ) →
      scalarMat A Xᴴ * P * scalarMat A X * (scalarMat A Xᴴ * Q * scalarMat A X) = 1 := by
    intro P Q hPQ hc
    calc scalarMat A Xᴴ * P * scalarMat A X * (scalarMat A Xᴴ * Q * scalarMat A X)
        = scalarMat A Xᴴ * (P * scalarMat A (X * Xᴴ)) * Q * scalarMat A X := by
          simp only [scalarMat_mul, Matrix.mul_assoc]
      _ = scalarMat A (Xᴴ * (X * Xᴴ)) * (P * Q) * scalarMat A X := by
          rw [← hc]; simp only [scalarMat_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hPQ, Matrix.mul_one,
            ← scalarMat_mul, hX, scalarMat_one]
  exact ⟨⟨_, scalarMat A Xᴴ * N * scalarMat A X, hprod M N h1 hM, hprod N M h2 hN⟩, rfl⟩

/-- Kronecker products of good matrices are good. -/
theorem IsGood.kronecker {w : Matrix κ κ A} (hv : IsGood Δ v) (hw : IsGood Δ w) :
    IsGood Δ (v ⊗ₖ w) := by
  refine ⟨hv.comul.kronecker hw.comul, kronecker_mem_unitary hv.mem_unitary hw.mem_unitary, ?_⟩
  have h : (v ⊗ₖ w).map star =
      (w.map star ⊗ₖ v.map star).submatrix (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) := by
    ext p q
    simp [Matrix.kroneckerMap_apply]
  obtain ⟨x, hx⟩ := isUnit_kronecker hw.isUnit_map_star hv.isUnit_map_star
  rw [h, ← hx]
  refine isUnit_iff_exists.2
    ⟨(↑x⁻¹ : Matrix (κ × ι) (κ × ι) A).submatrix (Equiv.prodComm ι κ) (Equiv.prodComm ι κ), ?_, ?_⟩
  · rw [submatrix_mul_equiv, x.mul_inv, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, x.inv_mul, submatrix_one_equiv]

omit [DecidableEq κ] [Fintype κ] in
/-- The one by one identity matrix is good. -/
theorem isGood_one : IsGood Δ (1 : Matrix (Fin 1) (Fin 1) A) :=
  ⟨isComulMat_one, one_mem _, by simp⟩

/-- An invertible comultiplicative matrix is similar to a unitary one, through the square root of
its Gram matrix `h (vᴴ v)`. -/
theorem exists_unitarise {h : StrongDual ℂ A} (hh : IsState h.toLinearMap)
    (hl : ∀ a, leftConv Δ h a = h a • 1) (hv : IsComulMat Δ v) (hu : IsUnit v) :
    ∃ R S : Matrix ι ι ℂ, R * S = 1 ∧ S * R = 1 ∧ IsComulMat Δ (scalarMat A S * v * scalarMat A R) ∧
      scalarMat A S * v * scalarMat A R ∈ unitary (Matrix ι ι A) := by
  set Q : Matrix ι ι ℂ := Matrix.of fun i j => h ((vᴴ * v) i j) with hQ
  have hinv : vᴴ * scalarMat A Q * v = scalarMat A Q := by
    ext i j
    have hij := hl ((vᴴ * v) i j)
    simp only [leftConv, ContinuousLinearMap.comp_apply, comulCLM_apply, Matrix.mul_apply,
      conjTranspose_apply, map_sum, map_mul, StarHomClass.map_star Δ, hv _ i, hv _ j, star_sum,
      star_tmul, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, leftSlice_tmul hh,
      Finset.sum_smul] at hij
    simp only [Matrix.mul_apply, conjTranspose_apply, scalarMat_apply, Finset.sum_mul, hQ, of_apply,
      map_sum, Algebra.algebraMap_eq_smul_one, Finset.mul_sum, mul_smul_comm,
      mul_one, smul_mul_assoc]
    rw [← hij]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hquad : ∀ ξ : ι → ℂ, star ξ ⬝ᵥ (Q *ᵥ ξ) =
      h (∑ k, star (∑ j, ξ j • v k j) * ∑ j, ξ j • v k j) := by
    intro ξ
    simp only [hQ, dotProduct, mulVec, of_apply, Matrix.mul_apply, conjTranspose_apply,
      Pi.star_apply, map_sum, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_eq_mul]
    rw [Finset.sum_comm (γ := ι)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hQpd : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun ξ hξ => ?_
    · ext i j
      simp only [hQ, conjTranspose_apply, of_apply, ← hh.map_star]
      rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hquad]
    have hpos : ∀ k, 0 ≤ h (star (∑ j, ξ j • v k j) * ∑ j, ξ j • v k j) := fun k => hh.nonneg _
    rw [map_sum]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hpos k) fun h0 => hξ ?_
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    funext i
    have hi : ξ i • (1 : A) = ∑ k, w i k * ∑ j, ξ j • v k j := by
      simp only [Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← Matrix.mul_apply, hw, Matrix.one_apply, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := congrArg h hi
    rw [map_smul, hh.map_one, smul_eq_mul, mul_one, map_sum] at this
    rw [this]
    exact Finset.sum_eq_zero fun k _ => hh.mul_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos k).1 h0.symm k (Finset.mem_univ k)) _
  obtain ⟨R, -, hRh, hRQR⟩ := exists_inv_sqrt hQpd
  set S := Q * R with hS
  have hRS : R * S = 1 := by rw [hS, ← Matrix.mul_assoc, hRQR]
  have hSR : S * R = 1 := mul_eq_one_comm.mp hRS
  refine ⟨R, S, hRS, hSR, hv.scalarMat_mul_mul S R (by rw [hRS]; exact one_mem_intertwiners v)
    (by rw [hRS, Matrix.mul_one]), ?_⟩
  have hSh : Sᴴ = S := by
    calc Sᴴ = Sᴴ * (R * S) := by rw [hRS, Matrix.mul_one]
      _ = (R * S)ᴴ * S := by rw [conjTranspose_mul R S, hRh.eq, Matrix.mul_assoc]
      _ = S := by rw [hRS, conjTranspose_one, Matrix.one_mul]
  have hSS : Sᴴ * S = Q := by
    calc Sᴴ * S = S * (R * Q * R) * S := by rw [hRQR, Matrix.mul_one, hSh]
      _ = (S * R) * Q * (R * S) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hSR, hRS, Matrix.one_mul, Matrix.mul_one]
  set M := scalarMat A S * v * scalarMat A R
  have hleft : star M * M = 1 := by
    rw [star_eq_conjTranspose]
    simp only [M, conjTranspose_mul, ← scalarMat_conjTranspose, hRh.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (scalarMat A Sᴴ) (scalarMat A S), ← scalarMat_mul Sᴴ S, hSS,
      ← Matrix.mul_assoc vᴴ, ← Matrix.mul_assoc (vᴴ * scalarMat A Q), hinv, ← scalarMat_mul,
      ← scalarMat_mul, ← Matrix.mul_assoc R Q R, hRQR, scalarMat_one]
  have hscal : ∀ X Y : Matrix ι ι ℂ, X * Y = 1 → scalarMat A X * scalarMat A Y = 1 :=
    fun X Y hXY => by rw [← scalarMat_mul, hXY, scalarMat_one]
  have hunitS : IsUnit (scalarMat A S) :=
    isUnit_iff_exists.2 ⟨_, hscal S R hSR, hscal R S hRS⟩
  have hunitR : IsUnit (scalarMat A R) :=
    isUnit_iff_exists.2 ⟨_, hscal R S hRS, hscal S R hSR⟩
  obtain ⟨x, hx⟩ := (hunitS.mul hu).mul hunitR
  refine Unitary.mem_iff.2 ⟨hleft, ?_⟩
  change (↑x : Matrix ι ι A) = M at hx
  have : star M = (↑x⁻¹ : Matrix ι ι A) := by
    calc star M = star M * (M * ↑x⁻¹) := by rw [← hx, x.mul_inv, Matrix.mul_one]
      _ = ↑x⁻¹ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
  rw [this, ← hx, x.mul_inv]

end QuantumHaar
