/-
The slice of the clasp element of the h-adic quantum group of rank one along the quantum trace of
the vector representation.
-/
import Canon.QuantumGroup.UhClasp
import Canon.Lemmas.QuantumGroup.UhHopfLinkValue
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.TensorInjective
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The clasp element of `U_h(𝔰𝔩₂)` sliced along the vector representation

Let `R = D Θ⁻¹` be the universal R-matrix of the `h`-adic quantum group of rank one along the
one-letter word and `c = (S ⊗̂ id)(R₂₁ R)` its clasp element.  For a representation `ρ` on
`k⟦X⟧²` in which `E`, `F`, `H` act by the standard matrices of `𝔰𝔩₂`, and an element `g` that
acts by a diagonal matrix `(g₀, g₁)`, this file computes the image of `c` under the extension
to the completed tensor square of `a ⊗ b ↦ tr (ρ (g b)) • a`:

`(id ⊗̂ tr (ρ (g ·)))(c) = g₀ • K⁻¹ + g₁ • ((v - v⁻¹)² v⁻¹ • F E + K)`.

The second leg is evaluated by an algebra map `A ⊗̂ B → Mat_n(A)`, `a ⊗̂ b ↦ (ρ(b)_{ij} • a)`,
under which the factors of `R₂₁ R` become triangular and diagonal matrices of order two.

## Main definitions and results

* `Hadic.matrixSlice k ρ`: the algebra map `A ⊗̂ B → Mat_n(A)` of a matrix representation `ρ`
  of `B`.
* `Hadic.completedTensorSliceLeft_trace_mulLeft`: the slice along `b ↦ tr (ρ (g b))` in terms
  of the entries of `matrixSlice`.
* `Hadic.exp_diagonal_smul`: the exponential of a diagonal matrix over a complete algebra.
* `QuantumGroup.UhB.matrixSlice_completedTensorComm_mul_rMatrixOp_singleton`: the diagonal
  entries `K` and `(v - v⁻¹)² v⁻¹ • E F + K⁻¹` of the image of `R₂₁ R` in rank one.
* `QuantumGroup.UhB.completionLinearLift_trace_claspElement_vector`: the value above.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] {n : Type*}

/-- Square matrices over an algebra that is separated and complete for the ideal `(X)` are
separated and complete. -/
theorem isAdicComplete_matrix_of_isAdicComplete [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Matrix n n A) :=
  haveI : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (n → A) :=
    isAdicComplete_pi (X : k⟦X⟧) (M := A) n
  isAdicComplete_pi (X : k⟦X⟧) (M := n → A) n

attribute [local instance] isAdicComplete_matrix_of_isAdicComplete

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] [Fintype n] [DecidableEq n]

/-- The algebra map `A ⊗̂ B → Mat_n(A)` of a matrix representation `ρ` of `B`: it sends
`a ⊗̂ b` to the matrix with the entries `ρ(b)_{ij} • a`. -/
noncomputable def matrixSlice (ρ : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) :
    completedTensor k A B →ₐ[k⟦X⟧] Matrix n n A :=
  completedTensorLift k (Matrix.scalarAlgHom n k⟦X⟧) ((Algebra.ofId k⟦X⟧ A).mapMatrix.comp ρ)
    fun a b => by
      rw [Matrix.scalarAlgHom_apply, Matrix.scalar_commute_iff]
      ext i j
      simp [Algebra.commutes]

/-- The entries of the image of `a ⊗̂ b` under `matrixSlice`: `ρ(b)_{ij} • a`. -/
theorem matrixSlice_tmul (ρ : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (a : A) (b : B) (i j : n) :
    matrixSlice k ρ (tmul k a b) i j = ρ b i j • a := by
  rw [matrixSlice, completedTensorLift_tmul]
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Algebra.smul_def,
    Algebra.commutes]

/-- The slice along the form `b ↦ tr (ρ (g b))`. -/
theorem completedTensorSliceLeft_trace_mulLeft (ρ : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (g : B)
    (x : completedTensor k A B) :
    completedTensorSliceLeft (Matrix.traceLinearMap n k⟦X⟧ k⟦X⟧ ∘ₗ ρ.toLinearMap ∘ₗ
        LinearMap.mulLeft k⟦X⟧ g) x = ∑ i, ∑ j, ρ g i j • matrixSlice k ρ x j i := by
  have h : completedTensorSliceLeft (A := A) (Matrix.traceLinearMap n k⟦X⟧ k⟦X⟧ ∘ₗ
      ρ.toLinearMap ∘ₗ LinearMap.mulLeft k⟦X⟧ g) =
      ∑ i, ∑ j, ρ g i j • (Matrix.entryLinearMap k⟦X⟧ A j i ∘ₗ (matrixSlice k ρ).toLinearMap) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [completedTensorSliceLeft, completionLinearLift_lift_tmul]
      simp only [LinearMap.compl₂_apply, LinearMap.flip_apply, LinearMap.lsmul_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul,
        Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply,
        matrixSlice_tmul, Finset.sum_smul, smul_smul]
  rw [h]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Matrix.entryLinearMap_apply, AlgHom.toLinearMap_apply]

/-- The slice of `(S ⊗̂ id)(x)` is the image under `S` of the slice of `x`. -/
theorem completedTensorSliceLeft_completionLinearMap_map_id (S : A →ₗ[k⟦X⟧] A)
    (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (x : completedTensor k A B) :
    completedTensorSliceLeft ψ (completionLinearMap k (TensorProduct.map S LinearMap.id) x) =
      S (completedTensorSliceLeft ψ x) := by
  have h : completedTensorSliceLeft (A := A) ψ ∘ₗ
      completionLinearMap k (TensorProduct.map S LinearMap.id) =
        S ∘ₗ completedTensorSliceLeft ψ :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, completionLinearMap_map_tmul, LinearMap.comp_apply,
        completedTensorSliceLeft, completionLinearLift_lift_tmul, completionLinearLift_lift_tmul]
      simp
  exact LinearMap.congr_fun h x

section Exp

variable [Algebra ℚ k]

/-- The exponential of a diagonal matrix of multiples of `h` over a separated and complete
algebra is the diagonal matrix of the exponentials of the entries. -/
theorem exp_diagonal_smul (d : n → A) :
    exp k (Matrix.diagonal fun i => (X : k⟦X⟧) • d i) =
      Matrix.diagonal fun i => exp k ((X : k⟦X⟧) • d i) := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (n → A) :=
    isAdicComplete_pi (X : k⟦X⟧) (M := A) n
  have h1 := map_exp k (Matrix.diagonalAlgHom k⟦X⟧ : (n → A) →ₐ[k⟦X⟧] Matrix n n A)
    (x := fun i => (X : k⟦X⟧) • d i) ⟨d, rfl⟩
  have h2 : exp k (fun i => (X : k⟦X⟧) • d i) = fun i => exp k ((X : k⟦X⟧) • d i) :=
    funext fun i => map_exp k (Pi.evalAlgHom k⟦X⟧ (fun _ : n => A) i)
      (x := fun i => (X : k⟦X⟧) • d i) ⟨d, rfl⟩
  rw [h2] at h1
  exact h1.symm

end Exp

end Hadic

namespace QuantumGroup

namespace UhB

attribute [local instance] Hadic.isAdicComplete_matrix_of_isAdicComplete

section Matrices

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The two diagonal entries of the product `D (1 + a N₁) D (1 + a N₂)` of matrices of order
two, for a diagonal matrix `D`, a lower triangular `N₁` and an upper triangular `N₂`. -/
theorem diagonal_mul_one_add_mul_apply (u u' e f : A) (a : k⟦X⟧) :
    (Matrix.diagonal ![u, u'] * (1 + a • !![0, 0; e, 0]) *
        (Matrix.diagonal ![u, u'] * (1 + a • !![0, f; 0, 0]))) 0 0 = u * u ∧
      (Matrix.diagonal ![u, u'] * (1 + a • !![0, 0; e, 0]) *
        (Matrix.diagonal ![u, u'] * (1 + a • !![0, f; 0, 0]))) 1 1 =
          (a ^ 2) • (u' * e * u * f) + u' * u' := by
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
      pow_two, smul_smul, mul_assoc]

end Matrices

section RankOne

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)

omit [Fintype I] in
/-- The slice of `Θ⁻¹` along the vector representation: `1 + (v - v⁻¹) • F` above the
diagonal. -/
theorem matrixSlice_inverse_quasiRMatrixOp_singleton (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) :
    Hadic.matrixSlice k ρ (Ring.inverse (quasiRMatrixOp k C t [i])) =
      1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        !![0, F k C t i; 0, 0] := by
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k t (C.d i)
  have hN : Hadic.matrixSlice k ρ (Hadic.tmul k (F k C t i) (E k C t i)) =
      !![0, F k C t i; 0, 0] := by
    ext a b
    rw [Hadic.matrixSlice_tmul, hE]
    fin_cases a <;> fin_cases b <;> simp
  have hsq : (!![0, F k C t i; 0, 0] : Matrix (Fin 2) (Fin 2) (UhB k C t)) ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [inverse_quasiRMatrixOp_singleton, hc',
    Hadic.map_qExp_of_sq_eq_zero k _ _
      ⟨c' • Hadic.tmul k (F k C t i) (E k C t i), by rw [mul_smul]⟩
      (by rw [map_smul, hN, smul_pow, hsq, smul_zero]),
    map_smul, hN]

omit [Fintype I] in
/-- The slice of the flip of `Θ⁻¹` along the vector representation: `1 + (v - v⁻¹) • E` below
the diagonal. -/
theorem matrixSlice_completedTensorComm_inverse_quasiRMatrixOp_singleton (i : I)
    (hF : ρ (F k C t i) = !![0, 0; 1, 0]) :
    Hadic.matrixSlice k ρ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Ring.inverse (quasiRMatrixOp k C t [i]))) =
      1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        !![0, 0; E k C t i, 0] := by
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k t (C.d i)
  have hN : ((Hadic.matrixSlice k ρ).comp (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)))
      (Hadic.tmul k (F k C t i) (E k C t i)) = !![0, 0; E k C t i, 0] := by
    ext a b
    rw [AlgHom.comp_apply, Hadic.completedTensorComm_tmul, Hadic.matrixSlice_tmul, hF]
    fin_cases a <;> fin_cases b <;> simp
  have hsq : (!![0, 0; E k C t i, 0] : Matrix (Fin 2) (Fin 2) (UhB k C t)) ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← AlgHom.comp_apply, inverse_quasiRMatrixOp_singleton, hc',
    Hadic.map_qExp_of_sq_eq_zero k _ _
      ⟨c' • Hadic.tmul k (F k C t i) (E k C t i), by rw [mul_smul]⟩
      (by rw [map_smul, hN, smul_pow, hsq, smul_zero]),
    map_smul, hN]

/-- In rank one, an algebra map on the completed tensor square with values in the matrices of
order two that sends `H ⊗̂ H` to the diagonal matrix `(H, -H)` sends the Cartan part
`exp (s h (d / 2) • H ⊗̂ H)` to the diagonal matrix with the entries `exp (s h (d / 2) H)` and
`exp (-s h (d / 2) H)`. -/
theorem map_cartan_of_map_tmul_H_H [Subsingleton I] (i : I)
    (φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2) (Fin 2) (UhB k C t))
    (hφ : φ (Hadic.tmul k (H k C t i) (H k C t i)) =
      Matrix.diagonal ![H k C t i, -H k C t i]) (s : k⟦X⟧) :
    φ (rMatrix.cartan k C t s) =
      Matrix.diagonal ![Hadic.exp k
          ((X * (s * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) • H k C t i),
        Hadic.exp k
          ((X * (s * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) • -H k C t i)] := by
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h : (C.d i : ℚ) * rMatrix.invPairing C i i * C.d i = C.d i / 2 := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  unfold rMatrix.cartan
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, h,
    Hadic.map_exp_mul_smul k φ s, map_smul, hφ]
  have e : ((X * s : k⟦X⟧) • (PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
      Matrix.diagonal ![H k C t i, -H k C t i]) =
      Matrix.diagonal fun j : Fin 2 => (X : k⟦X⟧) •
        ((s * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) • ![H k C t i, -H k C t i] j) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [smul_smul, mul_assoc]
  rw [e, Hadic.exp_diagonal_smul]
  congr 1
  funext j
  fin_cases j <;> simp [smul_smul]

omit [Fintype I] [DecidableEq I] in
/-- `exp (s h H_i) E_i = e^{2 s h} E_i exp (s h H_i)`. -/
theorem exp_smul_H_mul_E (i : I) (s : k⟦X⟧) :
    Hadic.exp k ((X * s : k⟦X⟧) • H k C t i) * E k C t i =
      (PowerSeries.exp k).subst (PowerSeries.C ((C.cartan i i : ℤ) : k) * (X * s)) •
        (E k C t i * Hadic.exp k ((X * s : k⟦X⟧) • H k C t i)) := by
  rw [← cartanEval_exp_eq_exp]
  exact cartanEval_exp_mul_of_sub_eq_zsmul s (H_mul_E_sub k C t i i)

/-- In rank one, the diagonal of the slice of `R₂₁ R` along the vector representation, for
`R = D Θ⁻¹` along the one-letter word: the entries `K` and
`(v - v⁻¹)² v⁻¹ • E F + K⁻¹`. -/
theorem matrixSlice_completedTensorComm_mul_rMatrixOp_singleton [Subsingleton I]
    (hC : C.IsFiniteType) (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0])
    (hF : ρ (F k C t i) = !![0, 0; 1, 0]) (hH : ρ (H k C t i) = !![1, 0; 0, -1]) :
    Hadic.matrixSlice k ρ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (rMatrixOp k C t hC [i]) * rMatrixOp k C t hC [i]) 0 0 = (K k C t i : UhB k C t) ∧
      Hadic.matrixSlice k ρ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (rMatrixOp k C t hC [i]) * rMatrixOp k C t hC [i]) 1 1 =
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
          (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • (E k C t i * F k C t i) +
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have hR : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  have hHH1 : Hadic.matrixSlice k ρ (Hadic.tmul k (H k C t i) (H k C t i)) =
      Matrix.diagonal ![H k C t i, -H k C t i] := by
    ext a b
    rw [Hadic.matrixSlice_tmul, hH]
    fin_cases a <;> fin_cases b <;> simp
  have hHH2 : ((Hadic.matrixSlice k ρ).comp
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)))
      (Hadic.tmul k (H k C t i) (H k C t i)) = Matrix.diagonal ![H k C t i, -H k C t i] := by
    rw [AlgHom.comp_apply, Hadic.completedTensorComm_tmul, hHH1]
  rw [hR]
  simp only [map_mul]
  rw [← AlgHom.comp_apply (Hadic.matrixSlice k ρ)
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)) (rMatrix.cartan k C t t),
    map_cartan_of_map_tmul_H_H i _ hHH2, map_cartan_of_map_tmul_H_H i _ hHH1,
    matrixSlice_completedTensorComm_inverse_quasiRMatrixOp_singleton ρ i hF,
    matrixSlice_inverse_quasiRMatrixOp_singleton ρ i hE]
  obtain ⟨h00, h11⟩ := diagonal_mul_one_add_mul_apply
    (Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) • H k C t i))
    (Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) • -H k C t i))
    (E k C t i) (F k C t i)
    (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))
  rw [h00, h11]
  have hσ : (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) * 2 = C.d i • t := by
    have h2 : (2 : k⟦X⟧) = PowerSeries.C (algebraMap ℚ k 2) := by
      rw [map_ofNat, map_ofNat]
    rw [mul_assoc, h2, ← map_mul, ← map_mul, div_mul_cancel₀ _ (two_ne_zero' ℚ), map_natCast,
      map_natCast, nsmul_eq_mul, mul_comm]
  have huu : Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
      H k C t i) * Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
      H k C t i) = (K k C t i : UhB k C t) := by
    rw [K_eq_exp, ← Hadic.exp_mul_smul_add k _ (Commute.refl (H k C t i)), ← two_smul k⟦X⟧,
      smul_smul, mul_assoc, hσ]
  have hu'u' : Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
      -H k C t i) * Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
      -H k C t i) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
    rw [K_inv_eq_exp, ← Hadic.exp_mul_smul_add k _ (Commute.refl (-H k C t i)),
      ← two_smul k⟦X⟧, smul_smul, mul_assoc, hσ, smul_neg, mul_neg, neg_smul]
  have hu'u : Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
      -H k C t i) * Hadic.exp k ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
      H k C t i) = 1 := by
    rw [← Hadic.exp_mul_smul_add k _ (Commute.neg_left (Commute.refl (H k C t i))),
      neg_add_cancel, smul_zero, Hadic.exp_zero]
  have huE := exp_smul_H_mul_E (k := k) (C := C) (t := t) i
    (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)))
  have hv : (PowerSeries.exp k).subst (PowerSeries.C ((C.cartan i i : ℤ) : k) *
      (X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [q_pow_val, C.cartan_diag, ← hσ, Int.cast_ofNat, map_ofNat]
    congr 1
    ring
  rw [hv] at huE
  have hEu : E k C t i * Hadic.exp k
      ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) • H k C t i) =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (Hadic.exp k
        ((X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) • H k C t i) *
          E k C t i) := by
    rw [huE, smul_smul, Units.inv_mul, one_smul]
  refine ⟨huu, ?_⟩
  rw [hu'u', mul_assoc _ (E k C t i), hEu, mul_smul_comm, ← mul_assoc, hu'u, one_mul,
    smul_mul_assoc, smul_smul]

end RankOne

section Vector

/-- The slice of the clasp element `c = (S ⊗̂ id)(R₂₁ R)` of `U_h(𝔰𝔩₂)` along the form
`b ↦ tr (ρ (g b))` of the vector representation `ρ`, for an element `g` that acts by the
diagonal matrix `(g₀, g₁)`: the value `g₀ • K⁻¹ + g₁ • ((v - v⁻¹)² v⁻¹ • F E + K)`.  For
`g = K⁻¹`, with `g₀ = v⁻¹` and `g₁ = v`, it is the central element
`(v - v⁻¹)² • F E + v • K + v⁻¹ • K⁻¹`. -/
theorem completionLinearLift_trace_claspElement_vector (k : Type*) [CommRing k] [Algebra ℚ k]
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1])
    (g : UhB k (CartanDatum.typeA 1) (halfParameter k)) (g₀ g₁ : k⟦X⟧)
    (hg : ρ g = !![g₀, 0; 0, g₁]) :
    Hadic.completionLinearLift k
        (TensorProduct.lift
          ((LinearMap.lsmul k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))).flip.compl₂
            (Matrix.traceLinearMap (Fin 2) k⟦X⟧ k⟦X⟧ ∘ₗ ρ.toLinearMap ∘ₗ
              LinearMap.mulLeft k⟦X⟧ g)))
        (claspElement k (CartanDatum.typeA 1)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) =
      g₀ • (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) +
        g₁ • (((((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
            (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            (F k (CartanDatum.typeA 1) (halfParameter k) 0 *
              E k (CartanDatum.typeA 1) (halfParameter k) 0) +
          (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
            UhB k (CartanDatum.typeA 1) (halfParameter k))) := by
  obtain ⟨h00, h11⟩ := matrixSlice_completedTensorComm_mul_rMatrixOp_singleton ρ
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 0 hE hF hH
  have hc : claspElement k (CartanDatum.typeA 1)
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
      ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ =
      Hadic.completionLinearMap k
        (TensorProduct.map (antipode k (CartanDatum.typeA 1) (halfParameter k)) LinearMap.id)
        (Hadic.completedTensorComm k _ _ (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
            rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
              CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) := rfl
  rw [hc]
  change Hadic.completedTensorSliceLeft _ _ = _
  rw [Hadic.completedTensorSliceLeft_completionLinearMap_map_id,
    Hadic.completedTensorSliceLeft_trace_mulLeft]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h11
  simp only [Fin.sum_univ_two, hg, h00, h11, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul, add_zero,
    zero_add]
  rw [map_add, map_smul, map_smul, map_add, map_smul, antipode_K, antipode_K_inv, antipode_mul,
    antipode_E, antipode_F, neg_mul_neg, mul_assoc, Units.mul_inv_cancel_left]

end Vector

end UhB

end QuantumGroup
