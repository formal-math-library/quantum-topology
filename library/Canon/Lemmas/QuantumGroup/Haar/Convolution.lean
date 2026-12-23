/-
Convolution of functionals along a comultiplication with a dense space of matrix coefficients.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Convolution along a comultiplication

For a `*`-homomorphism `Δ : A → A ⊗ A` a matrix `v` is comultiplicative when
`Δ v_ij = ∑ k, v_ik ⊗ v_kj`. When the coefficients of such matrices span a dense subspace, the
convolution of functionals is associative; no triple tensor product is needed.

## Main definitions

* `QuantumHaar.IsComulMat Δ v`, `QuantumHaar.coeffSpan Δ`.
* `QuantumHaar.conv Δ φ ψ`: the functional `(φ ⊗ ψ) Δ`.
* `QuantumHaar.rightConv Δ φ`, `QuantumHaar.leftConv Δ φ`: `(id ⊗ φ) Δ` and `(φ ⊗ id) Δ`.
-/

noncomputable section

open CStarAlgebra CStarMinTensor
open scoped Kronecker

universe u

namespace QuantumHaar

variable {A : Type u} [CStarAlgebra A] (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- A matrix is comultiplicative when `Δ v_ij = ∑ k, v_ik ⊗ v_kj`. -/
def IsComulMat {ι : Type*} [Fintype ι] (v : Matrix ι ι A) : Prop :=
  ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)

/-- The span of the coefficients of the comultiplicative matrices. -/
def coeffSpan : Submodule ℂ A :=
  Submodule.span ℂ {a | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A),
    IsComulMat Δ v ∧ ∃ i j, v i j = a}

/-- The comultiplication as a continuous linear map. -/
def comulCLM : A →L[ℂ] CStarMinTensor A A :=
  LinearMap.mkContinuous { toFun := Δ, map_add' := map_add _, map_smul' := map_smul _ } 1
    fun x => (one_mul ‖x‖).symm ▸ NonUnitalStarAlgHom.norm_apply_le Δ x

/-- The continuous linear map of the comultiplication has the values of `Δ`. -/
theorem comulCLM_apply (a : A) : comulCLM Δ a = Δ a := rfl

/-- The convolution `(φ ⊗ ψ) Δ`. -/
def conv (φ ψ : StrongDual ℂ A) : StrongDual ℂ A := (prodState φ ψ).comp (comulCLM Δ)

/-- The map `(id ⊗ φ) Δ`. -/
def rightConv (φ : StrongDual ℂ A) : A →L[ℂ] A := (rightSlice φ).comp (comulCLM Δ)

/-- The map `(φ ⊗ id) Δ`. -/
def leftConv (φ : StrongDual ℂ A) : A →L[ℂ] A := (leftSlice φ).comp (comulCLM Δ)

variable {Δ} {φ ψ χ : StrongDual ℂ A} {ι : Type*} [Fintype ι]

/-- The convolution of `φ` and `ψ` is `ψ` after `(φ ⊗ id) Δ`. -/
theorem conv_apply (a : A) : conv Δ φ ψ a = ψ (leftConv Δ φ a) := rfl

/-- For states the convolution of `φ` and `ψ` is `φ` after `(id ⊗ ψ) Δ`. -/
theorem conv_apply' (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) (a : A) :
    conv Δ φ ψ a = φ (rightConv Δ ψ a) :=
  prodState_eq_comp_rightSlice hφ hψ _

/-- The convolution of two states is a state. -/
theorem isState_conv (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) :
    IsState (conv Δ φ ψ).toLinearMap :=
  (isState_prodState hφ hψ).comp _ (fun a => NonUnitalStarAlgHom.norm_apply_le Δ a) (map_one Δ)

namespace IsComulMat

variable {v : Matrix ι ι A}

/-- The map `(id ⊗ φ) Δ` multiplies a comultiplicative matrix on the right by its values at `φ`. -/
theorem rightConv_apply (hv : IsComulMat Δ v) (hφ : IsState φ.toLinearMap) (i j : ι) :
    rightConv Δ φ (v i j) = ∑ k, φ (v k j) • v i k := by
  rw [rightConv, ContinuousLinearMap.comp_apply, comulCLM_apply, hv, map_sum]
  simp only [rightSlice_tmul hφ]

/-- The map `(φ ⊗ id) Δ` multiplies a comultiplicative matrix on the left by its values at `φ`. -/
theorem leftConv_apply (hv : IsComulMat Δ v) (hφ : IsState φ.toLinearMap) (i j : ι) :
    leftConv Δ φ (v i j) = ∑ k, φ (v i k) • v k j := by
  rw [leftConv, ContinuousLinearMap.comp_apply, comulCLM_apply, hv, map_sum]
  simp only [leftSlice_tmul hφ]

/-- On a comultiplicative matrix convolution is the product of the matrices of values. -/
theorem conv_apply (hv : IsComulMat Δ v) (hφ : IsState φ.toLinearMap) (i j : ι) :
    conv Δ φ ψ (v i j) = ∑ k, φ (v i k) * ψ (v k j) := by
  rw [QuantumHaar.conv_apply, hv.leftConv_apply hφ, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Reindexing keeps comultiplicativity. -/
theorem reindex (hv : IsComulMat Δ v) {κ : Type*} [Fintype κ] (e : ι ≃ κ) :
    IsComulMat Δ (v.reindex e e) := fun i j => by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hv, ← e.symm.sum_comp]
  rfl

/-- The entries of a comultiplicative matrix are coefficients. -/
theorem mem_coeffSpan (hv : IsComulMat Δ v) (i j : ι) : v i j ∈ coeffSpan Δ :=
  Submodule.subset_span ⟨_, _, hv.reindex (Fintype.equivFin ι), Fintype.equivFin ι i,
    Fintype.equivFin ι j, by simp⟩

/-- The entrywise adjoint is comultiplicative. -/
theorem map_star (hv : IsComulMat Δ v) : IsComulMat Δ (v.map star) := fun i j => by
  simp only [Matrix.map_apply, StarHomClass.map_star Δ, hv i j, star_sum, star_tmul]

/-- The Kronecker product is comultiplicative. -/
theorem kronecker {κ : Type*} [Fintype κ] {w : Matrix κ κ A} (hv : IsComulMat Δ v)
    (hw : IsComulMat Δ w) : IsComulMat Δ (v ⊗ₖ w) := fun p q => by
  simp only [Matrix.kroneckerMap_apply, map_mul, hv p.1 q.1, hw p.2 q.2, Finset.sum_mul_sum,
    tmul_mul_tmul, Fintype.sum_prod_type]

end IsComulMat

/-- The unit matrix of size one is comultiplicative. -/
theorem isComulMat_one : IsComulMat Δ (1 : Matrix (Fin 1) (Fin 1) A) := fun i j => by
  rw [Subsingleton.elim i j, Fintype.sum_subsingleton _ j]
  simp [tmul_one_one]

/-- The unit is a coefficient of a comultiplicative matrix. -/
theorem one_mem_coeffSpan : (1 : A) ∈ coeffSpan Δ := by
  simpa using isComulMat_one.mem_coeffSpan (Δ := Δ) (0 : Fin 1) 0

/-- The span of the coefficients is closed under products. -/
theorem mul_mem_coeffSpan {a b : A} (ha : a ∈ coeffSpan Δ) (hb : b ∈ coeffSpan Δ) :
    a * b ∈ coeffSpan Δ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, v, hv, i, j, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, w, hw, k, r, rfl⟩ := hy
      exact (hv.kronecker hw).mem_coeffSpan (i, k) (j, r)
    | zero => simp
    | add c d _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
  | zero => simp
  | add c d _ _ hc hd => rw [add_mul]; exact add_mem hc hd
  | smul r c _ hc => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hc

/-- The span of the coefficients is closed under the involution. -/
theorem star_mem_coeffSpan {a : A} (ha : a ∈ coeffSpan Δ) : star a ∈ coeffSpan Δ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, v, hv, i, j, rfl⟩ := hx
    exact hv.map_star.mem_coeffSpan i j
  | zero => simp
  | add c d _ _ hc hd => rw [star_add]; exact add_mem hc hd
  | smul r c _ hc => rw [star_smul]; exact Submodule.smul_mem _ _ hc

/-- If the entries of a comultiplicative matrix generate a dense `*`-subalgebra, then the
coefficients are dense. -/
theorem dense_coeffSpan {v : Matrix ι ι A} (hv : IsComulMat Δ v)
    (hd : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : ι × ι => v p.1 p.2) : Set A)) :
    Dense (coeffSpan Δ : Set A) := by
  refine hd.mono fun a ha => ?_
  refine StarAlgebra.adjoin_induction (R := ℂ) (p := fun x _ => x ∈ coeffSpan Δ)
    (by rintro _ ⟨p, rfl⟩; exact hv.mem_coeffSpan _ _)
    (fun r => by rw [Algebra.algebraMap_eq_smul_one]
                 exact Submodule.smul_mem _ r one_mem_coeffSpan)
    (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem_coeffSpan hx hy)
    (fun x _ hx => star_mem_coeffSpan hx) ha

variable (hd : Dense (coeffSpan Δ : Set A))
include hd

/-- With dense coefficients a continuous linear map is determined by its values on coefficients. -/
theorem clm_ext_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : A →L[ℂ] E}
    (h : ∀ (m : ℕ) (v : Matrix (Fin m) (Fin m) A), IsComulMat Δ v → ∀ i j,
      S (v i j) = T (v i j)) : S = T :=
  ContinuousLinearMap.ext_on hd <| by
    rintro _ ⟨m, v, hv, i, j, rfl⟩
    exact h m v hv i j

/-- `(id ⊗ φ) Δ ∘ (id ⊗ ψ) Δ = (id ⊗ φ * ψ) Δ`. -/
theorem rightConv_rightConv (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) (a : A) :
    rightConv Δ φ (rightConv Δ ψ a) = rightConv Δ (conv Δ φ ψ) a := by
  refine DFunLike.congr_fun (clm_ext_coeff hd (S := (rightConv Δ φ).comp (rightConv Δ ψ))
    fun m v hv i j => ?_) a
  simp only [ContinuousLinearMap.comp_apply, hv.rightConv_apply hψ, map_sum, map_smul,
    hv.rightConv_apply hφ, hv.rightConv_apply (isState_conv hφ hψ), hv.conv_apply hφ,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- `(ψ ⊗ id) Δ ∘ (φ ⊗ id) Δ = (φ * ψ ⊗ id) Δ`. -/
theorem leftConv_leftConv (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) (a : A) :
    leftConv Δ ψ (leftConv Δ φ a) = leftConv Δ (conv Δ φ ψ) a := by
  refine DFunLike.congr_fun (clm_ext_coeff hd (S := (leftConv Δ ψ).comp (leftConv Δ φ))
    fun m v hv i j => ?_) a
  simp only [ContinuousLinearMap.comp_apply, hv.leftConv_apply hφ, map_sum, map_smul,
    hv.leftConv_apply hψ, hv.leftConv_apply (isState_conv hφ hψ), hv.conv_apply hφ,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- Convolution of states is associative. -/
theorem conv_assoc (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap)
    (hχ : IsState χ.toLinearMap) :
    conv Δ (conv Δ φ ψ) χ = conv Δ φ (conv Δ ψ χ) :=
  ContinuousLinearMap.ext fun a => by
    rw [conv_apply' (isState_conv hφ hψ) hχ, conv_apply' hφ hψ, rightConv_rightConv hd hψ hχ,
      ← conv_apply' hφ (isState_conv hψ hχ)]

end QuantumHaar
