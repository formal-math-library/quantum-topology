/-
Matrices of operators given by homomorphisms into matrices.
-/
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The operator matrix of a homomorphism `A → Matrix n n A`

A homomorphism `Λ : A → Matrix n n A` gives the matrix of operators `f ↦ (Λ f)_ab`.  With a second
homomorphism contracting `Λ` to the identity it is invertible, and exchange relations between two
of them may be checked on generators.

* `QuantumGroup.QuiverFrobenius.entryOp`, `entryOpT`: the operator matrix and its transposed form.
* `QuantumGroup.QuiverFrobenius.contractionSubalgebra`: where two homomorphisms contract.
* `QuantumGroup.QuiverFrobenius.doubleHom`: two homomorphisms applied in turn.
* `QuantumGroup.QuiverFrobenius.intertwineSubalgebra`: where a matrix intertwines two
  homomorphisms.
-/

noncomputable section

open Matrix

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {n m : Type*} [Fintype n]
  [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The operators `f ↦ (Λ f)_ab`. -/
def entryOp (Λ : A →ₐ[k] Matrix n n A) : Matrix n n (Module.End k A) :=
  Matrix.of fun a b =>
    { toFun := fun f => Λ f a b
      map_add' := fun f g => by simp
      map_smul' := fun r f => by simp }

/-- The operators `f ↦ (Λ f)_ba`. -/
def entryOpT (Λ : A →ₐ[k] Matrix n n A) : Matrix n n (Module.End k A) := (entryOp Λ)ᵀ

@[simp]
theorem entryOp_apply (Λ : A →ₐ[k] Matrix n n A) (a b : n) (f : A) :
    entryOp Λ a b f = Λ f a b := rfl

@[simp]
theorem entryOpT_apply (Λ : A →ₐ[k] Matrix n n A) (a b : n) (f : A) :
    entryOpT Λ a b f = Λ f b a := rfl

theorem entryOp_apply_one (Λ : A →ₐ[k] Matrix n n A) (a b : n) :
    entryOp Λ a b 1 = (1 : Matrix n n A) a b := by simp

theorem entryOpT_apply_one (Λ : A →ₐ[k] Matrix n n A) (a b : n) :
    entryOpT Λ a b 1 = (1 : Matrix n n A) a b := by
  simp [Matrix.one_apply, eq_comm]

/-- `Ψ_ab ∘ L f = ∑ L (Λ f)_am ∘ Ψ_mb`. -/
theorem entryOp_mul_mulLeft (Λ : A →ₐ[k] Matrix n n A) (a b : n) (f : A) :
    entryOp Λ a b * Algebra.lmul k A f = ∑ c, Algebra.lmul k A (Λ f a c) * entryOp Λ c b := by
  ext x
  simp [Module.End.mul_apply, LinearMap.sum_apply, Matrix.mul_apply]

/-- `Ψ'_ab ∘ L f = ∑ L (Λ f)_mb ∘ Ψ'_am`. -/
theorem entryOpT_mul_mulLeft (Λ : A →ₐ[k] Matrix n n A) (a b : n) (f : A) :
    entryOpT Λ a b * Algebra.lmul k A f = ∑ c, Algebra.lmul k A (Λ f b c) * entryOpT Λ a c := by
  ext x
  simp [Module.End.mul_apply, LinearMap.sum_apply, Matrix.mul_apply]

/-- The elements on which `Λ'` and `Λ` contract to the identity in both orders. -/
def contractionSubalgebra (Λ Λ' : A →ₐ[k] Matrix n n A) : Subalgebra k A where
  carrier := {f | (∀ a c, ∑ b, Λ' (Λ f b c) b a = if a = c then f else 0) ∧
    ∀ a c, ∑ b, Λ (Λ' f c b) a b = if a = c then f else 0}
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun a c => ?_, fun a c => ?_⟩
    · simp only [map_mul, Matrix.mul_apply, map_sum, Matrix.sum_apply]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans ?_
      simp only [← Finset.sum_mul, hf, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, ← Finset.mul_sum, hg, mul_ite, mul_zero]
    · simp only [map_mul, Matrix.mul_apply, map_sum, Matrix.sum_apply]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans ?_
      simp only [← Finset.mul_sum, hg', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, ← Finset.sum_mul, hf', ite_mul, zero_mul]
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun a c => ?_, fun a c => ?_⟩ <;>
      simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib, hf, hf', hg, hg'] <;>
      split_ifs <;> simp
  algebraMap_mem' r := by
    refine ⟨fun a c => ?_, fun a c => ?_⟩
    · rw [Finset.sum_eq_single c (fun b _ hb => by simp [Matrix.algebraMap_matrix_apply, hb])
        (by simp)]
      simp [Matrix.algebraMap_matrix_apply, eq_comm]
    · rw [Finset.sum_eq_single c
        (fun b _ hb => by simp [Matrix.algebraMap_matrix_apply, hb.symm]) (by simp)]
      simp [Matrix.algebraMap_matrix_apply]

theorem entryOp_mul_entryOpT {Λ Λ' : A →ₐ[k] Matrix n n A}
    (h : contractionSubalgebra Λ Λ' = ⊤) : entryOp Λ * entryOpT Λ' = 1 := by
  ext a c f
  have hf : f ∈ contractionSubalgebra Λ Λ' := h ▸ Algebra.mem_top
  rw [Matrix.mul_apply, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, entryOp_apply, entryOpT_apply]
  rw [hf.2 a c]
  by_cases hac : a = c <;> simp [hac, Matrix.one_apply]

theorem entryOpT_mul_entryOp {Λ Λ' : A →ₐ[k] Matrix n n A}
    (h : contractionSubalgebra Λ Λ' = ⊤) : entryOpT Λ' * entryOp Λ = 1 := by
  ext a c f
  have hf : f ∈ contractionSubalgebra Λ Λ' := h ▸ Algebra.mem_top
  rw [Matrix.mul_apply, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, entryOp_apply, entryOpT_apply]
  rw [hf.1 a c]
  by_cases hac : a = c <;> simp [hac, Matrix.one_apply]

/-- `Λ₁`, then `Λ₂` on every entry: the entry at `((a, b), (c, e))` is `(Λ₂ (Λ₁ f)_ac)_be`. -/
def doubleHom (Λ₁ : A →ₐ[k] Matrix n n A) (Λ₂ : A →ₐ[k] Matrix m m A) :
    A →ₐ[k] Matrix (n × m) (n × m) A :=
  ((Matrix.compAlgEquiv n m A k).toAlgHom.comp Λ₂.mapMatrix).comp Λ₁

theorem doubleHom_apply (Λ₁ : A →ₐ[k] Matrix n n A) (Λ₂ : A →ₐ[k] Matrix m m A) (f : A)
    (x y : n × m) : doubleHom Λ₁ Λ₂ f x y = Λ₂ (Λ₁ f x.1 y.1) x.2 y.2 := rfl

/-- The elements `f` with `M E(f) = F(f) M`, for a scalar matrix `M`. -/
def intertwineSubalgebra (M : Matrix n n k) (E F : A →ₐ[k] Matrix n n A) : Subalgebra k A where
  carrier := {f | M.map (algebraMap k A) * E f = F f * M.map (algebraMap k A)}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq, map_mul] at hf hg ⊢
    rw [← mul_assoc, hf, mul_assoc, hg, ← mul_assoc]
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq, map_add, mul_add, add_mul] at hf hg ⊢
    rw [hf, hg]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes, Algebra.commutes]

/-- The exchange of two operator matrices from an intertwining matrix. -/
theorem entryOp_exchange {M : Matrix (n × m) (n × m) k} {Λ₁ : A →ₐ[k] Matrix n n A}
    {Λ₂ : A →ₐ[k] Matrix m m A}
    (h : intertwineSubalgebra M (doubleHom Λ₁ Λ₂)
      ((Matrix.reindexAlgEquiv k A (Equiv.prodComm m n)).toAlgHom.comp (doubleHom Λ₂ Λ₁)) = ⊤) :
    M.map (algebraMap k (Module.End k A)) *
        kroneckerMap (· * ·) (1 : Matrix n n (Module.End k A)) (entryOp Λ₂) *
        kroneckerMap (· * ·) (entryOp Λ₁) (1 : Matrix m m (Module.End k A)) =
      kroneckerMap (· * ·) (entryOp Λ₁) (1 : Matrix m m (Module.End k A)) *
        kroneckerMap (· * ·) (1 : Matrix n n (Module.End k A)) (entryOp Λ₂) *
        M.map (algebraMap k (Module.End k A)) := by
  ext x y f
  have hf : f ∈ intertwineSubalgebra M (doubleHom Λ₁ Λ₂)
      ((Matrix.reindexAlgEquiv k A (Equiv.prodComm m n)).toAlgHom.comp (doubleHom Λ₂ Λ₁)) :=
    h ▸ Algebra.mem_top
  have e := congrFun (congrFun (hf : _ = _) x) y
  simp only [Matrix.mul_apply, Matrix.map_apply, AlgHom.coe_comp, Function.comp_apply] at e
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    LinearMap.sum_apply, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
    doubleHom_apply] at e ⊢
  convert e using 1

end QuantumGroup.QuiverFrobenius
