/-
Partial quantum traces along the comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.QuantumMatrix.RFormKink
import Canon.Lemmas.TensorCat.PartialTrace
import Canon.Lemmas.VerlindeSL.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Partial quantum traces along comodules

Let `Z` be a comodule of `O_q(SL_n)` with the matrix of coefficients `c` and `π` the pivot. For a
map of comodules `g : Y ⊗ Z ⟶ X ⊗ Z` the sum of the blocks of `g` with the coefficients `π (c k p)`
is again a map of comodules `Y ⟶ X`, and it is a partial trace of `g` for the quantum trace. The
proof rests on the identity `∑ S²(a₁) π(a₂) = ∑ π(a₁) a₂`, which makes partial traces weighted by
the pivot maps of comodules.

* `VerlindeSL.hasRightPartialTrace`: every comodule has partial quantum traces on the right.
* `VerlindeSL.hasLeftPartialTrace`: and on the left, as the comodules are braided.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

section LinearAlgebra

variable {n : ℕ} (X : Type*) [AddCommGroup X] [Module ℂ X]

/-- The linear map `x ↦ x ⊗ e_k` into `X ⊗ ℂⁿ`. -/
noncomputable def inclRight (k : Fin n) : X →ₗ[ℂ] X ⊗[ℂ] (Fin n → ℂ) :=
  (TensorProduct.mk ℂ X (Fin n → ℂ)).flip (Pi.single k 1)

/-- The `l`-th coefficient `x ⊗ v ↦ v l • x` of a tensor in `X ⊗ ℂⁿ`. -/
noncomputable def coeffRight (l : Fin n) : X ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] X :=
  (TensorProduct.rid ℂ X).toLinearMap ∘ₗ (LinearMap.proj l).lTensor X

variable {X}

@[simp]
theorem inclRight_apply (k : Fin n) (x : X) : inclRight X k x = x ⊗ₜ[ℂ] Pi.single k 1 := rfl

@[simp]
theorem coeffRight_tmul (l : Fin n) (x : X) (v : Fin n → ℂ) :
    coeffRight X l (x ⊗ₜ[ℂ] v) = v l • x := by
  simp [coeffRight]

/-- A tensor in `X ⊗ ℂⁿ` is the sum of its coefficients times the basis vectors. -/
theorem sum_coeffRight_tmul (t : X ⊗[ℂ] (Fin n → ℂ)) :
    ∑ l, coeffRight X l t ⊗ₜ[ℂ] (Pi.single l 1 : Fin n → ℂ) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x v =>
    simp only [coeffRight_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, h₁, h₂]

/-- The trace of an endomorphism of `X ⊗ ℂⁿ` is the sum of the traces of its diagonal
blocks. -/
theorem trace_eq_sum_trace_coeffRight [Module.Finite ℂ X]
    (T : X ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] X ⊗[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ (X ⊗[ℂ] (Fin n → ℂ)) T =
      ∑ k, LinearMap.trace ℂ X (coeffRight X k ∘ₗ T ∘ₗ inclRight X k) := by
  classical
  let b := Module.Free.chooseBasis ℂ X
  have key : ∀ (t : X ⊗[ℂ] (Fin n → ℂ)) (i : Module.Free.ChooseBasisIndex ℂ X) (k : Fin n),
      (b.tensorProduct (Pi.basisFun ℂ (Fin n))).repr t (i, k) = b.repr (coeffRight X k t) i := by
    intro t i k
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x v => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct (Pi.basisFun ℂ (Fin n))), Matrix.trace,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    key, Module.Basis.tensorProduct_apply, Pi.basisFun_apply]
  rfl

end LinearAlgebra

section RightMul

variable (X : Type*) [AddCommGroup X] [Module ℂ X] {A : Type*} [Ring A] [Algebra ℂ A]

/-- Right multiplication by `a` on the second factor of `X ⊗ A`, as a linear function of
`a`. -/
noncomputable def rmul : A →ₗ[ℂ] X ⊗[ℂ] A →ₗ[ℂ] X ⊗[ℂ] A :=
  LinearMap.lTensorHom X ∘ₗ (LinearMap.mul ℂ A).flip

variable {X}

@[simp]
theorem rmul_tmul (a : A) (x : X) (b : A) : rmul X a (x ⊗ₜ[ℂ] b) = x ⊗ₜ[ℂ] (b * a) := rfl

theorem rmul_rmul (a b : A) (t : X ⊗[ℂ] A) : rmul X b (rmul X a t) = rmul X (a * b) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp [mul_assoc]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem rmul_one (t : X ⊗[ℂ] A) : rmul X (1 : A) t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end RightMul

section Comodule

variable {q : ℂˣ} {n d : ℕ}

/-- The `m`-th coefficient of a tensor `(x ⊗ e_i) ⊗ (b * a)` built from `x ⊗ b`. -/
theorem coeffRight_rTensor_mulTensor (X : FDComod ℂ (OqSL ℂ q n).1) (t : X ⊗[ℂ] (OqSL ℂ q n).1)
    (i m : Fin d) (a : (OqSL ℂ q n).1) :
    (coeffRight X m).rTensor (OqSL ℂ q n).1 (FDComod.mulTensor ℂ X (Fin d → ℂ) (OqSL ℂ q n).1
      (t ⊗ₜ[ℂ] ((Pi.single i 1 : Fin d → ℂ) ⊗ₜ[ℂ] a))) = if i = m then rmul X a t else 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x b =>
    simp only [FDComod.mulTensor_tmul, LinearMap.rTensor_tmul, coeffRight_tmul, Pi.single_apply,
      rmul_tmul]
    by_cases h : i = m
    · simp [h]
    · simp [h, Ne.symm h]
  | add t₁ t₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    split_ifs <;> simp

/-- The `m`-th coefficient of a linear map applied to a tensor `(y ⊗ e_j) ⊗ (b * a)`. -/
theorem coeffRight_rTensor_rTensor_mulTensor (X Y : FDComod ℂ (OqSL ℂ q n).1)
    (G : Y ⊗[ℂ] (Fin d → ℂ) →ₗ[ℂ] X ⊗[ℂ] (Fin d → ℂ)) (t : Y ⊗[ℂ] (OqSL ℂ q n).1) (j m : Fin d)
    (a : (OqSL ℂ q n).1) :
    (coeffRight X m).rTensor (OqSL ℂ q n).1 (G.rTensor (OqSL ℂ q n).1
      (FDComod.mulTensor ℂ Y (Fin d → ℂ) (OqSL ℂ q n).1
        (t ⊗ₜ[ℂ] ((Pi.single j 1 : Fin d → ℂ) ⊗ₜ[ℂ] a)))) =
      rmul X a ((coeffRight X m ∘ₗ G ∘ₗ inclRight Y j).rTensor (OqSL ℂ q n).1 t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y b => simp
  | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

variable {c : Fin d → Fin d → (OqSL ℂ q n).1} (hc : FDComod.IsComatrix (k := ℂ) c)

/-- The coaction on a tensor with a basis vector of the comodule of a matrix. -/
theorem coact_tmul_single (X : FDComod ℂ (OqSL ℂ q n).1) (x : X) (l : Fin d) :
    (X ⊗ FDComod.ofMatrix c hc).coact (x ⊗ₜ[ℂ] (Pi.single l 1 : Fin d → ℂ)) =
      ∑ i, FDComod.mulTensor ℂ X (Fin d → ℂ) (OqSL ℂ q n).1
        (X.coact x ⊗ₜ[ℂ] ((Pi.single i 1 : Fin d → ℂ) ⊗ₜ[ℂ] c i l)) := by
  change FDComod.mulTensor ℂ X (Fin d → ℂ) (OqSL ℂ q n).1
    (X.coact x ⊗ₜ[ℂ] FDComod.matrixCoact c (Pi.single l 1)) = _
  rw [FDComod.matrixCoact_single, TensorProduct.tmul_sum, map_sum]

/-- The condition that `g : Y ⊗ Z ⟶ X ⊗ Z` is a map of comodules, for the comodule `Z` of a matrix,
read on the blocks `g_lk = coeffRight l ∘ g ∘ inclRight k` of `g`. -/
theorem sum_rmul_coact_block {X Y : FDComod ℂ (OqSL ℂ q n).1}
    (g : Y ⊗ FDComod.ofMatrix c hc ⟶ X ⊗ FDComod.ofMatrix c hc) (m k : Fin d) (y : Y) :
    ∑ l, rmul X (c m l)
        (X.coact ((coeffRight X l ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y k) y)) =
      ∑ j, rmul X (c j k)
        ((coeffRight X m ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y j).rTensor (OqSL ℂ q n).1
          (Y.coact y)) := by
  have e1 : (coeffRight X m).rTensor (OqSL ℂ q n).1 ((X ⊗ FDComod.ofMatrix c hc).coact
      (FDComod.Hom.toLinearMap g (y ⊗ₜ[ℂ] (Pi.single k 1 : Fin d → ℂ)))) =
      ∑ l, rmul X (c m l)
        (X.coact ((coeffRight X l ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y k) y)) := by
    conv_lhs => rw [← sum_coeffRight_tmul (FDComod.Hom.toLinearMap g
      (y ⊗ₜ[ℂ] (Pi.single k 1 : Fin d → ℂ)))]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coact_tmul_single, map_sum]
    simp only [coeffRight_rTensor_mulTensor]
    rw [Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ m)]
    rfl
  have e2 : (coeffRight X m).rTensor (OqSL ℂ q n).1 ((FDComod.Hom.toLinearMap g).rTensor _
      ((Y ⊗ FDComod.ofMatrix c hc).coact (y ⊗ₜ[ℂ] (Pi.single k 1 : Fin d → ℂ)))) =
      ∑ j, rmul X (c j k) ((coeffRight X m ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y j).rTensor
        (OqSL ℂ q n).1 (Y.coact y)) := by
    rw [coact_tmul_single, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => coeffRight_rTensor_rTensor_mulTensor X Y _ _ j m _
  rw [← e1, ← e2]
  exact congrArg _ (FDComod.Hom.comm_apply g (y ⊗ₜ[ℂ] (Pi.single k 1 : Fin d → ℂ)))

/-- The sum of the blocks of a map of comodules `g : Y ⊗ Z ⟶ X ⊗ Z` with the values of the pivot on
the coefficients of `Z` is a map of comodules `Y ⟶ X`. -/
theorem sum_smul_block_mem_homSubmodule {X Y : FDComod ℂ (OqSL ℂ q n).1}
    (g : Y ⊗ FDComod.ofMatrix c hc ⟶ X ⊗ FDComod.ofMatrix c hc) :
    (∑ k, ∑ p, pivot q n (c k p) •
      (coeffRight X p ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y k)) ∈
      FDComod.homSubmodule Y X := by
  let A := (OqSL ℂ q n).1
  let G : Fin d → Fin d → (Y →ₗ[ℂ] X) := fun p k =>
    coeffRight X p ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y k
  let Z : Fin d → Fin d → A := fun k m =>
    ∑ p, pivot q n (c p m) • HopfAlgebra.antipode ℂ (c k p)
  have hZ₁ : ∀ k l, ∑ m, c m l * Z k m = pivot q n (c k l) • (1 : A) := by
    intro k l
    have hS : ∀ u, ∑ p, HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (c p u)) *
        HopfAlgebra.antipode ℂ (c k p) = if k = u then (1 : A) else 0 := by
      intro u
      simp only [← HopfAlgebra.antipode_mul_antidistrib, ← map_sum, hc.sum_mul_antipode]
      split_ifs
      · exact HopfAlgebra.antipode_one
      · exact map_zero _
    calc ∑ m, c m l * Z k m
        = ∑ p, (∑ m, pivot q n (c p m) • c m l) * HopfAlgebra.antipode ℂ (c k p) := by
          simp only [Z, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
          exact Finset.sum_comm
      _ = ∑ u, pivot q n (c u l) • ∑ p, HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (c p u)) *
            HopfAlgebra.antipode ℂ (c k p) := by
          simp only [FDComod.RForm.sum_smul_comatrix (pivot q n) antipode_antipode_hitL_pivot hc,
            Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
          exact Finset.sum_comm
      _ = pivot q n (c k l) • (1 : A) := by
          simp only [hS, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hZ₂ : ∀ j m, ∑ k, c j k * Z k m = pivot q n (c j m) • (1 : A) := by
    intro j m
    simp only [Z, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hc.sum_mul_antipode, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [FDComod.mem_homSubmodule]
  ext y
  calc (X.coact ∘ₗ ∑ k, ∑ p, pivot q n (c k p) • G p k) y
      = ∑ k, ∑ p, pivot q n (c k p) • X.coact (G p k y) := by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
          map_smul]
    _ = ∑ k, ∑ m, rmul X (Z k m) (∑ p, rmul X (c m p) (X.coact (G p k y))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_sum, rmul_rmul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← LinearMap.sum_apply, ← map_sum, hZ₁, map_smul, LinearMap.smul_apply, rmul_one]
    _ = ∑ m, ∑ j, rmul X (∑ k, c j k * Z k m) ((G m j).rTensor A (Y.coact y)) := by
        simp only [G, sum_rmul_coact_block hc g, map_sum, rmul_rmul, LinearMap.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ((∑ k, ∑ p, pivot q n (c k p) • G p k).rTensor A ∘ₗ Y.coact) y := by
        simp only [hZ₂, map_smul, LinearMap.smul_apply, rmul_one]
        rw [Finset.sum_comm, LinearMap.comp_apply, ← LinearMap.coe_rTensorHom (R := ℂ) (M := A)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          LinearMap.coe_rTensorHom]

/-- The pivot acts on the comodule of a matrix by its values on the entries. -/
theorem pivotMap_ofMatrix_apply (v : Fin d → ℂ) (k : Fin d) :
    pivotMap (FDComod.ofMatrix c hc) v k = ∑ p, pivot q n (c k p) * v p := by
  have h : (LinearMap.proj k : (Fin d → ℂ) →ₗ[ℂ] ℂ) ∘ₗ pivotMap (FDComod.ofMatrix c hc) =
      ∑ p, pivot q n (c k p) • (LinearMap.proj p : (Fin d → ℂ) →ₗ[ℂ] ℂ) := by
    refine (Pi.basisFun ℂ (Fin d)).ext fun j => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply]
    change TensorProduct.rid ℂ (Fin d → ℂ) ((pivot q n).toLinearMap.lTensor (Fin d → ℂ)
      (FDComod.matrixCoact c (Pi.single j 1))) k = _
    rw [FDComod.matrixCoact_single]
    simp [Pi.single_apply]
  simpa using LinearMap.congr_fun h v

/-- The comodule of a matrix has partial quantum traces on the right: for a map of comodules
`g : Y ⊗ Z ⟶ X ⊗ Z` the sum of the blocks of `g` with the values of the pivot is a map of comodules
`h : Y ⟶ X` with `tr_q (f ▷ Z ≫ g) = tr_q (f ≫ h)` for all `f`. -/
theorem hasRightPartialTrace_ofMatrix :
    TensorCat.HasRightPartialTrace (fun (X : FDComod ℂ (OqSL ℂ q n).1) (f : X ⟶ X) =>
      quantumTraceB X f) (FDComod.ofMatrix c hc) := by
  intro X Y g
  refine ⟨FDComod.ofHom _ (sum_smul_block_mem_homSubmodule hc g), fun f => ?_⟩
  let G : Fin d → Fin d → (Y →ₗ[ℂ] X) := fun p k =>
    coeffRight X p ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ inclRight Y k
  have hK : ∀ k, coeffRight X k ∘ₗ pivotMap (X ⊗ FDComod.ofMatrix c hc) =
      ∑ p, pivot q n (c k p) • (pivotMap X ∘ₗ coeffRight X p) := by
    intro k
    rw [pivotMap_tensor]
    apply TensorProduct.ext'
    intro x v
    change coeffRight X k (pivotMap X x ⊗ₜ[ℂ] pivotMap (FDComod.ofMatrix c hc) v) = _
    simp only [coeffRight_tmul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      map_smul, smul_smul, ← Finset.sum_smul]
    exact congrArg (· • pivotMap X x) (pivotMap_ofMatrix_apply hc v k)
  calc quantumTraceB (X ⊗ FDComod.ofMatrix c hc) (f ▷ FDComod.ofMatrix c hc ≫ g)
      = LinearMap.trace ℂ (X ⊗[ℂ] (Fin d → ℂ))
          (pivotMap (X ⊗ FDComod.ofMatrix c hc) ∘ₗ FDComod.Hom.toLinearMap g ∘ₗ
            (FDComod.Hom.toLinearMap f).rTensor (Fin d → ℂ)) := rfl
    _ = ∑ k, ∑ p, pivot q n (c k p) • LinearMap.trace ℂ X (pivotMap X ∘ₗ G p k ∘ₗ
          FDComod.Hom.toLinearMap f) := by
        rw [trace_eq_sum_trace_coeffRight]
        refine Finset.sum_congr rfl fun k _ => ?_
        have e : coeffRight X k ∘ₗ (pivotMap (X ⊗ FDComod.ofMatrix c hc) ∘ₗ
            FDComod.Hom.toLinearMap g ∘ₗ (FDComod.Hom.toLinearMap f).rTensor (Fin d → ℂ)) ∘ₗ
              inclRight X k =
            ∑ p, pivot q n (c k p) • (pivotMap X ∘ₗ G p k ∘ₗ FDComod.Hom.toLinearMap f) := by
          ext x
          refine (LinearMap.congr_fun (hK k) _).trans ?_
          simp only [LinearMap.sum_apply, LinearMap.smul_apply]
          rfl
        rw [e, map_sum]
        exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
    _ = quantumTraceB X (f ≫ FDComod.ofHom _ (sum_smul_block_mem_homSubmodule hc g)) := by
        change _ = LinearMap.trace ℂ X (pivotMap X ∘ₗ (∑ k, ∑ p, pivot q n (c k p) • G p k) ∘ₗ
          FDComod.Hom.toLinearMap f)
        have e : pivotMap X ∘ₗ (∑ k, ∑ p, pivot q n (c k p) • G p k) ∘ₗ FDComod.Hom.toLinearMap f =
            ∑ k, ∑ p, pivot q n (c k p) • (pivotMap X ∘ₗ G p k ∘ₗ FDComod.Hom.toLinearMap f) := by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
            map_smul]
        simp only [e, map_sum, map_smul]

end Comodule

section Trace

variable {q : ℂˣ} {n : ℕ}

/-- The pivot acts on the vector comodule diagonally, by the weights `q ^ (n - 1 - 2 k)`. -/
theorem pivotMap_vectorComodule_apply (v : Fin n → ℂ) (k : Fin n) :
    pivotMap (OqSL.vectorComodule q n) v k = pivotWeight q n k * v k := by
  have h : (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ pivotMap (OqSL.vectorComodule q n) =
      pivotWeight q n k • (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ) := by
    refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, pivotMap_vectorComodule_single]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [Ne.symm hjk]
  exact LinearMap.congr_fun h v

/-- Every comodule has partial quantum traces on the right. -/
theorem hasRightPartialTrace (Z : FDComod ℂ (OqSL ℂ q n).1) :
    TensorCat.HasRightPartialTrace (fun (X : FDComod ℂ (OqSL ℂ q n).1) (f : X ⟶ X) =>
      quantumTraceB X f) Z :=
  let e := FDComod.isoOfMatrix Z (Module.finBasis ℂ Z)
  (TensorCat.hasRightPartialTrace_isStableUnderRetracts
    fun f g => quantumTrace_comp_comm f g).of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩
      (hasRightPartialTrace_ofMatrix (FDComod.isComatrix_coeff Z _))

/-- Every linear map between comodules of `O_q(SL_0)`, which is `ℂ`, is a map of comodules. -/
theorem mem_homSubmodule_zero {X Y : FDComod ℂ (OqSL ℂ q 0).1} (f : X →ₗ[ℂ] Y) :
    f ∈ FDComod.homSubmodule X Y := by
  have h : AlgHom.id ℂ (OqSL ℂ q 0).1 =
      (Algebra.ofId ℂ (OqSL ℂ q 0).1).comp (Bialgebra.counitAlgHom ℂ (OqSL ℂ q 0).1) :=
    OqSL.hom_ext fun i => i.elim0
  have hco : ∀ (Z : FDComod ℂ (OqSL ℂ q 0).1) (z : Z), Z.coact z = z ⊗ₜ[ℂ] 1 := by
    intro Z z
    have h1 := congrArg ((Algebra.ofId ℂ (OqSL ℂ q 0).1).toLinearMap.lTensor Z)
      (FDComod.counit_apply Z z)
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at h1
    have h2 : (Algebra.ofId ℂ (OqSL ℂ q 0).1).toLinearMap ∘ₗ Coalgebra.counit = LinearMap.id :=
      (congrArg AlgHom.toLinearMap h).symm
    rw [h2, LinearMap.lTensor_id, LinearMap.id_apply] at h1
    simpa using h1
  rw [FDComod.mem_homSubmodule]
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hco, hco, LinearMap.rTensor_tmul]

/-- Every comodule has partial quantum traces on the left: conjugate with the braiding and take the
partial trace on the right. -/
theorem hasLeftPartialTrace (W : FDComod ℂ (OqSL ℂ q n).1) :
    TensorCat.HasLeftPartialTrace (fun (X : FDComod ℂ (OqSL ℂ q n).1) (f : X ⟶ X) =>
      quantumTraceB X f) W := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hasRightPartialTrace W).hasLeftPartialTrace_of_iso
      (fun f g => quantumTrace_comp_comm f g)
      (fun X => FDComod.isoOfLinearEquiv (TensorProduct.comm ℂ X W) (mem_homSubmodule_zero _))
      (fun f => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) hn
    have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc, inv_mul_cancel₀ q.ne_zero]
    let _ := (OqSL.rForm hc').braidedCategory
    exact (hasRightPartialTrace W).hasLeftPartialTrace_of_iso
      (fun f g => quantumTrace_comp_comm f g) (fun X => β_ X W)
      (fun f => BraidedCategory.braiding_naturality_left f W)

end Trace

end VerlindeSL
