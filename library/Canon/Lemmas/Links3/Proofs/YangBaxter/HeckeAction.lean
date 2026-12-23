/-
The action of the Hecke algebra on words by a Yang–Baxter matrix, as the representation on a tensor
power.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.WordTrace
import Canon.Lemmas.YangBaxter.WordOperator
import Canon.Published3.YangBaxter.HeckeRepresentation

/-!
# The action of the Hecke algebra on words

The proofs on cables let the Hecke algebra with parameter `s²` act on words by a matrix `c` that
satisfies the Yang–Baxter equation and `x⁻¹ c - x c⁻¹ = s - s⁻¹`.  For a space `V` with a basis
indexed by the letters, the operator `R` of `V ⊗ V` with the matrix `x⁻¹ s c` gives the same
representation in the basis of the tensor power that consists of the tensors of basis vectors.

## Main results

* `Published3.Links.HeckeAction.toMatrix_heckeRepresentation`
-/

open QuantumInvariant IsLinkValue
open scoped TensorProduct

namespace Published3.Links.HeckeAction

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V] (b : Module.Basis ι K V)

/-- Two vectors of the basis put into the tensor of a word. -/
theorem insertTwo_basis {n : ℕ} {i j : Fin n} (h : i ≠ j) (f : Fin n → ι) (p : ι × ι)
    [Finite ι] :
    TensorPower.insertTwo h (fun l => b (f l)) (b.tensorProduct b p) =
      Basis.piTensorProduct (fun _ => b) (Function.update (Function.update f i p.1) j p.2) := by
  rw [Module.Basis.tensorProduct_apply, TensorPower.insertTwo_tmul, Basis.piTensorProduct_apply]
  congr 1
  funext l
  rw [← Function.comp_def b f, ← Function.comp_update, ← Function.comp_update,
    Function.comp_apply]

variable [Fintype ι] [DecidableEq ι]

/-- The matrix of an operator on two neighbouring factors. -/
theorem toMatrix_adjacentOperator {n : ℕ} (i : Fin (n - 1)) (R : Module.End K (V ⊗[K] V)) :
    LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
        (TensorPower.adjacentOperator K V n i R) =
      siteOp i (LinearMap.toMatrixAlgEquiv (b.tensorProduct b) R) := by
  have hi := i.isLt
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by simp [Fin.ext_iff]
  ext f g
  rw [LinearMap.toMatrixAlgEquiv_apply, Basis.piTensorProduct_apply,
    TensorPower.adjacentOperator_tprod i hne rfl rfl, ← Module.Basis.tensorProduct_apply,
    ← (b.tensorProduct b).sum_repr (R _)]
  simp only [map_sum, map_smul, insertTwo_basis, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    siteOp, Matrix.of_apply, LinearMap.toMatrixAlgEquiv_apply,
    YangBaxter.update_update_eq_iff g f hne, ne_eq, Fin.ext_iff, Nat.succ_eq_add_one, ite_and,
    mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  split_ifs with h <;> simp

/-- The Yang–Baxter equation on `V ⊗ (V ⊗ V)` from the braid relation on the third tensor power. -/
theorem yangBaxter_of_adjacentOperator (R : Module.End K (V ⊗[K] V))
    (h : TensorPower.adjacentOperator K V 3 0 R * TensorPower.adjacentOperator K V 3 1 R *
        TensorPower.adjacentOperator K V 3 0 R =
      TensorPower.adjacentOperator K V 3 1 R * TensorPower.adjacentOperator K V 3 0 R *
        TensorPower.adjacentOperator K V 3 1 R) :
    (TensorProduct.assoc K V V V).conj (R.rTensor V) * R.lTensor V *
        (TensorProduct.assoc K V V V).conj (R.rTensor V) =
      R.lTensor V * (TensorProduct.assoc K V V V).conj (R.rTensor V) * R.lTensor V := by
  let L : (⨂[K]^3 V) →ₗ[K] V ⊗[K] (V ⊗[K] V) := PiTensorProduct.lift
    (MultilinearMap.mk' (fun f => f 0 ⊗ₜ[K] (f 1 ⊗ₜ[K] f 2))
      (fun f i x y => by
        fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun f i c x => by
        fin_cases i <;>
          simp [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']))
  have hL : ∀ f : Fin 3 → V, L (PiTensorProduct.tprod K f) = f 0 ⊗ₜ[K] (f 1 ⊗ₜ[K] f 2) :=
    fun f => PiTensorProduct.lift.tprod f
  have h₀ : ∀ t, L (TensorPower.adjacentOperator K V 3 0 R t) =
      (TensorProduct.assoc K V V V).conj (R.rTensor V) (L t) := by
    intro t
    refine LinearMap.congr_fun (f := L ∘ₗ TensorPower.adjacentOperator K V 3 0 R)
      (g := (TensorProduct.assoc K V V V).conj (R.rTensor V) ∘ₗ L)
      (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)) t
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hz : ∀ z, L (TensorPower.insertTwo h01 f z) = TensorProduct.assoc K V V V (z ⊗ₜ f 2) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy, TensorProduct.add_tmul]
      | tmul x y => simp [TensorPower.insertTwo_tmul, hL, Function.update]
    simp [TensorPower.adjacentOperator_tprod 0 h01 rfl rfl, hL, hz, LinearEquiv.conj_apply]
  have h₁ : ∀ t, L (TensorPower.adjacentOperator K V 3 1 R t) = R.lTensor V (L t) := by
    intro t
    refine LinearMap.congr_fun (f := L ∘ₗ TensorPower.adjacentOperator K V 3 1 R)
      (g := R.lTensor V ∘ₗ L) (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)) t
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hz : ∀ z, L (TensorPower.insertTwo h12 f z) = f 0 ⊗ₜ z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy, TensorProduct.tmul_add]
      | tmul x y => simp [TensorPower.insertTwo_tmul, hL, Function.update]
    simp [TensorPower.adjacentOperator_tprod 1 h12 rfl rfl, hL, hz]
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have hx := hL ![x, y, z]
  simp only [Matrix.cons_val] at hx
  simp only [Module.End.mul_apply, ← hx, ← h₀, ← h₁]
  exact congrArg L (LinearMap.congr_fun h _)

/-- **The action on words is the representation on the tensor power.** The operator `R` with the
matrix `x⁻¹ s c` satisfies the Yang–Baxter equation and `R² = (s² - 1) R + s²`, and in the basis of
the tensor power that consists of the tensors of basis vectors its representation of the Hecke
algebra is the action of the Hecke algebra on words by `c`. -/
theorem toMatrix_heckeRepresentation (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
    {x s : Kˣ} (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((s : K) - (s : K)⁻¹) • 1)
    (R : Module.End K (V ⊗[K] V))
    (h : LinearMap.toMatrixAlgEquiv (b.tensorProduct b) R = ((x⁻¹ * s : Kˣ) : K) • c) :
    ∃ (hR : (TensorProduct.assoc K V V V).conj (R.rTensor V) * R.lTensor V *
          (TensorProduct.assoc K V V V).conj (R.rTensor V) =
        R.lTensor V * (TensorProduct.assoc K V V V).conj (R.rTensor V) * R.lTensor V)
      (hq : R * R = (((s * s : Kˣ) : K) - 1) • R + ((s * s : Kˣ) : K) • 1),
      ∀ n u, LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
        (YangBaxter.heckeRepresentation R hR hq n u) = heckeAct c hc hybe hquad n u := by
  have hsmul : ∀ {n : ℕ} (i : Fin (n - 1)) (r : K), siteOp i (r • c) = r • siteOp i c := by
    intro n i r
    ext f g
    simp [siteOp]
  have hR := yangBaxter_of_adjacentOperator R
    ((LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin 3 => b)).injective (by
      simp only [map_mul, toMatrix_adjacentOperator, h, hsmul, smul_mul_assoc, mul_smul_comm,
        hybe]))
  have hq : R * R = (((s * s : Kˣ) : K) - 1) • R + ((s * s : Kˣ) : K) • 1 := by
    refine (LinearMap.toMatrixAlgEquiv (b.tensorProduct b)).injective ?_
    have h1 := congrArg (c * ·) hquad
    simp only [mul_sub, mul_smul_comm, mul_one, Matrix.mul_nonsing_inv c hc] at h1
    rw [map_mul, map_add, map_smul, map_smul, map_one, h]
    have h2 : c * c = ((x : K) * x) • 1 + ((x : K) * ((s : K) - (s : K)⁻¹)) • c := by
      rw [mul_smul (x : K) (_ - _), ← h1, smul_sub, smul_inv_smul₀ x.ne_zero, smul_smul,
        add_sub_cancel]
    rw [smul_mul_smul_comm, h2]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    have hx := x.ne_zero
    have hs := s.ne_zero
    match_scalars <;> field_simp
  refine ⟨hR, hq, fun n u => ?_⟩
  have key : (LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)).toAlgHom.comp
      (YangBaxter.heckeRepresentation R hR hq n) = heckeAct c hc hybe hquad n :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      have hT : YangBaxter.heckeRepresentation R hR hq n (HeckeAlgebraB.T _ _ i) =
          TensorPower.adjacentOperator K V n i R := HeckeAlgebraB.lift_T _ _ _ _ _ _ i
      rw [heckeAct_T, ← hsmul, ← h, ← toMatrix_adjacentOperator, ← hT]
      rfl
  exact DFunLike.congr_fun key u

end Published3.Links.HeckeAction
