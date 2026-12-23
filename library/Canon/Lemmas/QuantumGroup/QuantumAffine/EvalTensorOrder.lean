/-
The order of the factors in a tensor product of evaluation modules.
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.NodeZeroIndependence
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorDrinfeldJimbo
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The order of the factors matters

At `q = 2` the evaluation modules `E(1)` and `E(4)` have parameters in the ratio `q²`.  Their
Drinfeld–Jimbo product `E(1) ⊗ E(4)` has a vector killed by `e₁` and `e₀`, namely
`-2 v₊ ⊗ v₋ + v₋ ⊗ v₊`, and `E(4) ⊗ E(1)` has none.

* `EvalTensor.not_isTensorProduct_swap`: no module is the product in both orders.
* `EvalTensor.exists_isTensorProduct_not_swap`: the product in one order exists.
-/

noncomputable section

open TensorProduct Matrix
open scoped Kronecker

namespace QuantumGroup.QuantumAffine.EvalTensor

/-- `sl(2)` is of finite type. -/
theorem slTwo_isFiniteType : CartanDatum.slTwo.IsFiniteType :=
  CartanDatum.isFiniteType_typeA 1

/-- `sl(2)` is indecomposable. -/
theorem slTwo_isIndecomposable : CartanDatum.slTwo.IsIndecomposable :=
  ⟨⟨0⟩, fun _ ⟨i, hi⟩ _ => Finset.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi⟩

/-- `2` is not a root of unity. -/
theorem qPow_two_not_isOfFinOrder (i : Fin 1) :
    ¬ IsOfFinOrder (qPow CartanDatum.slTwo two i) := by
  rw [qPow_two]
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 := congrArg Units.val h1
  simp only [two, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h2
  exact (Nat.one_lt_two_pow hn.ne').ne' (by exact_mod_cast h2)

/-- The evaluation module at `u`. -/
abbrev Eval (u : ℂˣ) : Type :=
  RepModule (evalEnd CartanDatum.slTwo two u two_sub_inv)

/-- The evaluation module at `u`, of type 1. -/
def evalTypeOne (u : ℂˣ) : TypeOneModule CartanDatum.slTwo two :=
  @TypeOneModule.mk (Fin 1) CartanDatum.slTwo two (Eval u) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))) (isTypeOne_eval u)

/-- The complex number `4` as a unit. -/
def four : ℂˣ := Units.mk0 4 (by norm_num)

/-- The evaluation modules have one space. -/
def pairSpace (a b : ℂˣ) : (evalTypeOne a : Type) ⊗[ℂ] (evalTypeOne b : Type) ≃ₗ[ℂ]
    Factor ⊗[ℂ] Factor :=
  TensorProduct.congr (LinearEquiv.refl ℂ (Fin 2 → ℂ)) (LinearEquiv.refl ℂ (Fin 2 → ℂ))

/-- An element acting on a module `T` by a coproduct formula acts on the common space by the
matrix of that formula. -/
theorem smul_of_coproduct {a b : ℂˣ} {T : TypeOneModule CartanDatum.slTwo two}
    (φ : (evalTypeOne a : Type) ⊗[ℂ] (evalTypeOne b : Type) ≃ₗ[ℂ] T)
    (z c d c' d' : QuantumAffine CartanDatum.slTwo two)
    (h : ∀ v w, z • φ (v ⊗ₜ w) = φ ((c • v) ⊗ₜ (d • w) + (c' • v) ⊗ₜ (d' • w)))
    (y : Factor ⊗[ℂ] Factor) :
    z • φ ((pairSpace a b).symm y) = φ ((pairSpace a b).symm (pairEnd
      (evalRep CartanDatum.slTwo two a two_sub_inv c ⊗ₖ
          evalRep CartanDatum.slTwo two b two_sub_inv d +
        evalRep CartanDatum.slTwo two a two_sub_inv c' ⊗ₖ
          evalRep CartanDatum.slTwo two b two_sub_inv d') y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, smul_add, hs, ht, ← map_add, ← map_add, ← map_add]
  | tmul v w =>
    rw [map_add pairEnd, pairEnd_kronecker, pairEnd_kronecker, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp only [map_add, pairSpace]
    refine (h _ _).trans ?_
    rw [map_add]
    rfl

/-- The matrix of `e₁` on a product with the Drinfeld–Jimbo coproduct. -/
def raiseMatrix (a b : ℂˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  evalRep CartanDatum.slTwo two a two_sub_inv (x CartanDatum.slTwo two 1 0 0) ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv (k CartanDatum.slTwo two 1 0) +
    evalRep CartanDatum.slTwo two a two_sub_inv 1 ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv (x CartanDatum.slTwo two 1 0 0)

/-- The matrix of `e₀` on a product with the Drinfeld–Jimbo coproduct. -/
def nodeZeroMatrix (a b : ℂˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  evalRep CartanDatum.slTwo two a two_sub_inv
      (x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0) ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv (k CartanDatum.slTwo two (-1) 0) +
    evalRep CartanDatum.slTwo two a two_sub_inv 1 ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv
        (x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0)

/-- The matrix of `f₁` on a product with the Drinfeld–Jimbo coproduct. -/
def lowerMatrix (a b : ℂˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  evalRep CartanDatum.slTwo two a two_sub_inv (x CartanDatum.slTwo two (-1) 0 0) ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv 1 +
    evalRep CartanDatum.slTwo two a two_sub_inv (k CartanDatum.slTwo two (-1) 0) ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv (x CartanDatum.slTwo two (-1) 0 0)

/-- The matrix of `f₀` on a product with the Drinfeld–Jimbo coproduct. -/
def nodeZeroLowerMatrix (a b : ℂˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  evalRep CartanDatum.slTwo two a two_sub_inv
      (k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)) ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv 1 +
    evalRep CartanDatum.slTwo two a two_sub_inv (k CartanDatum.slTwo two 1 0) ⊗ₖ
      evalRep CartanDatum.slTwo two b two_sub_inv
        (k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1))

/-- The matrix of `k^s` on a product with the Drinfeld–Jimbo coproduct. -/
def cartanMatrix (a b : ℂˣ) (s : ℤˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  evalRep CartanDatum.slTwo two a two_sub_inv (k CartanDatum.slTwo two s 0) ⊗ₖ
    evalRep CartanDatum.slTwo two b two_sub_inv (k CartanDatum.slTwo two s 0)

/-- The matrices of `e₁`, `f₁` and `k^s` satisfy the relation between them: the coproduct of `f₁` is
`f₁ ⊗ 1 + k⁻¹ ⊗ f₁`. -/
theorem commutator_raiseMatrix_lowerMatrix (a b : ℂˣ) :
    ((two : ℂ) - (two⁻¹ : ℂˣ)) •
        (raiseMatrix a b * lowerMatrix a b - lowerMatrix a b * raiseMatrix a b) =
      cartanMatrix a b 1 - cartanMatrix a b (-1) := by
  simp only [raiseMatrix, lowerMatrix, cartanMatrix, map_one, evalRep, x, k, lift_mk, freeX, freeK,
    FreeAlgebra.lift_ι_apply, evalGen, qPow_two]
  ext ⟨i, j⟩ ⟨l, m⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [two, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] <;> norm_num

/-- A product is the space with these five matrices. -/
theorem exists_equiv_of_isTensorProduct {a b : ℂˣ} {T : TypeOneModule CartanDatum.slTwo two}
    (H : IsTensorProduct CartanDatum.slTwo two (evalTypeOne a) (evalTypeOne b) T) :
    ∃ ψ : Factor ⊗[ℂ] Factor ≃ₗ[ℂ] T, ∀ y,
      x CartanDatum.slTwo two 1 0 0 • ψ y = ψ (pairEnd (raiseMatrix a b) y) ∧
      eZero CartanDatum.slTwo two [] 0 • ψ y = ψ (pairEnd (nodeZeroMatrix a b) y) ∧
      x CartanDatum.slTwo two (-1) 0 0 • ψ y = ψ (pairEnd (lowerMatrix a b) y) ∧
      fZero CartanDatum.slTwo two [] 0 • ψ y = ψ (pairEnd (nodeZeroLowerMatrix a b) y) ∧
      ∀ s, k CartanDatum.slTwo two s 0 • ψ y = ψ (pairEnd (cartanMatrix a b s) y) := by
  obtain ⟨φ, hφ⟩ := H.forall_path slTwo_isFiniteType slTwo_isIndecomposable
    qPow_two_not_isOfFinOrder
  have hK : ∀ s : ℤˣ, kTheta CartanDatum.slTwo two [] 0 s = k CartanDatum.slTwo two s 0 := by
    intro s
    have h : (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
        (s : ℤ) * pathSum [] 0 y) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun y => ?_
      simp [pathSum, Fin.eq_zero y]
    rw [kTheta, h, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit]
    · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one]; rfl
  have hf : fZero CartanDatum.slTwo two [] 0 =
      k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1) := by
    rw [fZero, hK]; rfl
  refine ⟨(pairSpace a b).symm.trans φ, fun y => ⟨?_, ?_, ?_, ?_, fun s => ?_⟩⟩
  · exact smul_of_coproduct φ _ _ _ 1 _ (fun v w => by
      rw [one_smul]; exact (hφ [] 0 isHighestRootPath_nil v w).1 0) y
  · rw [eZero_slTwo]
    exact smul_of_coproduct φ _ _ _ 1 _ (fun v w => by
      rw [one_smul, ← eZero_slTwo, ← hK]; exact (hφ [] 0 isHighestRootPath_nil v w).2.2.2.1) y
  · exact smul_of_coproduct φ _ _ 1 _ _ (fun v w => by
      rw [one_smul]; exact (hφ [] 0 isHighestRootPath_nil v w).2.1 0) y
  · rw [hf]
    exact smul_of_coproduct φ _ _ 1 _ _ (fun v w => by
      rw [one_smul, ← hf, ← hK]; exact (hφ [] 0 isHighestRootPath_nil v w).2.2.2.2) y
  · have h := smul_of_coproduct φ (k CartanDatum.slTwo two s 0) (k CartanDatum.slTwo two s 0)
      (k CartanDatum.slTwo two s 0) 0 0 (fun v w => by
        rw [(hφ [] 0 isHighestRootPath_nil v w).2.2.1,
          zero_smul (M₀ := QuantumAffine CartanDatum.slTwo two) v, zero_tmul, add_zero]) y
    simpa [cartanMatrix] using h

/-- The coordinates of `-2 v₊ ⊗ v₋ + v₋ ⊗ v₊`, as the first column of a matrix. -/
def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p r => if r = (0, 0) then
    (if p = (0, 1) then -2 else if p = (1, 0) then 1 else 0) else 0

/-- The first left factor of the identity. -/
def leftRaise : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p r => if p = (0, 1) ∧ r = (0, 0) then -1 / 15 else
    if p = (1, 0) ∧ r = (0, 0) then 8 / 15 else if p = (1, 1) ∧ r = (1, 0) then 1 else 0

/-- The second left factor of the identity. -/
def leftNodeZero : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p r => if p = (0, 0) ∧ r = (1, 0) then 1 else
    if p = (0, 1) ∧ r = (1, 1) then 4 / 15 else if p = (1, 0) ∧ r = (1, 1) then -2 / 15 else 0

/-- In `E(1) ⊗ E(4)` the singlet is killed by `e₁` and `e₀`; in `E(4) ⊗ E(1)` only zero is. -/
theorem order_matrices :
    raiseMatrix 1 four * singlet = 0 ∧ nodeZeroMatrix 1 four * singlet = 0 ∧
      leftRaise * raiseMatrix four 1 + leftNodeZero * nodeZeroMatrix four 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [raiseMatrix, nodeZeroMatrix, map_mul, map_one, evalRep, x, k, lift_mk, freeX, freeK,
      FreeAlgebra.lift_ι_apply, evalGen, qPow_two]
  all_goals ext ⟨a, b⟩ ⟨c, d⟩
  all_goals fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [singlet, leftRaise, leftNodeZero, four, two, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.vecMul_diagonal, Units.val_inv_eq_inv_val] <;> norm_num

/-- **No module is both `E(1) ⊗ E(4)` and `E(4) ⊗ E(1)`.** -/
theorem not_isTensorProduct_swap {T : TypeOneModule CartanDatum.slTwo two}
    (H : IsTensorProduct CartanDatum.slTwo two (evalTypeOne 1) (evalTypeOne four) T) :
    ¬ IsTensorProduct CartanDatum.slTwo two (evalTypeOne four) (evalTypeOne 1) T := by
  intro H'
  obtain ⟨φ, hφ⟩ := exists_equiv_of_isTensorProduct H
  obtain ⟨ψ, hψ⟩ := exists_equiv_of_isTensorProduct H'
  obtain ⟨h₁, h₂, h₃⟩ := order_matrices
  have key : ∀ u, pairEnd singlet u = 0 := fun u => by
    set y := ψ.symm (φ (pairEnd singlet u))
    have hy : ψ y = φ (pairEnd singlet u) := ψ.apply_symm_apply _
    have hR : pairEnd (raiseMatrix four 1) y = 0 := ψ.injective <| by
      rw [← (hψ y).1, hy, (hφ _).1, ← Module.End.mul_apply, ← map_mul, h₁, map_zero,
        LinearMap.zero_apply, map_zero, map_zero]
    have hN : pairEnd (nodeZeroMatrix four 1) y = 0 := ψ.injective <| by
      rw [← (hψ y).2.1, hy, (hφ _).2.1, ← Module.End.mul_apply, ← map_mul, h₂, map_zero,
        LinearMap.zero_apply, map_zero, map_zero]
    have h : y = 0 := by
      have := LinearMap.congr_fun (congrArg pairEnd h₃) y
      simpa [map_add, map_mul, hR, hN] using this.symm
    rw [h, map_zero] at hy
    exact φ.injective (hy.symm.trans (map_zero φ).symm)
  have h0 : pairEnd singlet = pairEnd 0 := by rw [map_zero]; exact LinearMap.ext key
  have := congrFun (congrFun (pairEnd.injective h0) (1, 0)) (0, 0)
  simp [singlet] at this

/-- **The order of the factors matters.** -/
theorem exists_isTensorProduct_not_swap :
    ∃ V W T : TypeOneModule CartanDatum.slTwo two,
      IsTensorProduct CartanDatum.slTwo two V W T ∧
        ¬ IsTensorProduct CartanDatum.slTwo two W V T := by
  have hq : ¬ IsOfFinOrder two := fun h => qPow_two_not_isOfFinOrder 0 (by rwa [qPow_two])
  obtain ⟨T, hT⟩ := exists_isTensorProduct slTwo_isFiniteType slTwo_isIndecomposable hq
    (evalTypeOne 1) (evalTypeOne four)
  exact ⟨_, _, T, hT, not_isTensorProduct_swap hT⟩

end QuantumGroup.QuantumAffine.EvalTensor

end
