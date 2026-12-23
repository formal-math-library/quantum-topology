/-
The operators on a module of a quantum group that multiply the vectors of a weight by a power of
the parameter.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction
import Canon.Lemmas.QuantumGroup.VermaPBW
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# Operators that are scalar on the weight spaces

Let `V` be a module of the quantum group at `q = s ^ N`, with `N` the determinant of the Cartan
matrix, and let `b` be a basis of `V` made of weight vectors, `b n` of the weight `wt n`.

* `QuantumGroup.pairingOp C s b wt z`: the operator on `V` that multiplies the vectors of weight
  `y` by `v ^ (-(z, y))`.
* `QuantumGroup.pairingSqOp C s b wt`: the operator on `V ⊗ V` that multiplies the tensors of
  vectors of weights `y` and `z` by `v ^ (-(y, z))`.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I ι k V : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Field k]
  [AddCommGroup V] [Module k V]

/-- The operator that multiplies the vector `b n` of a basis by `s ^ (-N (z, wt n))`. -/
noncomputable def pairingOp (C : CartanDatum I) (s : kˣ) (b : Module.Basis ι k V)
    (wt : ι → I → ℤ) (z : I → ℤ) : Module.End k V :=
  b.constr k fun n => ((s ^ (-C.scaledWeightForm z (wt n)) : kˣ) : k) • b n

/-- The operator that multiplies the vector `b m ⊗ b n` of the tensor square of a basis by
`s ^ (-N (wt m, wt n))`. -/
noncomputable def pairingSqOp (C : CartanDatum I) (s : kˣ) (b : Module.Basis ι k V)
    (wt : ι → I → ℤ) : Module.End k (V ⊗[k] V) :=
  (b.tensorProduct b).constr k fun p =>
    ((s ^ (-C.scaledWeightForm (wt p.1) (wt p.2)) : kˣ) : k) • (b p.1 ⊗ₜ[k] b p.2)

variable {s : kˣ} {b : Module.Basis ι k V} {wt : ι → I → ℤ}

/-- The operator on the basis. -/
theorem pairingOp_basis (z : I → ℤ) (n : ι) :
    pairingOp C s b wt z (b n) = ((s ^ (-C.scaledWeightForm z (wt n)) : kˣ) : k) • b n :=
  b.constr_basis k _ n

/-- The operator on `V ⊗ V` where the first factor is a vector of the basis. -/
theorem pairingSqOp_basis_tmul (n : ι) (v : V) :
    pairingSqOp C s b wt (b n ⊗ₜ[k] v) = b n ⊗ₜ[k] pairingOp C s b wt (wt n) v := by
  have h : pairingSqOp C s b wt ∘ₗ TensorProduct.mk k V V (b n) =
      TensorProduct.mk k V V (b n) ∘ₗ pairingOp C s b wt (wt n) := by
    refine b.ext fun m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pairingOp_basis, map_smul]
    exact (congrArg _ (b.tensorProduct_apply b n m).symm).trans
      ((b.tensorProduct b).constr_basis k _ (n, m))
  exact LinearMap.congr_fun h v

/-- The operator on `V ⊗ V` where the second factor is a vector of the basis. -/
theorem pairingSqOp_tmul_basis (v : V) (n : ι) :
    pairingSqOp C s b wt (v ⊗ₜ[k] b n) = pairingOp C s b wt (wt n) v ⊗ₜ[k] b n := by
  have h : pairingSqOp C s b wt ∘ₗ (TensorProduct.mk k V V).flip (b n) =
      (TensorProduct.mk k V V).flip (b n) ∘ₗ pairingOp C s b wt (wt n) := by
    refine b.ext fun m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pairingOp_basis, map_smul]
    refine (congrArg _ (b.tensorProduct_apply b m n).symm).trans
      (((b.tensorProduct b).constr_basis k _ (m, n)).trans ?_)
    rw [C.scaledWeightForm_comm]
    rfl
  exact LinearMap.congr_fun h v

/-- The operator on `V ⊗ V` commutes with the tensor squares of the operators on `V`. -/
theorem pairingSqOp_map_pairingOp (z : I → ℤ) (t : V ⊗[k] V) :
    pairingSqOp C s b wt (TensorProduct.map (pairingOp C s b wt z) (pairingOp C s b wt z) t) =
      TensorProduct.map (pairingOp C s b wt z) (pairingOp C s b wt z)
        (pairingSqOp C s b wt t) := by
  have h : pairingSqOp C s b wt ∘ₗ
      TensorProduct.map (pairingOp C s b wt z) (pairingOp C s b wt z) =
      TensorProduct.map (pairingOp C s b wt z) (pairingOp C s b wt z) ∘ₗ
        pairingSqOp C s b wt := by
    refine (b.tensorProduct b).ext fun p => ?_
    simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply', TensorProduct.map_tmul,
      pairingSqOp_basis_tmul, pairingOp_basis, map_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_smul]
    exact congrArg (· • (b p.1 ⊗ₜ[k] b p.2)) (mul_comm _ _)
  exact LinearMap.congr_fun h t

/-- Let `Φ` be an operator on `V` that raises the weights by `α`.  The operator on `V ⊗ V` carries
`v ^ (α, ·) ⊗ Φ` to `1 ⊗ Φ`. -/
theorem pairingSqOp_map_neg {Φ : Module.End k V} {α : I → ℤ}
    (hΦ : ∀ z v, pairingOp C s b wt z (Φ v) =
      ((s ^ (-C.scaledWeightForm z α) : kˣ) : k) • Φ (pairingOp C s b wt z v)) (t : V ⊗[k] V) :
    pairingSqOp C s b wt (TensorProduct.map (pairingOp C s b wt (-α)) Φ t) =
      Φ.lTensor V (pairingSqOp C s b wt t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v v' =>
    induction b.mem_span v using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha']
    | smul c a _ ha => simp only [← TensorProduct.smul_tmul', map_smul, ha]
    | mem a ha =>
      obtain ⟨n, rfl⟩ := ha
      rw [TensorProduct.map_tmul, pairingOp_basis, pairingSqOp_basis_tmul,
        ← TensorProduct.smul_tmul', map_smul, pairingSqOp_basis_tmul, hΦ, TensorProduct.tmul_smul,
        smul_smul, ← Units.val_mul, ← zpow_add, C.scaledWeightForm_neg_left,
        C.scaledWeightForm_comm (wt n), neg_neg, add_neg_cancel, zpow_zero, Units.val_one, one_smul,
        LinearMap.lTensor_tmul]

/-- Let `Φ` be an operator on `V` that raises the weights by `α`.  The operator on `V ⊗ V` carries
`Φ ⊗ 1` to `Φ ⊗ v ^ (-(α, ·))`. -/
theorem pairingSqOp_rTensor {Φ : Module.End k V} {α : I → ℤ}
    (hΦ : ∀ z v, pairingOp C s b wt z (Φ v) =
      ((s ^ (-C.scaledWeightForm z α) : kˣ) : k) • Φ (pairingOp C s b wt z v)) (t : V ⊗[k] V) :
    pairingSqOp C s b wt (Φ.rTensor V t) =
      TensorProduct.map Φ (pairingOp C s b wt α) (pairingSqOp C s b wt t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v v' =>
    induction b.mem_span v' using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ ha ha' => simp only [TensorProduct.tmul_add, map_add, ha, ha']
    | smul c a _ ha => simp only [TensorProduct.tmul_smul, map_smul, ha]
    | mem a ha =>
      obtain ⟨n, rfl⟩ := ha
      rw [LinearMap.rTensor_tmul, pairingSqOp_tmul_basis, pairingSqOp_tmul_basis, hΦ,
        TensorProduct.map_tmul, pairingOp_basis, C.scaledWeightForm_comm, TensorProduct.smul_tmul]

variable [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
  (hb : ∀ n, b n ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight (wt n)))
include hb

include hq in
/-- The operator on the vectors of a weight. -/
theorem pairingOp_of_mem (z : I → ℤ) {y : I → ℤ} {v : V}
    (hv : v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight y)) :
    pairingOp C s b wt z v = ((s ^ (-C.scaledWeightForm z y) : kˣ) : k) • v := by
  rw [pairingOp, b.constr_apply, Finsupp.sum]
  conv_rhs =>
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [eq_of_repr_ne_zero_of_mem_weightSpace hq b wt hb hv (Finsupp.mem_support_iff.1 hn), smul_comm]

include hq in
/-- The operator and the action of a homogeneous element. -/
theorem pairingOp_smul (z : I → ℤ) {μ : I →₀ ℤ}
    {u : Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C) μ) (v : V) :
    pairingOp C s b wt z (u • v) =
      ((s ^ (-C.scaledWeightForm z (C.toWeight ⇑μ)) : kˣ) : k) • u • pairingOp C s b wt z v := by
  have h : pairingOp C s b wt z ∘ₗ Algebra.lsmul k k V u =
      ((s ^ (-C.scaledWeightForm z (C.toWeight ⇑μ)) : kˣ) : k) •
        Algebra.lsmul k k V u ∘ₗ pairingOp C s b wt z := by
    refine b.ext fun n => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, pairingOp_basis, map_smul,
      smul_smul, ← Units.val_mul, ← zpow_add, ← neg_add, add_comm, ← C.scaledWeightForm_add_right]
    exact pairingOp_of_mem hq hb z (Uq.smul_mem_weightSpace_of_mem_gradedPart hu (hb n))
  exact LinearMap.congr_fun h v

/-- The elements `K_μ` act as such operators. -/
theorem K_smul_eq_pairingOp (μ : I →₀ ℤ) (v : V) :
    Uq.K k (s ^ C.index) (RootDatum.rootLattice C) μ • v =
      pairingOp C s b wt (C.toWeight ⇑(-μ)) v := by
  have h : Algebra.lsmul k k V (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) μ) =
      pairingOp C s b wt (C.toWeight ⇑(-μ)) := by
    refine b.ext fun n => ?_
    have hμ : C.form ⇑(-μ) (wt n) = -C.weight (wt n) μ := by
      rw [CartanDatum.form, CartanDatum.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_mul _]
      simp
    rw [pairingOp_basis, C.scaledWeightForm_toWeight_left, hμ, mul_neg, neg_neg, zpow_mul]
    exact hb n _
  exact LinearMap.congr_fun h v

end QuantumGroup
