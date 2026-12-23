import Canon.Lemmas.Links3.QuantumSl2.ClebschGordan
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Fusion
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The summands of `V_n ⊗ V_1` in the bracket variable

The matrix `Canon.QHolonomicity.WeightModule.fusionMatrix` of the proofs embeds two irreducible
modules in the tensor product of the fundamental module with the irreducible module of dimension
`n + 1`. The official matrices `Published3.clebschGordan` do the same for the tensor product in the
other order, and so at the inverse parameter `q = A⁻²`. Both use the
basis of the irreducible module that arises from the highest weight vector by the powers of `F`.

## Main results

* `Published3.Links.ClebschGordan.fusionDim_succ`: the dimensions of the two summands.
* `Published3.Links.ClebschGordan.fusionEntry_true_eq`, `fusionEntry_false_eq`: the entries agree
  on the first summand, and up to the factor `-A⁻²` on the second.
* `Published3.Links.ClebschGordan.fusionMatrix_eq`: the matrices agree up to this factor.
-/

open Canon.QHolonomicity WeightModule QuantumSl2

namespace Published3.Links.ClebschGordan

variable {k : Type*} [Field k]

/-- **The dimensions of the two summands** are the numbers of columns in the two blocks of the
official matrix. -/
theorem fusionDim_succ (n : ℕ) : fusionDim (n + 1) true = n + 2 ∧ fusionDim (n + 1) false = n := by
  simp [fusionDim]

/-- The factor `[i]!` between the `i`th basis vector of the proofs and that of the Weyl module. -/
def basisFactor (q : kˣ) (i : ℕ) : k :=
  ∏ s ∈ Finset.range i, QuantumGroup.qInt q (s + 1)

variable (A : kˣ) {n : ℕ}

/-- The first columns involve only basis vectors for which the factor is `1`. -/
private theorem basisFactor_mul_fusionEntry (q : kˣ) (m : ℕ) (s b : Bool) (i : ℕ) :
    basisFactor q i * fusionEntry A m s b i 0 = fusionEntry A m s b i 0 := by
  match i with
  | 0 => simp [basisFactor]
  | 1 => simp [basisFactor]
  | i + 2 => cases s <;> cases b <;> simp [fusionEntry]

/-- The lowering operator of the proofs is `F` on the quotients of the Verma modules, for the other
order of the factors, and `F` on the Weyl modules up to the change of basis. -/
private theorem lower_eq_and (i i' : Fin (n + 1)) (j j' : Fin 2) :
    (WeightModuleB.tensorObj (vermaQuotient (A ^ 2)⁻¹ n) (vermaQuotient (A ^ 2)⁻¹ 1)).F
        (i, j) (i', j') =
      (fundamental.tensor A (irreducible A (n + 1))).lower (j = 0, i) (j' = 0, i') ∧
    (WeightModuleB.tensorObj (weylModule (A ^ 2)⁻¹ n) (weylModule (A ^ 2)⁻¹ 1)).F
        (i, j) (i', j') * basisFactor (A ^ 2)⁻¹ i' =
      basisFactor (A ^ 2)⁻¹ i *
        (fundamental.tensor A (irreducible A (n + 1))).lower (j = 0, i) (j' = 0, i') := by
  have hT : (weylModule (A ^ 2)⁻¹ n).F i i' *
        (1 : Matrix Bool Bool k) (decide (j = 0)) (decide (j' = 0)) +
      (weylModule (A ^ 2)⁻¹ n).Kinv i i' *
        (fundamental : Canon.QHolonomicity.WeightModule k Bool).lower
          (decide (j = 0)) (decide (j' = 0)) =
      (WeightModuleB.tensorObj (weylModule (A ^ 2)⁻¹ n) (weylModule (A ^ 2)⁻¹ 1)).F
        (i, j) (i', j') := by
    refine Eq.trans ?_ (WeightModuleB.tensorObj_F_apply (weylModule (A ^ 2)⁻¹ n)
      (weylModule (A ^ 2)⁻¹ 1) i i' j j').symm
    refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) (congrArg (_ * ·) ?_)
    · fin_cases j <;> fin_cases j' <;> rfl
    · fin_cases j <;> fin_cases j' <;> simp [fundamental, weylModule]
  have hL : (fundamental.tensor A (irreducible A (n + 1))).lower (j = 0, i) (j' = 0, i') =
      (fundamental : Canon.QHolonomicity.WeightModule k Bool).lower
          (decide (j = 0)) (decide (j' = 0)) * (irreducible A (n + 1)).weightPow A 2 i i' +
        (1 : Matrix Bool Bool k) (decide (j = 0)) (decide (j' = 0)) *
          (irreducible A (n + 1)).lower i i' := rfl
  have h1 : (irreducible A (n + 1)).weightPow A 2 i i' = (weylModule (A ^ 2)⁻¹ n).Kinv i i' := by
    change Matrix.diagonal (fun i : Fin (n + 1) =>
      ((A ^ (2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℕ))) : kˣ) : k)) i i' =
      Matrix.diagonal (fun i : Fin (n + 1) =>
        (((A ^ 2)⁻¹ ^ (-((n : ℤ) - 2 * (i : ℕ))) : kˣ) : k)) i i'
    refine congrArg (fun d => Matrix.diagonal d i i') (funext fun a => congrArg Units.val ?_)
    rw [inv_zpow', neg_neg, zpow_mul, zpow_ofNat]
    push_cast
    ring_nf
  have h2 : (weylModule (A ^ 2)⁻¹ n).F i i' * basisFactor (A ^ 2)⁻¹ i' =
      basisFactor (A ^ 2)⁻¹ i * (irreducible A (n + 1)).lower i i' := by
    by_cases h : (i : ℕ) = (i' : ℕ) + 1
    · have hF : (weylModule (A ^ 2)⁻¹ n).F i i' =
          QuantumGroup.qInt (A ^ 2)⁻¹ ((i' : ℕ) + 1) := by
        simp [weylModule, h]
      have hl : (irreducible A (n + 1)).lower i i' = 1 := by
        simp [irreducible, h]
      rw [hF, hl, h]
      simp only [basisFactor, Finset.prod_range_succ]
      ring
    · simp [weylModule, irreducible, h]
  have h3 : (weylModule (A ^ 2)⁻¹ n).Kinv i i' * basisFactor (A ^ 2)⁻¹ i' =
      basisFactor (A ^ 2)⁻¹ i * (weylModule (A ^ 2)⁻¹ n).Kinv i i' := by
    by_cases h : i = i'
    · rw [h, mul_comm]
    · rw [← h1, show (irreducible A (n + 1)).weightPow A 2 i i' = 0 from
        Matrix.diagonal_apply_ne _ h, zero_mul, mul_zero]
  have hF : (vermaQuotient (A ^ 2)⁻¹ n).F i i' = (irreducible A (n + 1)).lower i i' := by
    by_cases h : (i : ℕ) = i' + 1 <;> simp [vermaQuotient, irreducible, h]
  have hK : (vermaQuotient (A ^ 2)⁻¹ n).Kinv i i' = (weylModule (A ^ 2)⁻¹ n).Kinv i i' := rfl
  have hOne : ∀ x y : Fin 2, (1 : Matrix (Fin 2) (Fin 2) k) x y =
      (1 : Matrix Bool Bool k) (decide (x = 0)) (decide (y = 0)) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [Matrix.one_apply]
  have hFund : ∀ x y : Fin 2, (vermaQuotient (A ^ 2)⁻¹ 1).F x y =
      (fundamental : Canon.QHolonomicity.WeightModule k Bool).lower
        (decide (x = 0)) (decide (y = 0)) := by
    intro x y
    change (if (x : ℕ) = (y : ℕ) + 1 then (1 : k) else 0) = _
    fin_cases x <;> fin_cases y <;> simp [fundamental]
  have hV : (WeightModuleB.tensorObj (vermaQuotient (A ^ 2)⁻¹ n) (vermaQuotient (A ^ 2)⁻¹ 1)).F
        (i, j) (i', j') =
      (irreducible A (n + 1)).lower i i' *
          (1 : Matrix Bool Bool k) (decide (j = 0)) (decide (j' = 0)) +
        (weylModule (A ^ 2)⁻¹ n).Kinv i i' *
          (fundamental : Canon.QHolonomicity.WeightModule k Bool).lower
            (decide (j = 0)) (decide (j' = 0)) := by
    rw [← hF, ← hK, ← hOne j j', ← hFund j j']
    rfl
  refine ⟨by rw [hL, h1]; linear_combination hV, ?_⟩
  rw [← hT, hL, h1]
  calc
    _ = (weylModule (A ^ 2)⁻¹ n).F i i' * basisFactor (A ^ 2)⁻¹ i' *
          (1 : Matrix Bool Bool k) (decide (j = 0)) (decide (j' = 0)) +
        (weylModule (A ^ 2)⁻¹ n).Kinv i i' * basisFactor (A ^ 2)⁻¹ i' *
          (fundamental : Canon.QHolonomicity.WeightModule k Bool).lower
            (decide (j = 0)) (decide (j' = 0)) := by ring
    _ = _ := by
      rw [h2, h3]
      ring

/-- The lowering operator of the proofs is `F` on the Weyl modules, for the other order of the
factors and up to the change of basis. -/
private theorem lower_eq (i i' : Fin (n + 1)) (j j' : Fin 2) :
    (WeightModuleB.tensorObj (weylModule (A ^ 2)⁻¹ n) (weylModule (A ^ 2)⁻¹ 1)).F
        (i, j) (i', j') * basisFactor (A ^ 2)⁻¹ i' =
      basisFactor (A ^ 2)⁻¹ i *
        (fundamental.tensor A (irreducible A (n + 1))).lower (j = 0, i) (j' = 0, i') :=
  (lower_eq_and A i i' j j').2

/-- The lowering operator of the proofs is `F` on the quotients of the Verma modules, for the other
order of the factors. -/
private theorem lower_vermaQuotient_eq (i i' : Fin (n + 1)) (j j' : Fin 2) :
    (WeightModuleB.tensorObj (vermaQuotient (A ^ 2)⁻¹ n) (vermaQuotient (A ^ 2)⁻¹ 1)).F
        (i, j) (i', j') =
      (fundamental.tensor A (irreducible A (n + 1))).lower (j = 0, i) (j' = 0, i') :=
  (lower_eq_and A i i' j j').1

/-- The columns of the proofs arise from the first one by the powers of the lowering operator. -/
private theorem pow_mulVec_eq (s : Bool) {T : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) k}
    (hT : ∀ (i i' : Fin (n + 1)) (j j' : Fin 2), T (i, j) (i', j') =
      (fundamental.tensor A (irreducible A (n + 1))).lower
        (j = 0, i) (j' = 0, i')) {a : ℕ} (ha : a < fusionDim (n + 1) s) :
    (T ^ a).mulVec (fun p => fusionEntry A (n + 1) s (p.2 = 0) p.1 0) =
      fun p : Fin (n + 1) × Fin 2 =>
        fusionEntry A (n + 1) s (p.2 = 0) p.1 a := by
  induction a with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
  | succ a ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    funext ⟨i, j⟩
    have h := fusionEntry_lower A s (j = 0) i (⟨a, by omega⟩ : Fin (fusionDim (n + 1) s))
    rw [sum_mul_lower_irreducible A (fun x => fusionEntry A (n + 1) s (j = 0) i x), if_pos ha,
      Fintype.sum_prod_type_right, Fintype.sum_congr _ _ fun _ => Fintype.sum_bool _] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hT]
    exact h.symm

/-- **The entries on the first summand** agree. The truth value says
which vector of the two-dimensional module is meant: `true` is the highest weight vector. -/
theorem fusionEntry_true_eq (b : Bool) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    fusionEntry A (n + 1) true b i j =
      clebschGordan (A ^ 2)⁻¹ n 1 0 (i, if b then 0 else 1) j := by
  have h0 : (fun p : Fin (n + 1) × Fin 2 => fusionEntry A (n + 1) true (p.2 = 0) p.1 0) =
      clebschGordanVector (A ^ 2)⁻¹ n 1 0 := by
    rw [clebschGordanVector_one_zero]
    funext ⟨i, j⟩
    fin_cases j <;> simp [fusionEntry, Pi.single_apply]
  have h := congrFun (pow_mulVec_eq A true (lower_vermaQuotient_eq A)
    (j.2.trans_eq (fusionDim_succ n).1.symm)) (i, if b then 0 else 1)
  rw [h0] at h
  cases b <;> exact h.symm

/-- **The entries on the second summand** agree, up to a factor: the proofs
scale the highest weight vector so that the coefficient of `v₁ ⊗ w₀` is `1`. -/
theorem fusionEntry_false_eq (b : Bool) (i : Fin (n + 1)) (j : Fin n) :
    fusionEntry A (n + 1) false b i j = -(((A ^ 2)⁻¹ : kˣ) : k) *
      clebschGordan (A ^ 2)⁻¹ n 1 1 (i, if b then 0 else 1) j := by
  have h0 : (fun p : Fin (n + 1) × Fin 2 => fusionEntry A (n + 1) false (p.2 = 0) p.1 0) =
      (-(((A ^ 2)⁻¹ : kˣ) : k)) • clebschGordanVector (A ^ 2)⁻¹ n 1 1 := by
    rw [clebschGordanVector_one_one _ j.pos.ne']
    have h1 (i : Fin (n + 1)) : i = 1 ↔ (i : ℕ) = 1 := by
      rw [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (Nat.succ_lt_succ j.pos)]
    have hq : Canon.qNat (A ^ 2) n = QuantumGroup.qInt (A ^ 2)⁻¹ n := by
      rw [QuantumGroup.qInt_inv, QuantumGroup.qInt_natCast]
      rfl
    funext ⟨i, j⟩
    fin_cases j
    · simp [fusionEntry, Pi.single_apply, h1, neg_ite]
    · simp [fusionEntry, Pi.single_apply, fusionGamma, hq]
  have h := congrFun (pow_mulVec_eq A false (lower_vermaQuotient_eq A)
    (j.2.trans_eq (fusionDim_succ n).2.symm)) (i, if b then 0 else 1)
  rw [h0, Matrix.mulVec_smul] at h
  cases b <;> exact h.symm

/-- The official matrices for the two summands of `V_n ⊗ V_1` side by side. -/
def officialMatrix (q : kˣ) (n : ℕ) : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 2) ⊕ Fin n) k :=
  Matrix.fromCols (clebschGordan q n 1 0) (clebschGordan q n 1 1)

/-- **The matrices** of the two embeddings agree, up to the order of the basis
vectors and the factor `-A⁻²` on the second summand. -/
theorem fusionMatrix_eq (n : ℕ) :
    ∃ e : (Σ s, Fin (fusionDim (n + 1) s)) ≃ Fin (n + 2) ⊕ Fin n,
      (∀ j, e ⟨true, j⟩ = Sum.inl (Fin.cast (fusionDim_succ n).1 j)) ∧
      (∀ j, e ⟨false, j⟩ = Sum.inr (Fin.cast (fusionDim_succ n).2 j)) ∧
      fusionMatrix A (n + 1) = (officialMatrix (A ^ 2)⁻¹ n * Matrix.diagonal
        (Sum.elim 1 fun _ => -(((A ^ 2)⁻¹ : kˣ) : k))).submatrix
          (fun p : Bool × Fin (n + 1) => (p.2, if p.1 then 0 else 1)) e := by
  refine ⟨⟨fun x => match x with
      | ⟨true, j⟩ => Sum.inl (Fin.cast (fusionDim_succ n).1 j)
      | ⟨false, j⟩ => Sum.inr (Fin.cast (fusionDim_succ n).2 j),
    Sum.elim (fun j => ⟨true, Fin.cast (fusionDim_succ n).1.symm j⟩)
      fun j => ⟨false, Fin.cast (fusionDim_succ n).2.symm j⟩, ?_, ?_⟩,
    fun _ => rfl, fun _ => rfl, ?_⟩
  · rintro ⟨_ | _, j⟩ <;> rfl
  · rintro (j | j) <;> rfl
  · ext ⟨b, i⟩ ⟨s, j⟩
    have h := Matrix.mul_diagonal (Sum.elim 1 fun _ => -(((A ^ 2)⁻¹ : kˣ) : k))
      (officialMatrix (A ^ 2)⁻¹ n) (i, if b then 0 else 1)
    cases s
    · exact ((fusionEntry_false_eq A b i (Fin.cast (fusionDim_succ n).2 j)).trans
        (mul_comm _ _)).trans (h (Sum.inr _)).symm
    · exact ((fusionEntry_true_eq A b i (Fin.cast (fusionDim_succ n).1 j)).trans
        (mul_one _).symm).trans (h (Sum.inl _)).symm

end Published3.Links.ClebschGordan
