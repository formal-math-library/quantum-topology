import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.HighestWeight

/-!
# Crossings on tensor powers of a module of quantum `sl₂`

The commutator relation passes to tensor products, the positive crossing commutes with the raising
operator as well as with the lowering one, and on neighbouring positions of a tensor power the
positive crossings satisfy the braid relations.

## Main results

* `Canon.QHolonomicity.WeightModule.hasCommutatorRelation_power`
* `Canon.QHolonomicity.WeightModule.commute_localMatrix_raise`
* `Canon.QHolonomicity.WeightModule.localMatrix_braid`
-/

open Matrix
open scoped Kronecker

namespace Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The tensor product of two modules with the commutator relation has it. -/
theorem hasCommutatorRelation_tensor {M : WeightModule K ι} {N : WeightModule K κ}
    (hM : M.HasCommutatorRelation A) (hN : N.HasCommutatorRelation A) :
    (M.tensor A N).HasCommutatorRelation A := by
  have hw : ∀ k, (M.tensor A N).weightPow A k = M.weightPow A k ⊗ₖ N.weightPow A k := fun k => by
    rw [weightPow, weightPow, weightPow, diagonal_kronecker_diagonal]
    congr 1
    funext x
    simp [tensor, mul_add, zpow_add]
  have h1 := show _ = _ from weightPow_mul_lower A M (-2)
  have h2 := weightPow_mul_raise A N 2
  have hsub : ∀ (P P' : Matrix ι ι K) (Q : Matrix κ κ K), (P - P') ⊗ₖ Q = P ⊗ₖ Q - P' ⊗ₖ Q :=
    fun P P' Q => by ext; simp [sub_mul]
  have hsub' : ∀ (P : Matrix ι ι K) (Q Q' : Matrix κ κ K), P ⊗ₖ (Q - Q') = P ⊗ₖ Q - P ⊗ₖ Q' :=
    fun P Q Q' => by ext; simp [mul_sub]
  have key : (M.tensor A N).raise * (M.tensor A N).lower -
      (M.tensor A N).lower * (M.tensor A N).raise =
      (M.raise * M.lower - M.lower * M.raise) ⊗ₖ N.weightPow A 2 +
        M.weightPow A (-2) ⊗ₖ (N.raise * N.lower - N.lower * N.raise) := by
    simp only [tensor, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one, h1, h2,
      smul_kronecker, kronecker_smul, hsub, hsub']
    norm_num
    abel
  rw [HasCommutatorRelation, key, smul_add, ← smul_kronecker, ← kronecker_smul,
    show _ = _ from hM, show _ = _ from hN, hw, hw, hsub, hsub']
  abel

/-- Renaming the basis keeps the commutator relation. -/
theorem HasCommutatorRelation.reindex {M : WeightModule K ι} (hM : M.HasCommutatorRelation A)
    (e : ι ≃ κ) : (M.reindex e).HasCommutatorRelation A := by
  have hw : ∀ k, (M.reindex e).weightPow A k = (M.weightPow A k).submatrix e.symm e.symm :=
    fun k => by
      simp [weightPow, WeightModule.reindex, submatrix_diagonal_equiv, Function.comp_def]
  rw [HasCommutatorRelation, hw, hw]
  simp only [WeightModule.reindex, submatrix_mul_equiv]
  exact congrArg (fun Z : Matrix ι ι K => Z.submatrix e.symm e.symm) hM

/-- The tensor powers of a module with the commutator relation have it. -/
theorem hasCommutatorRelation_power {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) :
    ∀ n : ℕ, (M.power A n).HasCommutatorRelation A
  | 0 => by simp [HasCommutatorRelation, power, unit, weightPow]
  | n + 1 => (hasCommutatorRelation_tensor (hasCommutatorRelation_power hM n) hM).reindex _

omit [Fintype ι] [Fintype κ] in
/-- Exchanging the operators reverses the factors of a tensor product. -/
theorem lower_flip_tensor (M : WeightModule K ι) (N : WeightModule K κ) :
    (N.flip.tensor A M.flip).lower = (M.tensor A N).raise.submatrix Prod.swap Prod.swap := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [tensor, flip, weightPow, diagonal_apply, one_apply]
  split_ifs <;> ring

/-- Exchanging the operators of both modules exchanges the strands of the R-matrix. -/
theorem rMatrix_flip (A : Kˣ) (M : WeightModule K ι) (N : WeightModule K κ) (u u' : ι)
    (l l' : κ) : rMatrix A N.flip M.flip l u l' u' = rMatrix A M N u l u' l' := by
  set k := ((N.wt l - N.wt l') / 2).toNat with hk
  rw [rMatrix_eq_lower A M N u u' l l' hk, rMatrix,
    show ((N.flip.wt l' - N.flip.wt l) / 2).toNat = k by
      simp only [flip, hk]; congr 2; ring]
  simp only [flip, neg_mul_neg, mul_comm (N.wt l)]
  ring

/-- The positive crossing commutes with the raising operator of the tensor square. -/
theorem commute_crossingMatrix_raise (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) :
    Commute (crossingMatrix A true M) (M.pairModule A).raise := by
  have h := commute_crossingMatrix_true hA hM.flip
  have hc : crossingMatrix A true M.flip =
      (crossingMatrix A true M).submatrix (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) := by
    ext x y
    simp [crossingMatrix, braiding, rMatrix_flip]
  have hp : (M.flip.pairModule A).lower =
      (M.pairModule A).raise.submatrix (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) := by
    simp [pairModule, reindex, lower_flip_tensor]
  rw [Commute, SemiconjBy, hc, hp, submatrix_mul_equiv, submatrix_mul_equiv] at h
  simpa [Commute, SemiconjBy] using
    congrArg (fun Z => Z.submatrix (Equiv.prodComm ι ι) (Equiv.prodComm ι ι)) h

variable (A) (M : WeightModule K ι)

omit [Fintype ι] in
theorem raise_power_succ (n : ℕ) : (M.power A (n + 1)).raise =
    (1 ⊗ₖ (M.power A n).raise + M.raise ⊗ₖ (M.power A n).weightPow A (-2)).submatrix
      (Fin.consEquiv fun _ => ι).symm (Fin.consEquiv fun _ => ι).symm := by
  ext w' w
  obtain ⟨⟨a', x'⟩, rfl⟩ := (Fin.consEquiv fun _ => ι).surjective w'
  obtain ⟨⟨a, x⟩, rfl⟩ := (Fin.consEquiv fun _ => ι).surjective w
  simp [power, reindex, tensor, mul_comm]

omit [Fintype ι] in
theorem raise_power_two (n : ℕ) : (M.power A (n + 2)).raise =
    (1 ⊗ₖ (M.power A n).raise + (M.pairModule A).raise ⊗ₖ
      (M.power A n).weightPow A (-2)).submatrix (consTwo n).symm (consTwo n).symm := by
  ext w' w
  obtain ⟨⟨⟨a', b'⟩, x'⟩, rfl⟩ := (consTwo n).surjective w'
  obtain ⟨⟨⟨a, b⟩, x⟩, rfl⟩ := (consTwo n).surjective w
  rw [raise_power_succ, Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  simp only [consTwo, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Matrix.add_apply, kroneckerMap_apply,
    raise_power_succ A M n, Matrix.submatrix_apply, weightPow, diagonal_apply, one_apply,
    Equiv.apply_eq_iff_eq]
  have hwt : ∀ (b : ι) (x : Fin n → ι), (M.power A (n + 1)).wt ((Fin.consEquiv fun _ => ι) (b, x)) =
      M.wt b + (M.power A n).wt x := fun b x => by
    simp [wt_power, Fin.sum_univ_succ]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> by_cases hx : x' = x <;>
    simp [ha, hb, hx, pairModule, reindex, tensor, weightPow, mul_add] <;>
    simp [hwt, mul_add, zpow_add₀ A.ne_zero] <;> ring

variable {A M}

/-- A two-site map that commutes with the raising operator of the square commutes, at each pair
of neighbouring sites, with that of the power. -/
theorem commute_localMatrix_raise {B : Matrix (ι × ι) (ι × ι) K}
    (hw : PreservesWeight (M.pairModule A).wt B) (hB : Commute B (M.pairModule A).raise) :
    ∀ {n : ℕ} (i : Fin n), Commute (localMatrix B i) (M.power A (n + 1)).raise
  | 0, i => i.elim0
  | n + 1, i => by
    cases i using Fin.cases with
    | zero =>
      rw [localMatrix_zero, raise_power_two, Commute, SemiconjBy, submatrix_mul_equiv,
        submatrix_mul_equiv]
      congr 1
      rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul]
      simp only [hB.eq, one_mul, mul_one]
    | succ i =>
      rw [localMatrix_succ, raise_power_succ, Commute, SemiconjBy, submatrix_mul_equiv,
        submatrix_mul_equiv]
      congr 1
      rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, (commute_localMatrix_raise hw hB i).eq,
        (commute_weightPow (preservesWeight_localMatrix hw i) (-2)).eq]
      simp only [one_mul, mul_one]

section BraidRelations

/-- Two-site maps at disjoint pairs of sites commute. -/
theorem localMatrix_commute_of_le (B C : Matrix (ι × ι) (ι × ι) K) :
    ∀ {n : ℕ} (i j : Fin n), (i : ℕ) + 2 ≤ j → Commute (localMatrix B i) (localMatrix C j)
  | 0, i, _, _ => i.elim0
  | 1, i, j, h => by omega
  | n + 2, i, j, h => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from fun e => by simp [e] at h)
    cases i using Fin.cases with
    | succ i =>
      have := localMatrix_commute_of_le B C i j (by simpa using h)
      rw [localMatrix_succ, localMatrix_succ, Commute, SemiconjBy, submatrix_mul_equiv,
        submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, this.eq]
    | zero =>
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from fun e => by simp [e] at h)
      have hC : localMatrix C j.succ.succ = ((1 : Matrix (ι × ι) (ι × ι) K) ⊗ₖ
          localMatrix C j).submatrix (consTwo _).symm (consTwo _).symm := by
        ext w' w
        obtain ⟨⟨⟨a', b'⟩, x'⟩, rfl⟩ := (consTwo (n + 1)).surjective w'
        obtain ⟨⟨⟨a, b⟩, x⟩, rfl⟩ := (consTwo (n + 1)).surjective w
        rw [localMatrix_succ, localMatrix_succ]
        simp [consTwo, one_apply, Prod.ext_iff, ite_and]
        split_ifs <;> rfl
      rw [localMatrix_zero, hC, Commute, SemiconjBy, submatrix_mul_equiv, submatrix_mul_equiv,
        ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]

/-- A two-site map on the first two of three sites. -/
def leftPair (B : Matrix (ι × ι) (ι × ι) K) : Matrix (ι × ι × ι) (ι × ι × ι) K :=
  (B ⊗ₖ (1 : Matrix ι ι K)).submatrix (Equiv.prodAssoc ι ι ι).symm (Equiv.prodAssoc ι ι ι).symm

/-- The Yang–Baxter equation of the positive crossing. -/
theorem crossingMatrix_yangBaxter (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) :
    let B := crossingMatrix A true M
    ((1 : Matrix ι ι K) ⊗ₖ B) * leftPair B * ((1 : Matrix ι ι K) ⊗ₖ B) =
      leftPair B * ((1 : Matrix ι ι K) ⊗ₖ B) * leftPair B := by
  intro B
  let T := M.tensor A M
  set R := ((1 : Matrix ι ι K) ⊗ₖ B) * leftPair B
  have hR : ∀ o i : ι × ι × ι, R o i =
      rMatrix A T M (i.2.2, i.2.1) i.1 (o.2.1, o.1) o.2.2 := by
    rintro ⟨o₀, o₁, o₂⟩ ⟨i₀, i₁, i₂⟩
    rw [rMatrix_tensor_left hA]
    simp only [R, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    simp only [leftPair, kroneckerMap_apply, one_apply, submatrix_apply, Equiv.prodAssoc_symm_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [B, crossingMatrix, braiding, mul_comm]
  have hg : IsHom T T (B.submatrix (Equiv.prodComm ι ι) (Equiv.prodComm ι ι)) := by
    have hwt : ∀ x y, B x y ≠ 0 → (M.pairModule A).wt x = (M.pairModule A).wt y :=
      fun _ _ => wt_eq_of_crossingMatrix_ne_zero
    refine ⟨fun x y h => by simpa [pairModule, reindex] using hwt _ _ h, ?_, ?_⟩
    · have h := (commute_crossingMatrix_raise hA hM).eq
      have h' := congrArg (fun Z : Matrix (ι × ι) (ι × ι) K => Z.submatrix (Equiv.prodComm ι ι)
        (Equiv.prodComm ι ι)) h
      simp only [← submatrix_mul_equiv _ _ _ (Equiv.prodComm ι ι) _] at h'
      simp [pairModule, reindex, Function.comp_def] at h'
      exact h'
    · have h := (commute_crossingMatrix_true hA hM).eq
      have h' := congrArg (fun Z : Matrix (ι × ι) (ι × ι) K => Z.submatrix (Equiv.prodComm ι ι)
        (Equiv.prodComm ι ι)) h
      simp only [← submatrix_mul_equiv _ _ _ (Equiv.prodComm ι ι) _] at h'
      simp [pairModule, reindex, Function.comp_def] at h'
      exact h'
  refine Eq.trans ?_ (mul_assoc _ _ _).symm
  change R * _ = _ * R
  refine Matrix.ext fun ⟨o₀, o₁, o₂⟩ ⟨i₀, i₁, i₂⟩ => ?_
  have h := sum_rMatrix_upper A hg M (i₂, i₁) i₀ o₂ (o₁, o₀)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hR]
  simp only [leftPair, kroneckerMap_apply, one_apply, submatrix_apply, Equiv.prodAssoc_symm_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq]
  simp only [Fintype.sum_prod_type, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h
  rw [Finset.sum_comm] at h
  conv_rhs at h => rw [Finset.sum_comm]
  simpa [mul_comm] using h

/-- The positive crossings at neighbouring sites satisfy the braid relation. -/
theorem localMatrix_braid (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) :
    ∀ {n : ℕ} (i : Fin n),
      let B := crossingMatrix A true M
      localMatrix B i.castSucc * localMatrix B i.succ * localMatrix B i.castSucc =
        localMatrix B i.succ * localMatrix B i.castSucc * localMatrix B i.succ
  | 0, i => i.elim0
  | n + 1, i => by
    intro B
    cases i using Fin.cases with
    | succ i =>
      have := localMatrix_braid hA hM i
      rw [Fin.castSucc_succ, localMatrix_succ, localMatrix_succ B i.succ]
      simp only [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
      rw [this]
    | zero =>
      let e : (ι × ι × ι) × (Fin n → ι) ≃ (Fin (n + 3) → ι) :=
        ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr (consTwo n))).trans
          (Fin.consEquiv fun _ => ι)
      have h0 : localMatrix B (0 : Fin (n + 2)) =
          (leftPair B ⊗ₖ (1 : Matrix (Fin n → ι) (Fin n → ι) K)).submatrix e.symm e.symm := by
        rw [localMatrix_zero]
        ext w' w
        obtain ⟨⟨⟨a', b', c'⟩, x'⟩, rfl⟩ := e.surjective w'
        obtain ⟨⟨⟨a, b, c⟩, x⟩, rfl⟩ := e.surjective w
        simp [e, consTwo, leftPair, one_apply, ite_and]
        split_ifs <;> simp_all
      have h1 : localMatrix B (Fin.succ (0 : Fin (n + 1))) = (((1 : Matrix ι ι K) ⊗ₖ B) ⊗ₖ
          (1 : Matrix (Fin n → ι) (Fin n → ι) K)).submatrix e.symm e.symm := by
        rw [localMatrix_succ, localMatrix_zero]
        ext w' w
        obtain ⟨⟨⟨a', b', c'⟩, x'⟩, rfl⟩ := e.surjective w'
        obtain ⟨⟨⟨a, b, c⟩, x⟩, rfl⟩ := e.surjective w
        simp [e, consTwo, mul_assoc]
      rw [Fin.castSucc_zero, h0, h1]
      simp only [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
      rw [crossingMatrix_yangBaxter hA hM]

end BraidRelations

end Canon.QHolonomicity.WeightModule
