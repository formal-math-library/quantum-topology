/-
The Yang–Baxter equation for the braiding of a Verma module of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.VermaQuasiRMatrix
import Canon.Lemmas.QuantumGroup.VermaWeightSpace
import Canon.Lemmas.QuantumGroup.WeightOperator
import Canon.Lemmas.YangBaxter.Generator

/-!
# The Yang–Baxter equation for the braiding of a Verma module

Let `M` be a Verma module of the quantum group of a Cartan datum of finite type, for `q` not a
root of unity, and let `B = Θ D σ` be its braiding, an operator on `M ⊗ M`.

## Main results

* `QuantumGroup.VermaModuleB.braiding_yangBaxter`: the Yang–Baxter equation
  `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `M ⊗ (M ⊗ M)`.

The braiding commutes with the operators `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, by which the generators `F_i` act
on a tensor product, since the quasi-R-matrix intertwines two coproducts.  As the `F_i` generate
`M` from the highest weight vector `η`, and `B (η ⊗ y)` is a multiple of `y ⊗ η` for weight vectors
`y`, the equation follows from `YangBaxter.yangBaxter_of_generator`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace VermaModuleB

variable {I k : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Field k]

section Quasi

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
  (x : I → ℤ)

/-- The quasi-R-matrix on a Verma module carries the action of `F_i` through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i` to the one through `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem squareAct_F_mul_quasiRMatrix (i : I) :
    squareAct q C x (1 ⊗ₜ[k] Uq.F k q (RootDatum.rootLattice C) i +
        Uq.F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          Uq.K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) *
        quasiRMatrix hq hw x =
      quasiRMatrix hq hw x *
        squareAct q C x (1 ⊗ₜ[k] Uq.F k q (RootDatum.rootLattice C) i +
          Uq.F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
            Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) := by
  have h : quasiRMatrix hq hw x = OIntRep.sumEnd (squareAct q C x) (Uq.quasiFamily q C)
      fun t => (quasiRMatrix_apply_eq_finsum hq hw x t).1 :=
    LinearMap.ext fun t => (quasiRMatrix_apply_eq_finsum hq hw x t).2
  rw [h]
  exact OIntRep.mul_sumEnd _ _ _ ((RootDatum.rootLattice C).root i) fun ν =>
    (Uq.isQuasiRMatrix_quasiFamily hw.isFiniteType hq).comul_F_mul ν i

end Quasi

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
  (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The quasi-R-matrix commutes with the tensor squares of the operators that are scalar on the
weight spaces. -/
theorem quasiRMatrix_map_pairingOp (z : I → ℤ)
    (t : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :
    quasiRMatrix hq hw x (TensorProduct.map
        (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z)
        (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z) t) =
      TensorProduct.map (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z)
        (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z) (quasiRMatrix hq hw x t) := by
  set T := pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z
  have hΘ := Uq.isQuasiRMatrix_quasiFamily (k := k) hw.isFiniteType hq
  have h : ∀ ν t, squareAct (s ^ C.index) C x (Uq.quasiFamily (s ^ C.index) C ν)
      (TensorProduct.map T T t) = TensorProduct.map T T
        (squareAct (s ^ C.index) C x (Uq.quasiFamily (s ^ C.index) C ν) t) := fun ν t => by
    have hmem := hΘ.mem_span ν
    generalize Uq.quasiFamily (s ^ C.index) C ν = u at hmem ⊢
    induction hmem using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul c a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]
    | mem u hu =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hu
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul v v' =>
        have h1 := pairingOp_smul hq (pbwBasis_mem_weightSpace_pbwWeight hq hw x) z
          (OIntRep.monomialSpan_F_le ν ha).2 v
        have h2 := pairingOp_smul hq (pbwBasis_mem_weightSpace_pbwWeight hq hw x) z
          (OIntRep.monomialSpan_E_le ν hb).2 v'
        have h3 : ((s ^ (-C.scaledWeightForm z (C.toWeight ⇑(-ν))) : kˣ) : k) *
            ((s ^ (-C.scaledWeightForm z (C.toWeight ⇑ν)) : kˣ) : k) = 1 := by
          rw [← Units.val_mul, ← zpow_add, Finsupp.coe_neg, CartanDatum.toWeight_neg,
            C.scaledWeightForm_neg_right, neg_neg, add_neg_cancel, zpow_zero, Units.val_one]
        refine Eq.symm ((congrArg₂ (· ⊗ₜ[k] ·) h1 h2).trans ?_)
        rw [TensorProduct.smul_tmul_smul, h3, one_smul]
        rfl
  rw [(quasiRMatrix_apply_eq_finsum hq hw x _).2, (quasiRMatrix_apply_eq_finsum hq hw x t).2,
    map_finsum _ (quasiRMatrix_apply_eq_finsum hq hw x t).1]
  exact finsum_congr fun ν => h ν t

/-- **The braiding commutes with the operators `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.** -/
theorem braiding_map_F (i : I)
    (t : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :
    braiding s hq hw x
        (TensorProduct.map
            (Algebra.lsmul k k _ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i))
            (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) (C.simpleRoot i)) t +
          (Algebra.lsmul k k _ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i)).lTensor _ t) =
      TensorProduct.map
          (Algebra.lsmul k k _ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i))
          (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) (C.simpleRoot i))
          (braiding s hq hw x t) +
        (Algebra.lsmul k k _ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i)).lTensor _
          (braiding s hq hw x t) := by
  have hb := pbwBasis_mem_weightSpace_pbwWeight hq hw x
  set Φ : Module.End k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :=
    Algebra.lsmul k k _ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i)
  have hα : C.toWeight ⇑((RootDatum.rootLattice C).root i) = C.simpleRoot i := by
    rw [LatticeDatum.rootLattice_root, Finsupp.single_eq_pi_single, CartanDatum.toWeight_single]
  have hα' : C.toWeight ⇑(-(RootDatum.rootLattice C).root i) = -C.simpleRoot i := by
    rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, hα]
  have hΦ : ∀ z v, pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z (Φ v) =
      ((s ^ (-C.scaledWeightForm z (-C.simpleRoot i)) : kˣ) : k) •
        Φ (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z v) := fun z v =>
    hα' ▸ pairingOp_smul hq hb z (Uq.F_mem_gradedPart _ _ _ i) v
  have hK : ∀ μ : I →₀ ℤ, squareAct (s ^ C.index) C x
      (1 ⊗ₜ[k] Uq.F k _ _ i + Uq.F k _ _ i ⊗ₜ[k] Uq.K k _ _ μ) = Φ.lTensor _ +
        TensorProduct.map Φ
          (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) (C.toWeight ⇑(-μ))) := fun μ =>
    (map_add _ _ _).trans (congrArg₂ (· + ·)
      (congrArg (TensorProduct.map · Φ) (map_one (Algebra.lsmul k k _)))
      (congrArg (TensorProduct.map Φ) (LinearMap.ext (K_smul_eq_pairingOp hb μ))))
  have h3 := LinearMap.congr_fun (squareAct_F_mul_quasiRMatrix hq hw x i)
    (diagonalPart s hq hw x (TensorProduct.comm k _ _ t))
  rw [hK, hK, neg_neg, hα, hα', Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.add_apply] at h3
  refine Eq.trans ?_ (h3.symm.trans (add_comm _ _))
  refine congrArg (quasiRMatrix hq hw x) ?_
  change pairingSqOp C s (pbwBasis hq hw x) (pbwWeight C w x) (TensorProduct.comm k _ _ _) = _
  rw [map_add, ← TensorProduct.map_comm, LinearMap.lTensor, ← TensorProduct.map_comm, map_add]
  refine congrArg₂ (· + ·) ?_ (pairingSqOp_rTensor hΦ _)
  refine Eq.trans ?_ (pairingSqOp_map_neg hΦ _)
  rw [neg_neg]

/-- **The Yang–Baxter equation.**  For `q` not a root of unity, the braiding `B` of a Verma module
`M` of a quantum group of finite type satisfies `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `M ⊗ (M ⊗ M)`, where
`B₂₃ = id ⊗ B` and `B₁₂` is `B ⊗ id` carried along the associator. -/
theorem braiding_yangBaxter :
    (TensorProduct.assoc k
          (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
          (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
          (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))).conj
          ((braiding s hq hw x).rTensor _) *
        (braiding s hq hw x).lTensor _ *
        (TensorProduct.assoc k _ _ _).conj ((braiding s hq hw x).rTensor _) =
      (braiding s hq hw x).lTensor _ *
        (TensorProduct.assoc k _ _ _).conj ((braiding s hq hw x).rTensor _) *
        (braiding s hq hw x).lTensor _ := by
  have hB : ∀ z t, braiding s hq hw x (TensorProduct.map
      (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z)
      (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z) t) =
      TensorProduct.map (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z)
        (pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) z) (braiding s hq hw x t) :=
    fun z t => by
      refine Eq.trans ?_ (quasiRMatrix_map_pairingOp s hq hw x z _)
      refine congrArg (quasiRMatrix hq hw x) (Eq.trans ?_ (pairingSqOp_map_pairingOp z _))
      exact congrArg (diagonalPart s hq hw x) (TensorProduct.map_comm _ _ t).symm
  refine YangBaxter.yangBaxter_of_generator
    (η := vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
    (Φ := fun i => Algebra.lsmul k k _ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i))
    (κ := fun i => pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) (C.simpleRoot i))
    (T := pairingOp C s (pbwBasis hq hw x) (pbwWeight C w x) x)
    (fun S h0 hS => ?_) (fun i v => ?_) (braiding_map_F s hq hw x) (fun i => hB _) (fun y => ?_)
    (hB x)
  · rw [eq_top_iff, ← span_prod_F_smul_vermaVac, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => simpa using h0
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, mul_smul]
      exact hS i _ ih
  · exact ((Module.End.isUnit_iff _).1 (isUnit_constr_units_smul (pbwBasis hq hw x) _)).2 v
  · change quasiRMatrix hq hw x (pairingSqOp C s (pbwBasis hq hw x) (pbwWeight C w x)
      (y ⊗ₜ[k] vermaVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) = _
    rw [← pbwBasis_zero hq hw x, pairingSqOp_tmul_basis, pbwWeight_zero, pbwBasis_zero,
      quasiRMatrix_tmul_vermaVac_eq]

end VermaModuleB

end QuantumGroup
