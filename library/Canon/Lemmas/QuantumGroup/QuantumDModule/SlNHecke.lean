/-
The braiding of the defining representation of U_t(sl_N) in a standard ribbon structure.
-/
import Canon.QuantumGroup.QuantumDModule.SlN
import Canon.Lemmas.RootSystem.TypeADet
import Canon.Lemmas.QuantumGroup.TypeAVector.Braiding
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix

/-!
# The Hecke relation of a standard ribbon structure of `U_t(sl_N)`

* `QuantumGroup.SlN.category_definingRep`: the defining representation is of type 1, so it is in
  the class of every standard ribbon structure.
* `QuantumGroup.SlN.braiding_definingRep`: its braiding is `TypeAVector.vectorBraiding`.
* `QuantumGroup.SlN.braiding_hecke`: the braiding satisfies the Hecke relation.
-/

universe u v

open TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hopf.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The braiding commutes with the action of `x` when the coproduct of `x` has two terms. -/
theorem braiding_comul_two (V : FDRep k U) (hV : 𝓡.category V) {x a b c d : U}
    (h : Coalgebra.comul (R := k) x = a ⊗ₜ[k] b + c ⊗ₜ[k] d) (v w : V.V) :
    𝓡.braiding V V hV hV (V.ρ a v ⊗ₜ[k] V.ρ b w + V.ρ c v ⊗ₜ[k] V.ρ d w) =
      TensorProduct.map (V.ρ a) (V.ρ b) (𝓡.braiding V V hV hV (v ⊗ₜ[k] w)) +
        TensorProduct.map (V.ρ c) (V.ρ d) (𝓡.braiding V V hV hV (v ⊗ₜ[k] w)) := by
  have e : tensorRep V.ρ V.ρ x =
      TensorProduct.map (V.ρ a) (V.ρ b) + TensorProduct.map (V.ρ c) (V.ρ d) := by
    change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map V.ρ V.ρ (Coalgebra.comul x)) = _
    rw [h]
    simp only [map_add]
    rfl
  have h2 := LinearMap.congr_fun (𝓡.isRepHom_braidingEquiv V V hV hV x) (v ⊗ₜ[k] w)
  change 𝓡.braiding V V hV hV (tensorRep V.ρ V.ρ x _) = tensorRep V.ρ V.ρ x _ at h2
  rw [e] at h2
  exact h2

end Hopf.RibbonCompletion

namespace QuantumGroup.SlN

variable {k : Type u} [Field k] (m : ℕ) (q : kˣ)

open CartanDatum.simplyConnectedQuantumGroup in
/-- The generators on the basis vectors of the defining representation. -/
theorem definingRep_ρ_apply (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (a : Fin (m + 1)) :
    (∀ i, (definingRep m q hq).ρ (E (CartanDatum.typeA m) k (q ^ (m + 1)) i) (Pi.single a 1) =
        if a = i.succ then Pi.single i.castSucc 1 else 0) ∧
      (∀ i, (definingRep m q hq).ρ (F (CartanDatum.typeA m) k (q ^ (m + 1)) i) (Pi.single a 1) =
        if a = i.castSucc then Pi.single i.succ 1 else 0) ∧
      ∀ x, (definingRep m q hq).ρ (K (CartanDatum.typeA m) k (q ^ (m + 1)) x) (Pi.single a 1) =
        ((q ^ TypeAVector.weightExp a x : kˣ) : k) •
          (Pi.single a 1 : Fin (m + 1) → k) := by
  refine ⟨fun i => ?_, fun i => ?_, fun x => ?_⟩
  all_goals
    change Matrix.toLinAlgEquiv' (definingHom m q hq _) (Pi.single a 1) = _
    unfold definingHom TypeAVector.rep
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
  · rw [E, Uq.lift_E]
    funext j
    simp [TypeAVector.E, Matrix.single_apply, Pi.single_apply, ite_apply]
    split_ifs <;> simp_all
  · rw [F, Uq.lift_F]
    funext j
    simp [TypeAVector.F, Matrix.single_apply, Pi.single_apply, ite_apply]
    split_ifs <;> simp_all
  · rw [K, Uq.lift_K]
    funext j
    simp [TypeAVector.torus, Matrix.diagonal_apply, Pi.single_apply]
    split_ifs <;> simp_all

/-- The basis vector `e_a` has the weight `ε_a`. -/
theorem isWeightVector_single (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (a : Fin (m + 1)) :
    IsWeightVector m q (definingRep m q hq)
      (fun i : Fin m => (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0)
      (Pi.single a 1) := fun x => by
  rw [(definingRep_ρ_apply m q hq a).2.2 x, form, TypeAVector.scaledWeightForm_vectorWeight]
  rfl

variable {m q} {𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))}

/-- The defining representation is in the class of a standard ribbon structure. -/
theorem category_definingRep (h : IsStandard m q 𝓡) (hq : (q ^ (m + 1)) ^ 2 ≠ 1) :
    𝓡.category (definingRep m q hq) := by
  rw [h.1, IsTypeOne, eq_top_iff]
  refine (Pi.basisFun k (Fin (m + 1))).span_eq.ge.trans ?_
  refine Submodule.span_mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨_, by rw [Pi.basisFun_apply]; exact isWeightVector_single m q hq a⟩

/-- The braiding of the defining representation has the standard closed form. -/
theorem braiding_definingRep (h : IsStandard m q 𝓡) (hq : (q ^ (m + 1)) ^ 2 ≠ 1) :
    𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
        (category_definingRep h hq) =
      TypeAVector.vectorBraiding (Pi.basisFun k (Fin (m + 1))) ((q⁻¹ : kˣ) : k)
        ((q ^ (m + 1) : kˣ) : k) := by
  set V := definingRep m q hq
  set R := (CartanDatum.typeA m).weightDatum
  refine TypeAVector.eq_vectorBraiding (Pi.basisFun k (Fin (m + 1))) _ (Units.ne_zero _)
    (fun i => V.ρ (Uq.F k _ R i)) (fun i => V.ρ (Uq.K k _ R (-R.root i))) ?_ ?_ _ ?_ ?_
  · intro i a
    simp only [Pi.basisFun_apply]
    exact (definingRep_ρ_apply m q hq a).2.1 i
  · intro i a
    simp only [Pi.basisFun_apply]
    refine ((definingRep_ρ_apply m q hq a).2.2 _).trans ?_
    congr 1
    rw [map_neg, show TypeAVector.weightExp a (R.root i) = _ from
      TypeAVector.isWeightExp_weightExp.2 a i]
    have hi : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    have e : (q ^ (m + 1) : kˣ) = q ^ ((m : ℤ) + 1) := by rw [← zpow_natCast]; norm_num
    by_cases h₁ : a = i.castSucc
    · subst h₁
      simp only [if_true, if_neg hi, sub_zero, mul_one, zpow_neg, e, Units.val_inv_eq_inv_val]
    · by_cases h₂ : a = i.succ
      · subst h₂
        simp only [if_true, if_neg hi.symm, zero_sub, mul_neg, mul_one, neg_neg, e]
      · simp only [if_neg h₁, if_neg h₂, sub_self, mul_zero, neg_zero, zpow_zero, Units.val_one]
  · intro i x y
    have e : Coalgebra.comul (R := k) (Uq.F k (q ^ (m + 1)) R i) =
        Uq.F k _ R i ⊗ₜ[k] 1 + Uq.K k _ R (-R.root i) ⊗ₜ[k] Uq.F k _ R i :=
      (Uq.comul_F i : _)
    have h2 := 𝓡.braiding_comul_two V (category_definingRep h hq) e x y
    rw [map_one] at h2
    exact h2
  · intro b
    have hl := (h.2.1 V V (category_definingRep h hq) (category_definingRep h hq) (Pi.single 0 1)
      (Pi.single b 1)).1 _ ⟨isWeightVector_single m q hq 0, fun i =>
        ((definingRep_ρ_apply m q hq 0).1 i).trans (if_neg (Fin.succ_ne_zero i).symm)⟩
    simp only [Pi.basisFun_apply]
    refine (congrArg (TensorProduct.comm k V.V V.V) hl).trans ?_
    refine (congrArg (· ⊗ₜ[k] _) ((definingRep_ρ_apply m q hq b).2.2 _)).trans ?_
    refine (TensorProduct.smul_tmul' _ _ _).symm.trans (Eq.trans ?_ (smul_smul _ _ _).symm)
    congr 1
    have hw : TypeAVector.weightExp b
        (fun i : Fin m => (if (0 : Fin (m + 1)) = i.castSucc then 1 else 0) -
          if (0 : Fin (m + 1)) = i.succ then 1 else 0) =
        (if b = 0 then (m : ℤ) + 1 else 0) - 1 := by
      simp only [TypeAVector.weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rcases m with _ | m'
      · simp [Fin.fin_one_eq_zero b]
      rw [Finset.sum_eq_single 0]
      · rw [if_pos (Fin.castSucc_zero).symm, if_neg (Fin.succ_ne_zero _).symm]
        simp only [Fin.val_zero, Nat.le_zero, Fin.val_eq_zero_iff]
        push_cast
        ring
      · intro j _ hj
        rw [if_neg (c := (0 : Fin (m' + 2)) = j.castSucc)
            fun e => hj (Fin.ext (congrArg Fin.val e).symm),
          if_neg (Fin.succ_ne_zero _).symm]
        simp
      · simp
    rw [hw]
    split_ifs with hb
    · rw [← Units.val_mul, mul_comm, sub_eq_add_neg, zpow_add, zpow_neg_one, ← zpow_natCast]
      norm_num
    · simp

/-- The braiding of the defining representation satisfies
`(σ - t^{1-1/N}) (σ + t^{-1-1/N}) = 0`. -/
theorem braiding_hecke (h : IsStandard m q 𝓡) (hq : (q ^ (m + 1)) ^ 2 ≠ 1) :
    (𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
          (category_definingRep h hq) -
        ((q ^ m : kˣ) : k) • (1 : Module.End k _)) *
      (𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
          (category_definingRep h hq) +
        (((q ^ (m + 2))⁻¹ : kˣ) : k) • (1 : Module.End k _)) = 0 := by
  have e1 : ((q ^ m : kˣ) : k) = ((q⁻¹ : kˣ) : k) * ((q ^ (m + 1) : kˣ) : k) := by
    rw [← Units.val_mul, pow_succ', inv_mul_cancel_left]
  have e2 : (((q ^ (m + 2))⁻¹ : kˣ) : k) = ((q⁻¹ : kˣ) : k) * (((q ^ (m + 1) : kˣ) : k))⁻¹ := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, pow_succ q (m + 1), mul_inv_rev]
  rw [braiding_definingRep h hq, e1, e2]
  exact TypeAVector.vectorBraiding_hecke _ _ (Units.ne_zero _)

end QuantumGroup.SlN

end
