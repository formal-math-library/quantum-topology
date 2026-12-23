/-
The vector module of type A as a tilting module, and its braiding.
-/
import Canon.Lemmas.QuantumGroup.TypeAVector.Braiding
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.Tilting.LowRank.Alcove
import Canon.Lemmas.Tilting.Modular.Transparent
import Canon.Lemmas.Tilting.TypeA.VectorRepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The vector module of `𝔰𝔩_(n+1)` as a tilting module

Let `C` be the Cartan datum of type `A_n`, `n ≥ 1`, `s` a complex unit, `q = s ^ (n+1)` and let
the first fundamental weight lie in the Weyl alcove at the order of `q ^ 2`.

* `Tilting.typeAWeight_single_mem_alcove`: it does when that order is at least `n + 2`.
* `Tilting.exists_vectorModule`: the Weyl module of this weight is an indecomposable tilting
  module with a basis on which the generators act as in the vector representation and on which
  the braiding of the R-matrix is `TypeAVector.vectorBraiding` with `u = s⁻¹`.
-/

open CategoryTheory TensorProduct

namespace QuantumGroup.TypeAVector

variable {n : ℕ}

/-- The first fundamental weight has the pairing `(n + 1) [b = 0] - 1` with `ε_b`. -/
theorem scaledWeightForm_typeAWeight_single (a b : Fin (n + 1)) :
    (CartanDatum.typeA n).scaledWeightForm (CartanDatum.typeAWeight n (Pi.single a 1))
        (CartanDatum.typeAWeight n (Pi.single b 1)) =
      (if a = b then (n : ℤ) + 1 else 0) - 1 := by
  rw [CartanDatum.scaledWeightForm_typeAWeight]
  rcases eq_or_ne a b with rfl | h
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, h, h.symm]

end QuantumGroup.TypeAVector

namespace Tilting

open QuantumGroup

variable {n : ℕ}

/-- The first fundamental weight lies in the alcove at every `ℓ ≥ n + 2`. -/
theorem typeAWeight_single_mem_alcove (hn : 1 ≤ n) {ℓ : ℕ} (hℓ : n + 2 ≤ ℓ) :
    CartanDatum.typeAWeight n (Pi.single 0 1) ∈ (CartanDatum.typeA n).alcove ℓ := by
  rw [CartanDatum.mem_alcove_typeA hn]
  have h : ∀ i : Fin n, CartanDatum.typeAWeight n (Pi.single 0 1) i =
      if i = ⟨0, hn⟩ then 1 else 0 := by
    intro i
    simp [Pi.single_apply, Fin.ext_iff]
  refine ⟨fun i => ?_, ?_⟩
  · rw [h]
    split_ifs <;> norm_num
  · rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq' Finset.univ]
    simp
    omega

variable (n) (s : ℂˣ)

/-- **The vector module.**  If the first fundamental weight of type `A_n` lies in the Weyl
alcove, there is an indecomposable tilting module of this highest weight with a basis
`e_0, …, e_n` of weights `ε_a` on which `E i` and `F i` shift by one, and on which the braiding
of the R-matrix is the braiding of the vector representation with `u = s⁻¹`. -/
theorem exists_vectorModule (hn : 1 ≤ n)
    (hx : CartanDatum.typeAWeight n (Pi.single 0 1) ∈
      (CartanDatum.typeA n).alcove (orderOf ((s ^ (CartanDatum.typeA n).index) ^ 2))) :
    ∃ T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ
        (s ^ (CartanDatum.typeA n).index)),
      IsIndecomposableTilting (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index)
          (CartanDatum.typeAWeight n (Pi.single 0 1)) T ∧
        ∃ e : Module.Basis (Fin (n + 1)) ℂ T.V,
          (∀ i a, T.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ
              (s ^ (CartanDatum.typeA n).index) i 1) (e a) =
            if a = i.succ then e i.castSucc else 0) ∧
          (∀ i a, T.ρ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ
              (s ^ (CartanDatum.typeA n).index) i 1) (e a) =
            if a = i.castSucc then e i.succ else 0) ∧
          (∀ a, e a ∈ RestrictedUq.weightSpace T.ρ
            (CartanDatum.typeAWeight n (Pi.single a 1))) ∧
          (∀ w, (CartanDatum.typeA n).IsLongestWord w →
            RestrictedUq.braiding (CartanDatum.typeA n) s T.ρ T.ρ w =
              TypeAVector.vectorBraiding e ((s⁻¹ : ℂˣ) : ℂ)
                ((s ^ (CartanDatum.typeA n).index : ℂˣ) : ℂ)) := by
  set C := CartanDatum.typeA n with hCdef
  set x := CartanDatum.typeAWeight n (Pi.single 0 1) with hxdef
  set ρ := TypeAVector.restrictedAction n ℂ (s ^ C.index) with hρdef
  have hC : C.IsSimple := CartanDatum.isSimple_typeA hn
  have hd : C.IsDominant x := C.isDominant_of_mem_alcove hx
  have hsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx
  have hT := isIndecomposableTilting_weylObj C s hC.1 hd hsimple
  -- the homomorphism from the Weyl module onto the column vectors
  have hv0 : (Pi.single 0 1 : Fin (n + 1) → ℂ) ≠ 0 := fun h => by
    simpa using congrFun h 0
  obtain ⟨-, f, hf, hfv⟩ := isDominant_and_exists_isRepHom_weylModule C (s ^ C.index) hC.1
    (ρ := ρ) (TypeAVector.single_mem_weightSpace ℂ (s ^ C.index) 0) hv0 (fun i r hr => by
      rcases r with _ | _ | r
      · exact absurd rfl hr
      · exact (TypeAVector.restrictedAction_E_single ℂ (s ^ C.index) i 0).trans
          (if_neg (Fin.succ_ne_zero i).symm)
      · exact DFunLike.congr_fun (TypeAVector.restrictedAction_E_eq_zero ℂ (s ^ C.index) i r) _)
  have hsurj : Function.Surjective f := by
    have hmem : ∀ a : Fin (n + 1), (Pi.single a 1 : Fin (n + 1) → ℂ) ∈ LinearMap.range f := by
      intro a
      induction a using Fin.induction with
      | zero => exact ⟨_, hfv⟩
      | succ i ih =>
        obtain ⟨v, hv⟩ := ih
        refine ⟨WeylModule.action C ℂ (s ^ C.index) x
          (RestrictedUq.F (RootDatum.rootLattice C) ℂ (s ^ C.index) i 1) v, ?_⟩
        rw [hf.apply, hv]
        exact (TypeAVector.restrictedAction_F_single ℂ (s ^ C.index) i _).trans (if_pos rfl)
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ (Fin (n + 1))).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [Pi.basisFun_apply]
    exact hmem a
  have hinj : Function.Injective f := by
    let N : Submodule (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))
        (WeylModule C ℂ (s ^ C.index) x) :=
      { carrier := {w | f w = 0}
        add_mem' := fun {a b} ha hb => by
          change f (a + b) = 0
          rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero f
        smul_mem' := fun a w hw => by
          change f (WeylModule.action C ℂ (s ^ C.index) x a w) = 0
          rw [hf.apply, hw, map_zero] }
    rcases hsimple N with hN | hN
    · exact (injective_iff_map_eq_zero f).2 fun w hw =>
        (Submodule.mem_bot _).1 (hN ▸ (show w ∈ N from hw))
    · have h : WeylModule.highestWeightVector C ℂ (s ^ C.index) x ∈ N := hN ▸ Submodule.mem_top
      exact absurd (hfv ▸ h) hv0
  set T := weylObj C s hC.1 hd with hTdef
  set g : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] T.V :=
    (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.trans (weylObjEquiv C s hC.1 hd) with hgdef
  have hg : Hopf.IsRepHom ρ T.ρ g.toLinearMap := by
    intro a
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    have h1 : ∀ w, g (f w) = weylObjEquiv C s hC.1 hd w := fun w => by
      rw [hgdef, LinearEquiv.trans_apply]
      congr 1
      exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm_apply_apply w
    change g (ρ a (f w)) = T.ρ a (g (f w))
    rw [← hf.apply, h1, h1]
    exact (isRepHom_weylObjEquiv C s hC.1 hd).apply a w
  set e := (Pi.basisFun ℂ (Fin (n + 1))).map g with hedef
  have hsum : ∀ a, e a = g (Pi.single a 1) := fun a => by simp [hedef]
  have hE : ∀ i a, T.ρ (RestrictedUq.E (RootDatum.rootLattice C) ℂ (s ^ C.index) i 1) (e a) =
      if a = i.succ then e i.castSucc else 0 := fun i a => by
    rw [hsum, ← LinearEquiv.coe_coe, ← hg.apply, TypeAVector.restrictedAction_E_single]
    split_ifs <;> simp [hsum]
  have hF : ∀ i a, T.ρ (RestrictedUq.F (RootDatum.rootLattice C) ℂ (s ^ C.index) i 1) (e a) =
      if a = i.castSucc then e i.succ else 0 := fun i a => by
    rw [hsum, ← LinearEquiv.coe_coe, ← hg.apply, TypeAVector.restrictedAction_F_single]
    split_ifs <;> simp [hsum]
  have hwt : ∀ a, e a ∈ RestrictedUq.weightSpace T.ρ
      (CartanDatum.typeAWeight n (Pi.single a 1)) := fun a => by
    rw [hsum]
    exact RestrictedUq.map_weightSpace_le hg _
      ⟨_, TypeAVector.single_mem_weightSpace ℂ (s ^ C.index) a, rfl⟩
  refine ⟨T, hT, e, hE, hF, hwt, fun w hw => ?_⟩
  -- the braiding
  have hTt := hT.1.1
  have hmax : ∀ y : Fin n → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := fun y hy hyx =>
    (hC.1.eq_of_sub_mem_closure (hT.2.2.2 y hy) hyx).symm
  refine TypeAVector.eq_vectorBraiding e _ (Units.ne_zero _)
    (fun i => T.ρ (RestrictedUq.F (RootDatum.rootLattice C) ℂ (s ^ C.index) i 1))
    (fun i => T.ρ (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index)
      (-(RootDatum.rootLattice C).root i))) hF ?_ _ ?_ ?_
  · intro i a
    rw [RestrictedUq.K_neg_root_apply_of_mem_weightSpace (hwt a) i,
      show C.d i = 1 from rfl, pow_one, CartanDatum.typeAWeight_apply]
    congr 1
    have hi : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    by_cases h₁ : a = i.castSucc
    · subst h₁
      simp [hi.symm]
    · by_cases h₂ : a = i.succ
      · subst h₂
        simp [hi, hi.symm]
      · simp [Ne.symm h₁, Ne.symm h₂, h₁, h₂]
  · intro i u v
    have h := (RestrictedUq.isRepHom_braiding C s hTt hTt hw).apply
      (RestrictedUq.F (RootDatum.rootLattice C) ℂ (s ^ C.index) i 1) (u ⊗ₜ[ℂ] v)
    rw [RestrictedUq.tensorRep_F_one_tmul] at h
    refine h.trans ?_
    rw [← LinearMap.add_apply]
    refine congrArg (fun φ : Module.End ℂ (T.V ⊗[ℂ] T.V) => φ _) ?_
    refine TensorProduct.ext' fun p r => ?_
    simp [RestrictedUq.tensorRep_F_one_tmul]
  · intro b
    have h := RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC.1 hTt hTt
      hw.1 (fun r t _ _ hu' => RestrictedUq.braidConjugate_E_apply_mem_weightSpace w r t hu')
      (hwt 0) (hwt b)
    rw [higherPart_eq_bot_of_maximal hC.1 T.V hmax, Submodule.mem_bot, sub_eq_zero] at h
    rw [RestrictedUq.braiding, LinearMap.comp_apply,
      RestrictedUq.rMatrix_eq_rMatrixAlong s T.ρ T.ρ hw, h, map_smul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, smul_smul]
    congr 1
    rw [TypeAVector.scaledWeightForm_typeAWeight_single, CartanDatum.index_typeA]
    rcases eq_or_ne b 0 with rfl | hb
    · rw [if_pos rfl, if_pos rfl, ← Units.val_mul, sub_eq_add_neg, zpow_add, zpow_neg_one,
        mul_comm]
    · rw [if_neg hb.symm, if_neg hb, mul_one, zero_sub, zpow_neg_one]

end Tilting
