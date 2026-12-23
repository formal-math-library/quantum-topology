/-
The tensor product of a restricted simple representation with one killing the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergSmall
import Canon.Lemmas.QuantumGroup.SmallFrobenius.OrderRelations
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The irreducible tensor product

Let `ρ` be an irreducible representation of the restricted quantum group with restricted highest
weight `x` and `σ` an irreducible one that kills the first divided powers, with a vector `w`
killed by the `E_i^(ℓ)` on which `[K_i; 0 choose ℓ]` is `a i`.

* `QuantumGroup.RestrictedUq.KillsSmall.mem_weightSpace_of_eigen`: `w` has weight `ℓ a`.
* `QuantumGroup.RestrictedUq.isIrreducibleRep_tensorRep`: `ρ ⊗ σ` is irreducible.
* `QuantumGroup.RestrictedUq.tmul_highest`: `v ⊗ w` is a highest vector of weight `x + ℓ a`.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open scoped TensorProduct
open Finset

section Eigen

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {W : Type*} [AddCommGroup W] [Module k W]
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W} {ℓ : ℕ} {w : W}

/-- An irreducible representation with a weight vector is of type 1. -/
theorem IsTypeOne.of_irreducible (hirr : Hopf.IsIrreducibleRep σ) {x : I → ℤ}
    (hw : w ∈ weightSpace σ x) (hw0 : w ≠ 0) : IsTypeOne σ := by
  refine (hirr.2 (⨆ y, weightSpace σ y) fun a u hu => ?_).resolve_left fun h => hw0 <| by
    rw [← Submodule.mem_bot k, ← h]
    exact Submodule.mem_iSup_of_mem x hw
  refine map_mem_of_generators _ k ζ σ _ (fun i n u hu => ?_) (fun i n u hu => ?_)
    (fun μ u hu => ?_) a hu
  · refine Submodule.iSup_induction _ (motive := fun u => σ _ u ∈ _) hu
      (fun y u hu => Submodule.mem_iSup_of_mem _ (E_apply_mem_weightSpace_add hu i n)) ?_ ?_
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · refine Submodule.iSup_induction _ (motive := fun u => σ _ u ∈ _) hu
      (fun y u hu => Submodule.mem_iSup_of_mem _ (F_apply_mem_weightSpace_sub hu i n)) ?_ ?_
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · refine Submodule.iSup_induction _ (motive := fun u => σ _ u ∈ _) hu (fun y u hu => ?_) ?_ ?_
    · rw [K_apply_of_mem_weightSpace hu]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem y hu)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

variable [CharZero k] (hσ : KillsSmall σ ℓ)
include hσ

/-- The binomial elements on a vector on which `[K_i; 0 choose ℓ]` is the integer `a`. -/
theorem KillsSmall.kBinomial_apply_of_eigen {i : I} {a : ℤ}
    (h : σ (kBinomial (RootDatum.rootLattice C) k ζ i 0 ℓ) w = (a : k) • w) (t : ℕ) :
    σ (kBinomial (RootDatum.rootLattice C) k ζ i 0 t) w =
      qBinomialInt (ζ ^ C.d i) ((ℓ : ℤ) * a) t • w := by
  have hl := hσ.one_lt
  have hv := hσ.primitive i
  have hM : (((ζ ^ C.d i) ^ ((ℓ : ℤ) * a) : kˣ) : k) = 1 := by
    rw [zpow_mul, zpow_natCast, hv.pow_eq_one, one_zpow, Units.val_one]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases lt_trichotomy t ℓ with ht | rfl | ht
    · by_cases h0 : t = 0
      · subst h0
        rw [kBinomial_zero, map_one, Module.End.one_apply, qBinomialInt_zero_right, one_smul]
      · rw [hσ.map_kBinomial_lt i h0 ht, LinearMap.zero_apply,
          qBinomialInt_mul_order hv hl hσ.odd _ (Nat.pos_of_ne_zero h0) ht, zero_smul]
    · rw [h, qBinomialInt_mul_order_self hv hl hσ.odd]
    · obtain ⟨b, rfl⟩ : ∃ b, t = ℓ + b := ⟨t - ℓ, by omega⟩
      have hshift : σ (kBinomial (RootDatum.rootLattice C) k ζ i (0 - (ℓ : ℤ)) b) w =
          qBinomialInt (ζ ^ C.d i) ((ℓ : ℤ) * a - ℓ) b • w := by
        rw [kBinomial_eq_sum, map_sum, LinearMap.sum_apply, zero_sub, sub_eq_add_neg,
          qBinomialInt_add, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
          ih (b - j) (by omega), map_pow, hσ.map_K, one_pow, Module.End.one_apply, smul_smul, hM]
        congr 1
        ring
      have hc : qBinomial (ζ ^ C.d i) (ℓ + b) ℓ ≠ 0 := by
        rw [← Nat.div_add_mod (ℓ + b) ℓ, qBinomial_mul_order_add hv hl hσ.odd _
          (Nat.mod_lt _ (by omega)), Nat.cast_ne_zero]
        exact Nat.ne_of_gt (Nat.div_pos (by omega) (by omega))
      have h' := congrArg (fun u => σ u w)
        (kBinomial_mul_kBinomial (RootDatum.rootLattice C) k ζ i 0 ℓ b)
      simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply, hshift] at h'
      rw [h, smul_smul, mul_comm, ← qBinomialInt_mul_order_self hv hl hσ.odd a,
        ← qBinomial_mul_qBinomialInt, ← smul_smul] at h'
      exact (smul_right_injective W hc h'.symm)

/-- A joint eigenvector of the `[K_i; 0 choose ℓ]` with integer eigenvalues `a` has weight
`ℓ a`. -/
theorem KillsSmall.mem_weightSpace_of_eigen {a : I → ℤ}
    (h : ∀ i, σ (kBinomial (RootDatum.rootLattice C) k ζ i 0 ℓ) w = (a i : k) • w) :
    w ∈ weightSpace σ ((ℓ : ℤ) • a) := fun i => by
  refine ⟨?_, fun t => hσ.kBinomial_apply_of_eigen (h i) t⟩
  rw [hσ.map_K, Module.End.one_apply, Pi.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast,
    (hσ.primitive i).pow_eq_one, one_zpow, Units.val_one, one_smul]

omit [CharZero k] in
/-- A vector killed by `E_i^(ℓ)` is killed by every `E_i^(r)`, `r ≠ 0`. -/
theorem KillsSmall.E_apply_eq_zero [CharZero k] {i : I}
    (h : σ (E (RootDatum.rootLattice C) k ζ i ℓ) w = 0) (r : ℕ) (hr : r ≠ 0) :
    σ (E (RootDatum.rootLattice C) k ζ i r) w = 0 := by
  by_cases hd : ℓ ∣ r
  · obtain ⟨m, rfl⟩ := hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul hr)
    rw [hσ.map_E_mul, LinearMap.smul_apply, pow_succ, Module.End.mul_apply, h, map_zero,
      smul_zero]
  · rw [hσ.map_E_of_not_dvd i hd, LinearMap.zero_apply]

end Eigen

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
  {x a : I → ℤ} {v : V} {w : W} {ℓ : ℕ}

variable (hv : v ∈ weightSpace ρ x) (hv0 : v ≠ 0)
  (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) k ζ i r) v = 0)
  (hσ : KillsSmall σ ℓ) (hw0 : w ≠ 0)
  (hwE : ∀ i, σ (E (RootDatum.rootLattice C) k ζ i ℓ) w = 0)
  (hwh : ∀ i, σ (kBinomial (RootDatum.rootLattice C) k ζ i 0 ℓ) w = (a i : k) • w)

omit [Fintype I] in
include hE in
/-- The raising operators act on `v ⊗ W` through the second factor. -/
theorem tensorRep_E_tmul_of_highest (i : I) (r : ℕ) (u : W) :
    Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ i r) (v ⊗ₜ[k] u) =
      v ⊗ₜ[k] σ (E (RootDatum.rootLattice C) k ζ i r) u := by
  rw [tensorRep_E_tmul, Finset.sum_eq_single 0]
  · simp [E_zero]
  · intro s _ hs
    rw [hE i s hs, TensorProduct.zero_tmul, smul_zero]
  · exact fun h => absurd (mem_range.2 (Nat.succ_pos r)) h

omit [Fintype I] in
include hv hv0 hE hσ hw0 hwE hwh in
/-- The tensor of the two highest vectors is a highest vector, of weight `x + ℓ a`. -/
theorem tmul_highest :
    v ⊗ₜ[k] w ∈ weightSpace (Hopf.tensorRep ρ σ) (x + (ℓ : ℤ) • a) ∧ v ⊗ₜ[k] w ≠ 0 ∧
      ∀ i (r : ℕ), r ≠ 0 →
        Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ i r) (v ⊗ₜ[k] w) = 0 := by
  have : CharZero k := Algebra.charZero_of_charZero ℚ k
  exact ⟨tmul_mem_weightSpace hv (hσ.mem_weightSpace_of_eigen hwh),
    TensorCat.tmul_ne_zero_of_ne_zero hv0 hw0, fun i r hr => by
      rw [tensorRep_E_tmul_of_highest hE, hσ.E_apply_eq_zero (hwE i) r hr,
        TensorProduct.tmul_zero]⟩

variable (hC : C.IsFiniteType) [Module.Finite k V] [Module.Finite k W]
  (hirr : Hopf.IsIrreducibleRep ρ) (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ)
  (hx : ∀ i, x i < ℓ) (hσirr : Hopf.IsIrreducibleRep σ)
include hv hv0 hE hσ hw0 hwE hwh hC hirr hS hx hσirr

/-- The tensor product of an irreducible representation of restricted highest weight with an
irreducible one that kills the first divided powers is irreducible. -/
theorem isIrreducibleRep_tensorRep : Hopf.IsIrreducibleRep (Hopf.tensorRep ρ σ) := by
  classical
  have : CharZero k := Algebra.charZero_of_charZero ℚ k
  have hl := hσ.one_lt
  obtain ⟨-, hne, -⟩ := tmul_highest hv hv0 hE hσ hw0 hwE hwh
  refine ⟨⟨⟨v ⊗ₜ[k] w, 0, hne⟩⟩, fun S hS' => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  let τ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S :=
    { toFun := fun a => (Hopf.tensorRep ρ σ a).restrict fun z hz => hS' a z hz
      map_one' := LinearMap.ext fun z => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun z => Subtype.ext (by simp)
      map_zero' := LinearMap.ext fun z => Subtype.ext (by simp)
      map_add' := fun a b => LinearMap.ext fun z => Subtype.ext (by simp)
      commutes' := fun c => LinearMap.ext fun z =>
        Subtype.ext (by simp [Module.algebraMap_end_apply]) }
  have hsub : Hopf.IsRepHom τ (Hopf.tensorRep ρ σ) S.subtype := fun a => rfl
  have hτ : IsTypeOne τ := IsTypeOne.of_injective hsub S.injective_subtype (isTypeOne_tensorRep
    (IsTypeOne.of_irreducible hirr hv hv0)
    (IsTypeOne.of_irreducible hσirr (hσ.mem_weightSpace_of_eigen hwh) hw0))
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hbot
  obtain ⟨y, hy, hmax⟩ := Tilting.exists_maximal_weight_of_isFiniteType C ζ hC hτ
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hy
  -- a vector of a maximal weight of `S` is killed by the `E_i`
  have hzE : ∀ i, Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ i 1) (z : V ⊗[k] W) = 0 := by
    intro i
    have hm := E_apply_mem_weightSpace_add hz i 1
    have : τ (E (RootDatum.rootLattice C) k ζ i 1) z = 0 := by
      by_contra hne'
      have hy' := hmax _ ((Submodule.ne_bot_iff _).2 ⟨_, hm, hne'⟩) (by
        have hsub' : (fun l => y l + C.cartan l i * ((1 : ℕ) : ℤ)) - y = C.simpleRoot i := by
          funext l
          simp only [Pi.sub_apply, CartanDatum.simpleRoot, Nat.cast_one, mul_one]
          ring
        rw [hsub']
        exact AddSubmonoid.subset_closure (Set.mem_range_self i))
      have := congrFun hy' i
      simp only [C.cartan_diag] at this
      omega
    exact congrArg Subtype.val this
  have hE1 : ∀ i, Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ i 1) =
      LinearMap.rTensor W (ρ (E (RootDatum.rootLattice C) k ζ i 1)) := by
    intro i
    refine TensorProduct.ext' fun p q => ?_
    rw [tensorRep_E_tmul, LinearMap.rTensor_tmul, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hσ.map_E_one, hσ.map_K, E_zero]
  -- so it is a tensor with the highest vector of `ρ`
  let B := Module.Free.chooseBasis k W
  let e := TensorProduct.equivFinsuppOfBasisRight (M := V) B
  have hcoord : ∀ (f : Module.End k V) (t : V ⊗[k] W) j,
      e (LinearMap.rTensor W f t) j = f (e t j) := by
    intro f t j
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [e]
    | add p q hp hq => simp [hp, hq]
  have hcoe : ∀ j, e (z : V ⊗[k] W) j ∈ Submodule.span k {v} := fun j =>
    mem_span_of_E_one_apply_eq_zero hC hirr hv hv0 hE hl hσ.odd hσ.primitive hS hx fun i => by
      rw [← hcoord, ← hE1, hzE i]
      simp
  choose c hc using fun j => Submodule.mem_span_singleton.1 (hcoe j)
  obtain ⟨m, hm⟩ : ∃ m : W, v ⊗ₜ[k] m = (z : V ⊗[k] W) := by
    refine ⟨∑ j ∈ (e (z : V ⊗[k] W)).support, c j • B j, ?_⟩
    conv_rhs => rw [← e.symm_apply_apply (z : V ⊗[k] W)]
    rw [TensorProduct.tmul_sum, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hc]
  -- `v ⊗ W` lies in `S`
  have hvW : ∀ u : W, v ⊗ₜ[k] u ∈ S := by
    let M : Submodule k W := S.comap (TensorProduct.mk k V W v)
    have hM : M = ⊤ := by
      refine (hσirr.2 M fun b u hu => ?_).resolve_left fun h => ?_
      · refine map_mem_of_generators _ k ζ σ M (fun i n u hu => ?_) (fun i n u hu => ?_)
          (fun μ u hu => by rwa [hσ.map_K]) b hu
        · have h := hS' (E (RootDatum.rootLattice C) k ζ i n) _ hu
          rwa [TensorProduct.mk_apply, tensorRep_E_tmul_of_highest hE] at h
        · by_cases hd : ℓ ∣ n
          swap
          · rw [hσ.map_F_of_not_dvd i hd, LinearMap.zero_apply]
            exact M.zero_mem
          have h := hS' (F (RootDatum.rootLattice C) k ζ i n) _ hu
          rw [TensorProduct.mk_apply, tensorRep_F_tmul, Finset.sum_eq_single 0] at h
          · rw [Nat.zero_mul, pow_zero, one_smul, F_zero, map_one, Module.End.one_apply,
              Nat.sub_zero] at h
            obtain ⟨q, rfl⟩ := hd
            have hKv : ρ (K (RootDatum.rootLattice C) k ζ
                (-(RootDatum.rootLattice C).root i) ^ (ℓ * q)) v = v := by
              have hK1 : ∀ r : ℕ, ρ (K (RootDatum.rootLattice C) k ζ
                  (-(RootDatum.rootLattice C).root i) ^ r) v =
                    (((((ζ ^ C.d i) ^ x i)⁻¹ : kˣ) : k) ^ r) • v := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr =>
                  rw [pow_succ, map_mul, Module.End.mul_apply,
                    K_neg_root_apply_of_mem_weightSpace hv, map_smul, ihr, smul_smul, pow_succ,
                    mul_comm]
              have hxl : ((ζ ^ C.d i) ^ x i) ^ ℓ = 1 := by
                rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                  (hσ.primitive i).pow_eq_one, one_zpow]
              rw [hK1, pow_mul, ← Units.val_pow_eq_pow_val, inv_pow, hxl, inv_one, Units.val_one,
                one_pow, one_smul]
            rwa [hKv] at h
          · intro s hs hs0
            rw [Finset.mem_range] at hs
            by_cases hds : ℓ ∣ s
            · have hKv := K_apply_of_mem_weightSpace hv (-(RootDatum.rootLattice C).root i)
              have hsx : x i < (s : ℤ) :=
                lt_of_lt_of_le (hx i) (Int.ofNat_le.2 (Nat.le_of_dvd (by omega) hds))
              have hKs : ∃ c : k, ρ (K (RootDatum.rootLattice C) k ζ
                  (-(RootDatum.rootLattice C).root i) ^ (n - s)) v = c • v := by
                generalize n - s = r
                induction r with
                | zero => exact ⟨1, by simp⟩
                | succ r ihr =>
                  obtain ⟨c, hc⟩ := ihr
                  exact ⟨_, by rw [pow_succ, map_mul, Module.End.mul_apply, hKv, map_smul, hc,
                    smul_smul]⟩
              obtain ⟨c, hc⟩ := hKs
              rw [hc, map_smul, F_apply_eq_zero_of_lt_of_highest hv hE i hsx, smul_zero,
                TensorProduct.zero_tmul, smul_zero]
            · rw [hσ.map_F_of_not_dvd i (fun h => hds ((Nat.dvd_sub_iff_right (by omega) hd).1 h)),
                LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]
          · exact fun h' => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h'
      · have hmem : m ∈ M := by
          change v ⊗ₜ[k] m ∈ S
          rw [hm]
          exact z.2
        rw [h, Submodule.mem_bot] at hmem
        exact hz0 (Subtype.ext (by rw [← hm, hmem, TensorProduct.tmul_zero]; rfl))
    exact fun u => (hM ▸ Submodule.mem_top : u ∈ M)
  -- hence so does everything
  let Sv : Submodule k V := ⨅ u : W, S.comap ((TensorProduct.mk k V W).flip u)
  have hmem : ∀ p, p ∈ Sv ↔ ∀ u : W, p ⊗ₜ[k] u ∈ S := fun p => by simp [Sv, Submodule.mem_iInf]
  have hSv : Sv = ⊤ := by
    refine eq_top_of_F_one_mem_of_restricted hC hirr hv hv0 hE hσ.odd hσ.primitive hS hx Sv
      ((hmem v).2 hvW) fun i p hp => (hmem _).2 fun u => ?_
    have h := hS' (F (RootDatum.rootLattice C) k ζ i 1) _ ((hmem p).1 hp u)
    rw [tensorRep_F_tmul, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [hσ.map_F_one, F_zero] using h
  refine eq_top_iff.2 fun t ht => ?_
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul p q => exact (hmem p).1 (hSv ▸ Submodule.mem_top) q
  | add p q hp hq => exact S.add_mem hp hq

end QuantumGroup.RestrictedUq

end
