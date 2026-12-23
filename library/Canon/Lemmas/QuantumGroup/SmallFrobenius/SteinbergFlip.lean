/-
The exchange of the factors of a tensor product with a representation killing the small quantum
group.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.OrderRelations
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The flip intertwines a type 1 representation with one killing the small quantum group

Let every `ζ_i` be a primitive root of unity of odd order `ℓ`, let `ρ` be a representation of
type 1 of the restricted quantum group and `σ` one that kills the first divided powers.  The
coproduct is not cocommutative, but on `ρ ⊗ σ` only the terms with a multiple of `ℓ` on the side
of `σ` survive, and there the powers of `K_i` act as `1` on both factors.  So the exchange of
the factors is an isomorphism `ρ ⊗ σ → σ ⊗ ρ` of representations.

* `QuantumGroup.RestrictedUq.KillsSmall.isRepHom_comm`: the exchange of the factors is a
  homomorphism of representations from `ρ ⊗ σ` to `σ ⊗ ρ`.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open Finset
open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W} {ℓ : ℕ}

omit [Algebra ℚ k] in
/-- On a representation of type 1, `K_i ^ n` and `K_i ^ (-n)` act as `1` when the order of `ζ_i`
divides `n`. -/
theorem IsTypeOne.map_K_root_pow_of_dvd (hρ : IsTypeOne ρ) (i : I)
    (hprim : IsPrimitiveRoot (ζ ^ C.d i) ℓ) {n : ℕ} (hn : ℓ ∣ n) :
    ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i) ^ n) = 1 ∧
      ρ (K (RootDatum.rootLattice C) k ζ (-(RootDatum.rootLattice C).root i) ^ n) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have h1 : ∀ x : ℤ, ((ζ ^ C.d i) ^ x) ^ (ℓ * m) = 1 := fun x => by
    rw [pow_mul, ← zpow_natCast ((ζ ^ C.d i) ^ x) ℓ, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hprim.pow_eq_one, one_zpow, one_pow]
  constructor <;>
  · refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by rw [hρ]; exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      first
        | rw [K_root_pow_apply_of_mem_weightSpace hv i, ← Units.val_pow_eq_pow_val, h1,
            Units.val_one, one_smul, Module.End.one_apply]
        | rw [K_neg_root_pow_apply_of_mem_weightSpace hv i, ← Units.val_pow_eq_pow_val, inv_pow,
            h1, inv_one, Units.val_one, one_smul, Module.End.one_apply]
    | zero => simp only [map_zero]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]

/-- The exchange of the factors is a homomorphism of representations from `ρ ⊗ σ` to `σ ⊗ ρ`,
for `ρ` of type 1 and `σ` killing the small quantum group. -/
theorem KillsSmall.isRepHom_comm (hσ : KillsSmall σ ℓ) (hρ : IsTypeOne ρ) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ)
      (TensorProduct.comm k V W).toLinearMap := by
  have hpow : ∀ (i : I) {a b : ℕ}, ℓ ∣ a ∨ ℓ ∣ b →
      (((ζ ^ C.d i : kˣ) : k) ^ (a * b) = 1) ∧
        ((((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ (a * b) = 1) := fun i a b h => by
    have hd : ℓ ∣ a * b := h.elim (fun h => h.mul_right b) (fun h => h.mul_left a)
    have h1 : (ζ ^ C.d i) ^ (a * b) = 1 :=
      ((hσ.primitive i).pow_eq_one_iff_dvd _).2 hd
    constructor
    · rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    · rw [← Units.val_pow_eq_pow_val, inv_pow, h1, inv_one, Units.val_one]
  refine Hopf.isRepHom_of_adjoin_eq_top
    (adjoin_generators (RootDatum.rootLattice C) k ζ) ?_
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨μ, rfl⟩)
  · refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      tensorRep_E_tmul, map_sum, map_smul]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hs)
    rw [show r + 1 - 1 - s = r - s by omega, Nat.sub_sub_self hsr, map_pow σ, hσ.map_K, one_pow,
      Module.End.one_apply]
    by_cases hs' : ℓ ∣ s
    · rw [(hρ.map_K_root_pow_of_dvd i (hσ.primitive i) hs').1, Module.End.one_apply,
        (hpow i (Or.inr hs')).2, (hpow i (Or.inl hs')).2]
    · rw [hσ.map_E_of_not_dvd i hs', LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero,
        TensorProduct.zero_tmul, smul_zero]
  · refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      tensorRep_F_tmul, map_sum, map_smul]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hs)
    rw [show r + 1 - 1 - s = r - s by omega, Nat.sub_sub_self hsr, map_pow σ, hσ.map_K, one_pow,
      Module.End.one_apply]
    by_cases hs' : ℓ ∣ s
    · rw [(hρ.map_K_root_pow_of_dvd i (hσ.primitive i) hs').2, Module.End.one_apply,
        (hpow i (Or.inr hs')).1, (hpow i (Or.inl hs')).1]
    · rw [hσ.map_F_of_not_dvd i hs', LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero,
        TensorProduct.zero_tmul, smul_zero]
  · refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      Hopf.tensorRep_of_isGroupLikeElem _ _
        (isGroupLikeElem_K (RootDatum.rootLattice C) k ζ μ), TensorProduct.map_tmul]

end QuantumGroup.RestrictedUq

end
