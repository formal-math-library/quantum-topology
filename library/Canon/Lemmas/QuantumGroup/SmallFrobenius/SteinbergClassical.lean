/-
Simple representations of highest weight a multiple of the order of the root of unity.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergSimple
import Canon.Lemmas.QuantumGroup.SmallFrobenius.KilledStable
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted

/-!
# The simple representation of highest weight `ℓ x`

Let every `ζ_i` be a primitive root of unity of odd order `ℓ`.  On an irreducible
finite-dimensional representation with a highest vector of weight `ℓ x` the vector is fixed by
the `E_i`, `F_i`, `K_μ`, so these act trivially and the representation is one of the Lie
algebra.

* `QuantumGroup.RestrictedUq.killsSmall_of_irreducible`: that representation kills the first
  divided powers.
* `QuantumGroup.RestrictedUq.exists_killsSmall_irreducible`: for every dominant `x` there is
  such a representation, `[K_i; 0 choose ℓ]` being `x i` on the highest vector.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {x : I → ℤ} {v : V} {ℓ : ℕ}

variable (hC : C.IsFiniteType) (hl : 1 < ℓ) (hodd : Odd ℓ)
  (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ) (hζ : ζ ^ ℓ = 1)
  (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ)
include hC hl hodd hprim hζ hS

/-- An irreducible finite-dimensional representation with a highest vector of weight `ℓ x` kills
the first divided powers. -/
theorem killsSmall_of_irreducible [Module.Finite k V] (hirr : Hopf.IsIrreducibleRep ρ)
    (hv : v ∈ weightSpace ρ ((ℓ : ℤ) • x)) (hv0 : v ≠ 0)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) k ζ i r) v = 0) :
    KillsSmall ρ ℓ := by
  have : CharZero k := Algebra.charZero_of_charZero ℚ k
  have hK : ∀ μ, ρ (K (RootDatum.rootLattice C) k ζ μ) v = v := fun μ => by
    have hw : C.weight ((ℓ : ℤ) • x) = (ℓ : ℤ) • C.weight x :=
      (AddMonoidHom.mk' C.weight C.weight_add).map_zsmul (ℓ : ℤ) x
    rw [K_apply_of_mem_weightSpace hv, hw, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul,
      zpow_natCast, hζ, one_zpow, Units.val_one, one_smul]
  have hF : ∀ i, ρ (F (RootDatum.rootLattice C) k ζ i 1) v = 0 := by
    intro i
    by_contra hne
    have hhigh : ∀ j (r : ℕ), r ≠ 0 →
        ρ (E (RootDatum.rootLattice C) k ζ j r) (ρ (F (RootDatum.rootLattice C) k ζ i 1) v) =
          0 := by
      intro j r hr
      rw [← Module.End.mul_apply, ← map_mul]
      by_cases hji : j = i
      · subst hji
        rw [E_mul_F, min_eq_right (Nat.one_le_iff_ne_zero.2 hr), Finset.sum_range_succ,
          Finset.sum_range_one, map_add, LinearMap.add_apply]
        simp only [Nat.sub_zero, Nat.sub_self, kBinomial_zero, mul_one, F_zero, one_mul, map_mul,
          Module.End.mul_apply, hE j r hr, map_zero, zero_add]
        by_cases hr1 : r = 1
        · subst hr1
          rw [Nat.sub_self, E_zero, map_one, Module.End.one_apply,
            kBinomial_apply_of_mem_weightSpace hv]
          simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one]
          rw [show (ℓ : ℤ) * x j + (2 * 1 - 1 - 1) = (ℓ : ℤ) * x j by ring,
            qBinomialInt_mul_order (hprim j) hl hodd (x j) one_pos hl, zero_smul]
        · rw [hE j (r - 1) (by omega), map_zero]
      · rw [(commute_E_F _ k ζ hji r 1).eq, map_mul, Module.End.mul_apply, hE j r hr, map_zero]
    have h := congrFun (eq_of_highest_of_irreducible hC hirr hv hv0 hE
      (F_apply_mem_weightSpace_sub hv i 1) hne hhigh) i
    simp [C.cartan_diag] at h
  have hfix : v ∈ fixedVectors ρ :=
    (mem_fixedVectors ρ).2 ⟨fun i => hE i 1 one_ne_zero, hF, hK⟩
  have htop : fixedVectors ρ = ⊤ :=
    (hirr.2 _ fun a w hw => apply_mem_fixedVectors hl hodd hprim hζ hS a hw).resolve_left
      fun h => hv0 ((Submodule.mem_bot k).1 (h ▸ hfix))
  have hall : ∀ w : V, _ := fun w => (mem_fixedVectors ρ).1 (htop ▸ Submodule.mem_top (x := w))
  exact ⟨hl, hodd, hprim, fun i => LinearMap.ext fun w => (hall w).1 i,
    fun i => LinearMap.ext fun w => (hall w).2.1 i, fun μ => LinearMap.ext fun w => (hall w).2.2 μ⟩

/-- For every dominant weight `x` there is an irreducible finite-dimensional representation that
kills the first divided powers and has a vector killed by all `E_i^(ℓ)` on which every
`[K_i; 0 choose ℓ]` is `x i`. -/
theorem exists_killsSmall_irreducible (hx : C.IsDominant x) :
    ∃ (m : ℕ) (φ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Fin m → k))
      (w : Fin m → k), Hopf.IsIrreducibleRep φ ∧ KillsSmall φ ℓ ∧ w ≠ 0 ∧
        (∀ i, φ (E (RootDatum.rootLattice C) k ζ i ℓ) w = 0) ∧
        ∀ i, φ (kBinomial (RootDatum.rootLattice C) k ζ i 0 ℓ) w = (x i : k) • w := by
  have hlx : C.IsDominant ((ℓ : ℤ) • x) := fun i => by
    simpa [smul_eq_mul] using mul_nonneg (Int.natCast_nonneg ℓ) (hx i)
  obtain ⟨m, φ, w, hirr, -, hw0, hw, hE⟩ := exists_irreducible_of_isDominant hC ζ hlx
  refine ⟨m, φ, w, hirr, killsSmall_of_irreducible hC hl hodd hprim hζ hS hirr hw hw0 hE, hw0,
    fun i => hE i ℓ (by omega), fun i => ?_⟩
  rw [kBinomial_apply_of_mem_weightSpace hw, Pi.smul_apply, smul_eq_mul, add_zero,
    qBinomialInt_mul_order_self (hprim i) hl hodd]

end QuantumGroup.RestrictedUq

end
