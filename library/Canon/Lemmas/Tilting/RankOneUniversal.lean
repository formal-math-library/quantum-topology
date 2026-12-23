/-
Highest weight vectors of modules over the restricted quantum group, and the universal property
of Weyl modules in rank one.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.TrivialModule

/-!
# Highest weight vectors and the universal property of rank one Weyl modules

* `Tilting.F_apply_eq_zero_of_highestWeight`: over a field, a vector `u` of weight `x` killed by
  the divided powers `E_i^(r)`, `r ≠ 0`, and by `F_i^(s)` for all large `s`, is killed by
  `F_i^(r)` as soon as `r > x i`.
* `Tilting.weylLift`, `Tilting.isRepHom_weylLift`: in rank one, at every unit `ζ` of every
  commutative ring, a vector `u` of weight `n` killed by the `E^(r)`, `r ≠ 0`, and by the
  `F^(r)`, `r > n`, is the image of the highest weight vector under a homomorphism from the
  Weyl module of highest weight `n`, which sends the `j`-th coordinate vector to `F^(j) u`.
-/

namespace Tilting

open QuantumGroup

section Vanishing

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Over a field, let `u` be a vector of weight `x` killed by the divided powers `E_i^(r)`,
`r ≠ 0`, and by all `F_i^(s)` with `s` large.  Then `F_i^(r) u = 0` as soon as `r > x i`: a
highest weight vector of a module on which `F_i` is nilpotent generates no more than the Weyl
module does. -/
theorem F_apply_eq_zero_of_highestWeight
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} {x : I → ℤ} {u : V}
    (hu : u ∈ RestrictedUq.weightSpace ρ x) (i : I)
    (hE : ∀ r : ℕ, r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) u = 0)
    (hF : ∃ S : ℕ, ∀ s : ℕ, S ≤ s → ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i s) u = 0)
    {r : ℕ} (hr : x i < r) :
    ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) u = 0 := by
  obtain ⟨S, hS⟩ := hF
  obtain ⟨t, ht, hne⟩ := exists_qBinomial_add_ne_zero (ζ ^ C.d i) ((r : ℤ) - x i - 1).toNat S
  have h := RestrictedUq.E_apply_F_apply_of_highestWeight hu i hE t (r + t)
  rw [hS (r + t) (by omega), map_zero, if_pos (Nat.le_add_left t r), Nat.add_sub_cancel] at h
  have hq : qBinomialInt (ζ ^ C.d i) (x i + t - ((r + t : ℕ) : ℤ)) t ≠ 0 := by
    rw [qBinomialInt, if_neg (by push_cast; omega)]
    have e : (-(x i + t - ((r + t : ℕ) : ℤ))).toNat + t - 1 = ((r : ℤ) - x i - 1).toNat + t := by
      push_cast
      omega
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hne
  exact (smul_eq_zero.1 h.symm).resolve_left hq

end Vanishing

section Universal

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)
variable {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (u : V)

/-- In rank one, the linear map from the Weyl module of highest weight `n` to a representation
that sends the `j`-th coordinate vector to `F^(j) u`, for a vector `u` of the representation. -/
noncomputable def weylLift : WeylModule C B ζ x →ₗ[B] V :=
  Fintype.linearCombination B
      (fun j : Fin (n + 1) => ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ default j) u) ∘ₗ
    (WeylModule.rankOneCoord C B ζ x n hx).toLinearMap

/-- The value of `weylLift` in coordinates. -/
theorem weylLift_apply (w : WeylModule C B ζ x) :
    weylLift C B ζ x n hx ρ u w = ∑ j : Fin (n + 1), WeylModule.rankOneCoord C B ζ x n hx w j •
      ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ default j) u :=
  rfl

/-- `weylLift` sends the `j`-th coordinate vector to `F^(j) u`. -/
theorem weylLift_symm_single (j : Fin (n + 1)) :
    weylLift C B ζ x n hx ρ u ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
      ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ default j) u := by
  rw [weylLift_apply, Finset.sum_eq_single j]
  · rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same, one_smul]
  · intro l _ hl
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hl, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- `weylLift` sends the highest weight vector to `u`. -/
theorem weylLift_highestWeightVector :
    weylLift C B ζ x n hx ρ u (WeylModule.highestWeightVector C B ζ x) = u := by
  rw [highestWeightVector_eq_symm_single C B ζ x n hx, weylLift_symm_single, Fin.val_zero,
    RestrictedUq.F_zero, map_one, Module.End.one_apply]

end Universal

section UniversalHom

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)
variable {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (u : V)

/-- The universal property of the Weyl module of highest weight `n` in rank one, at every unit
`ζ` of every commutative ring: if `u` is a vector of weight `n` of a representation, killed by
the divided powers `E^(r)`, `r ≠ 0`, and by the divided powers `F^(r)`, `r > n`, then the map
that sends the `j`-th coordinate vector to `F^(j) u` is a homomorphism of representations. -/
theorem isRepHom_weylLift (hu : u ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ r : ℕ, r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ default r) u = 0)
    (hF : ∀ r : ℕ, n < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ default r) u = 0) :
    Hopf.IsRepHom (WeylModule.action C B ζ x) ρ (weylLift C B ζ x n hx ρ u) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators_of_unique C B ζ) ?_
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · obtain rfl := Unique.eq_default i
    refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun j => ?_
    rw [Module.Basis.coe_ofEquivFun]
    change weylLift C B ζ x n hx ρ u (RestrictedUq.E (RootDatum.rootLattice C) B ζ default r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
      ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ default r) (weylLift C B ζ x n hx ρ u
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)))
    rw [weylLift_symm_single, RestrictedUq.E_apply_F_apply_of_highestWeight hu default hE,
      weylLift_apply]
    simp only [rankOneCoord_E_smul_symm_single]
    have hj := j.2
    split_ifs with hrj
    · rw [Finset.sum_eq_single (⟨(j : ℕ) - r, by omega⟩ : Fin (n + 1))]
      · rw [if_pos (by change (j : ℕ) - r + r = j; omega)]
        congr 1
        rw [hx, show ((n : ℤ) + r - ((j : ℕ) : ℤ)) = ((n - ((j : ℕ) - r) : ℕ) : ℤ) by omega,
          qBinomialInt, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
      · intro l _ hl
        rw [if_neg (fun h => hl (Fin.ext (by change (l : ℕ) = (j : ℕ) - r; omega))), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun l _ => by rw [if_neg (by omega), zero_smul]
  · obtain rfl := Unique.eq_default i
    refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun j => ?_
    rw [Module.Basis.coe_ofEquivFun]
    change weylLift C B ζ x n hx ρ u (RestrictedUq.F (RootDatum.rootLattice C) B ζ default r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
      ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ default r) (weylLift C B ζ x n hx ρ u
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)))
    rw [weylLift_symm_single, ← Module.End.mul_apply, ← map_mul, RestrictedUq.F_mul_F,
      map_smul ρ, LinearMap.smul_apply, weylLift_apply]
    simp only [rankOneCoord_F_smul_symm_single]
    by_cases hjr : (j : ℕ) + r ≤ n
    · rw [Finset.sum_eq_single (⟨(j : ℕ) + r, by omega⟩ : Fin (n + 1))]
      · rw [if_pos rfl, add_comm r]
      · intro l _ hl
        rw [if_neg (fun h => hl (Fin.ext h)), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [hF (r + j) (by omega), smul_zero]
      exact Finset.sum_eq_zero fun l _ => by rw [if_neg (by have := l.2; omega), zero_smul]
  · refine (Module.Basis.ofEquivFun (WeylModule.rankOneCoord C B ζ x n hx)).ext fun j => ?_
    rw [Module.Basis.coe_ofEquivFun]
    have hp : (RootDatum.rootLattice C).pairing default ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * 2 := by
      rw [LatticeDatum.pairing_root, C.cartan_diag]
    rcases h with rfl | rfl
    · change weylLift C B ζ x n hx ρ u (RestrictedUq.K (RootDatum.rootLattice C) B ζ
          ((RootDatum.rootLattice C).root default) •
          (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
        ρ (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root default))
          (weylLift C B ζ x n hx ρ u
            ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)))
      rw [K_root_smul_rankOneCoord_symm_single, map_smul, weylLift_symm_single,
        ← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_F, map_smul, LinearMap.smul_apply,
        map_mul, Module.End.mul_apply, (hu default).1, map_smul, smul_smul]
      congr 1
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      rw [hp, hx, ← zpow_natCast ζ (C.d default), ← zpow_mul, ← zpow_natCast (ζ ^ _) (j : ℕ),
        ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1
      ring
    · change weylLift C B ζ x n hx ρ u (RestrictedUq.K (RootDatum.rootLattice C) B ζ
          (-(RootDatum.rootLattice C).root default) •
          (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
        ρ (RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root default))
          (weylLift C B ζ x n hx ρ u
            ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)))
      rw [K_neg_root_smul_rankOneCoord_symm_single, map_smul, weylLift_symm_single,
        ← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_F, map_smul, LinearMap.smul_apply,
        map_mul, Module.End.mul_apply, RestrictedUq.K_neg_root_apply_of_mem_weightSpace hu,
        map_smul, smul_smul]
      congr 1
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      rw [map_neg, hp, hx, ← zpow_natCast ζ (C.d default), ← zpow_mul, ← zpow_neg,
        ← zpow_natCast (ζ ^ _) (j : ℕ), ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1
      ring

end UniversalHom

end Tilting
