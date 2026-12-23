/-
Weyl modules of a quantum group of rank one as tilting modules.
-/
import Canon.Tilting.Basic
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.RestrictedAntipode
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.WeylModule
import Canon.Lemmas.Tilting.WeylVector
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Weyl modules of rank one as tilting modules

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ`, and `W(n)`
its Weyl module of highest weight `n`, with coordinates `Tilting.WeylModule.rankOneCoord`.

* Every Weyl module of dominant highest weight has a Weyl filtration, in any rank
  (`Tilting.hasWeylFiltration_weylModule`), and in rank one `W(n)` is of type 1: its `j`-th
  coordinate vector has weight `n - 2 j` (`Tilting.isTypeOne_weylModule_of_unique`).
* The natural module `W(1)` is isomorphic to its dual by the invariant pairing
  `(w, w') ↦ w₀ w'₁ - ζ_i⁻¹ w₁ w'₀`, at every `ζ`; hence it has a dual Weyl filtration and is a
  tilting module (`Tilting.isTilting_natural`).  Its endomorphisms are the scalars
  (`Tilting.exists_eq_smul_of_isRepHom_natural`), and its weights are `1` and `-1`
  (`Tilting.weight_natural_eq_or`).
* At a parameter with `ζ_i ^ 2 = -1` the Weyl module `W(2)` has no dual Weyl filtration, so it is
  not a tilting module (`Tilting.not_isTilting_weylModule_two`): a surjection from `W(2)` onto
  the dual of a Weyl module `W(m)` would have `m ≤ 2`, and for each such `m` there is a nonzero
  vector of `W(m)` on which every functional in its image vanishes.
* When `ξ ^ 2` has order `ℓ ≥ 2`, the quantum integer `[m]` at `ξ` vanishes exactly when `ℓ`
  divides `m` (`QuantumGroup.qInt_natCast_eq_zero_iff_orderOf_dvd`), and `[n]!` does not vanish
  for `n < ℓ` (`QuantumGroup.qFactorial_ne_zero_of_lt_orderOf`).
-/

namespace Tilting

open QuantumGroup

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A Weyl module of dominant highest weight has a Weyl filtration, with one step. -/
theorem hasWeylFiltration_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    HasWeylFiltration C B ζ (WeylModule C B ζ x) :=
  hasFiltration_apply (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C B ζ y.1) ⟨x, hx⟩

/-- A homomorphism from a module to the dual of a Weyl module, as a linear map over the base
ring with values in the linear functionals on the Weyl module. -/
noncomputable def dualWeylPairing [Algebra ℚ B] {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] (y : I → ℤ)
    (f : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] DualWeylModule C B ζ y) :
    V →ₗ[B] Module.Dual B (WeylModule C B ζ y) :=
  f.restrictScalars B

/-- A homomorphism `f` to the dual of a Weyl module satisfies `f (u v) w' = f v (S u w')`. -/
theorem dualWeylPairing_smul [Algebra ℚ B] {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] (y : I → ℤ)
    (f : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] DualWeylModule C B ζ y)
    (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (v : V) (w' : WeylModule C B ζ y) :
    dualWeylPairing C B ζ y f (u • v) w' =
      dualWeylPairing C B ζ y f v (HopfAlgebra.antipode B u • w') := by
  have h : dualWeylPairing C B ζ y f (u • v) =
      Hopf.dualRep (WeylModule.action C B ζ y) u (dualWeylPairing C B ζ y f v) := f.map_smul u v
  rw [h]
  rfl

end General

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- In rank one the `j`-th coordinate vector of the Weyl module of highest weight `n` has weight
`n - 2 j`. -/
theorem rankOneCoord_symm_single_mem_weightSpace (j : Fin (n + 1)) :
    (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) ∈
      RestrictedUq.weightSpace (WeylModule.action C B ζ x)
        (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) := by
  intro i
  obtain rfl := Unique.eq_default i
  refine ⟨?_, fun t => ?_⟩
  · apply (WeylModule.rankOneCoord C B ζ x n hx).injective
    ext j'
    rw [← WeylModule.smul_eq_action, WeylModule.rankOneCoord_K_root_smul, map_smul,
      LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j' = j
    · rw [h]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  · apply (WeylModule.rankOneCoord C B ζ x n hx).injective
    ext j'
    rw [← WeylModule.smul_eq_action, WeylModule.rankOneCoord_kBinomial_smul, map_smul,
      LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, add_zero]
    by_cases h : j' = j
    · rw [h]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

include hx in
/-- In rank one the Weyl module of highest weight `n` is of type 1. -/
theorem isTypeOne_weylModule_of_unique :
    RestrictedUq.IsTypeOne (WeylModule.action C B ζ x) := by
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = ∑ j, WeylModule.rankOneCoord C B ζ x n hx w j •
      (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) := by
    apply (WeylModule.rankOneCoord C B ζ x n hx).injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    exact pi_eq_sum_univ' _
  rw [hw]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem _ (rankOneCoord_symm_single_mem_weightSpace C B ζ x n hx j))

/-- In rank one `K_i` multiplies the `j`-th coordinate vector of the Weyl module of highest
weight `n` by `ζ_i ^ (n - 2 j)`. -/
theorem K_root_smul_rankOneCoord_symm_single (i : I) (j : Fin (n + 1)) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) =
      (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B) •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) := by
  have h := (rankOneCoord_symm_single_mem_weightSpace C B ζ x n hx j i).1
  rwa [Unique.eq_default i] at h ⊢

/-- In rank one `K_i⁻¹` multiplies the `j`-th coordinate vector of the Weyl module of highest
weight `n` by `ζ_i ^ (2 j - n)`. -/
theorem K_neg_root_smul_rankOneCoord_symm_single (i : I) (j : Fin (n + 1)) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) =
      (((ζ ^ C.d default) ^ (-((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) := by
  have h := congrArg (fun w => RestrictedUq.K (RootDatum.rootLattice C) B ζ
    (-(RootDatum.rootLattice C).root i) • w)
    (K_root_smul_rankOneCoord_symm_single C B ζ x n hx i j)
  simp only [smul_smul, RestrictedUq.K_neg_mul_K, one_smul] at h
  rw [smul_comm] at h
  have h2 := congrArg (fun w =>
    (((ζ ^ C.d default) ^ (-((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) • w) h
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul] at h2
  exact h2.symm

/-- In rank one the divided power `F^(r)` sends the `j`-th coordinate vector of the Weyl module
of highest weight `n` to `[j + r choose r]` times the `(j + r)`-th one. -/
theorem rankOneCoord_F_smul_symm_single (i : I) (r : ℕ) (j j' : Fin (n + 1)) :
    WeylModule.rankOneCoord C B ζ x n hx (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) j' =
      if (j' : ℕ) = (j : ℕ) + r then qBinomial (ζ ^ C.d default) (j' : ℕ) r else 0 := by
  rw [WeylModule.rankOneCoord_F_smul, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
  rfl

end RankOne

section Natural

open WeylModule

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (hx : x default = 1)

/-- In coordinates `K_i⁻¹` multiplies the `j`-th coordinate of the natural module by
`ζ_i ^ (2 j - 1)`. -/
theorem naturalCoord_K_neg_root_smul (i : I) (w : WeylModule C B ζ x) (j : Fin 2) :
    naturalCoord C B ζ x hx (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        (-(RootDatum.rootLattice C).root i) • w) j =
      (((ζ ^ C.d default) ^ (-((1 : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) *
        naturalCoord C B ζ x hx w j := by
  have h := naturalCoord_K_root_smul C B ζ x hx i
    (RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) • w) j
  rw [smul_smul, RestrictedUq.K_mul_K_neg, one_smul] at h
  rw [h, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_mul]

/-- In coordinates `E` sends `(w₀, w₁)` to `(w₁, 0)` on the natural module. -/
theorem naturalCoord_E_one_smul (i : I) (w : WeylModule C B ζ x) :
    naturalCoord C B ζ x hx (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1 • w) =
      ![naturalCoord C B ζ x hx w 1, 0] := by
  rw [naturalCoord_E_smul]
  ext j
  fin_cases j <;> simp [WeightData.nat2E, Matrix.mulVec, dotProduct, Matrix.single]

/-- In coordinates `F` sends `(w₀, w₁)` to `(0, w₀)` on the natural module. -/
theorem naturalCoord_F_one_smul (i : I) (w : WeylModule C B ζ x) :
    naturalCoord C B ζ x hx (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1 • w) =
      ![0, naturalCoord C B ζ x hx w 0] := by
  rw [naturalCoord_F_smul]
  ext j
  fin_cases j <;> simp [WeightData.nat2F, Matrix.mulVec, dotProduct, Matrix.single]

/-- The invariant pairing of the natural module, as a map to the dual: in coordinates it sends
`w` to the functional `w' ↦ w₀ w'₁ - ζ_i⁻¹ w₁ w'₀`. -/
noncomputable def naturalPairing : WeylModule C B ζ x →ₗ[B] Module.Dual B (WeylModule C B ζ x) :=
  LinearMap.mk₂ B
    (fun w w' => naturalCoord C B ζ x hx w 0 * naturalCoord C B ζ x hx w' 1 -
      (((ζ ^ C.d default)⁻¹ : Bˣ) : B) *
        (naturalCoord C B ζ x hx w 1 * naturalCoord C B ζ x hx w' 0))
    (fun w₁ w₂ w' => by simp only [map_add, Pi.add_apply]; ring)
    (fun c w w' => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun w w₁ w₂ => by simp only [map_add, Pi.add_apply]; ring)
    (fun c w w' => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- The value of the invariant pairing of the natural module. -/
theorem naturalPairing_apply (w w' : WeylModule C B ζ x) :
    naturalPairing C B ζ x hx w w' =
      naturalCoord C B ζ x hx w 0 * naturalCoord C B ζ x hx w' 1 -
        (((ζ ^ C.d default)⁻¹ : Bˣ) : B) *
          (naturalCoord C B ζ x hx w 1 * naturalCoord C B ζ x hx w' 0) :=
  rfl

variable [Algebra ℚ B]

/-- The pairing of the natural module is invariant: it is a homomorphism from the natural
module to its dual. -/
theorem isRepHom_naturalPairing :
    Hopf.IsRepHom (WeylModule.action C B ζ x) (Hopf.dualRep (WeylModule.action C B ζ x))
      (naturalPairing C B ζ x hx) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators_of_unique C B ζ) ?_
  have hq := Units.inv_mul (ζ ^ C.d default)
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · refine LinearMap.ext fun w => LinearMap.ext fun w' => ?_
    change naturalPairing C B ζ x hx (WeylModule.action C B ζ x
        (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) w) w' =
      naturalPairing C B ζ x hx w (WeylModule.action C B ζ x (HopfAlgebra.antipode B
        (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r)) w')
    rcases r with _ | _ | r
    · rw [RestrictedUq.E_zero_eq_one, HopfAlgebra.antipode_one, map_one]
      rfl
    · rw [zero_add, RestrictedUq.antipode_E_one, map_neg, map_mul, LinearMap.neg_apply,
        Module.End.mul_apply, naturalPairing_apply, naturalPairing_apply]
      simp only [← smul_eq_action, map_neg, Pi.neg_apply, naturalCoord_E_one_smul,
        naturalCoord_K_neg_root_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one,
        Nat.cast_one, mul_one, show -((1 : ℤ) - 2) = 1 from rfl, zpow_one]
      linear_combination
        (-(naturalCoord C B ζ x hx w 1 * naturalCoord C B ζ x hx w' 1)) * hq
    · obtain ⟨z, hz⟩ := RestrictedUq.exists_antipode_E_eq_mul (RootDatum.rootLattice C) B ζ i
        (r + 2)
      rw [hz, map_mul, action_E_of_two_le C B ζ x hx i (by omega), zero_mul,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun w => LinearMap.ext fun w' => ?_
    change naturalPairing C B ζ x hx (WeylModule.action C B ζ x
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) w) w' =
      naturalPairing C B ζ x hx w (WeylModule.action C B ζ x (HopfAlgebra.antipode B
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r)) w')
    rcases r with _ | _ | r
    · rw [RestrictedUq.F_zero_eq_one, HopfAlgebra.antipode_one, map_one]
      rfl
    · rw [zero_add, RestrictedUq.antipode_F_one, map_neg, map_mul, LinearMap.neg_apply,
        Module.End.mul_apply, naturalPairing_apply, naturalPairing_apply]
      simp only [← smul_eq_action, map_neg, Pi.neg_apply, naturalCoord_F_one_smul,
        naturalCoord_K_root_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one,
        Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, sub_zero,
        show (1 : ℤ) - 2 = -1 from rfl, zpow_one, zpow_neg_one]
      ring
    · obtain ⟨z, hz⟩ := RestrictedUq.exists_antipode_F_eq_mul (RootDatum.rootLattice C) B ζ i
        (r + 2)
      rw [hz, map_mul, action_F_of_two_le C B ζ x hx i (by omega), mul_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun w => LinearMap.ext fun w' => ?_
    rcases h with rfl | rfl
    · change naturalPairing C B ζ x hx (WeylModule.action C B ζ x
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root default))
          w) w' =
        naturalPairing C B ζ x hx w (WeylModule.action C B ζ x (HopfAlgebra.antipode B
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ
            ((RootDatum.rootLattice C).root default))) w')
      rw [RestrictedUq.antipode_K, naturalPairing_apply, naturalPairing_apply]
      simp only [← smul_eq_action, naturalCoord_K_root_smul, naturalCoord_K_neg_root_smul,
        Fin.val_one, Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, sub_zero,
        show (1 : ℤ) - 2 = -1 from rfl, neg_neg, zpow_one, zpow_neg_one]
      ring
    · change naturalPairing C B ζ x hx (WeylModule.action C B ζ x
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ
            (-(RootDatum.rootLattice C).root default)) w) w' =
        naturalPairing C B ζ x hx w (WeylModule.action C B ζ x (HopfAlgebra.antipode B
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ
            (-(RootDatum.rootLattice C).root default))) w')
      rw [RestrictedUq.antipode_K, neg_neg, naturalPairing_apply, naturalPairing_apply]
      simp only [← smul_eq_action, naturalCoord_K_root_smul, naturalCoord_K_neg_root_smul,
        Fin.val_one, Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, sub_zero,
        show (1 : ℤ) - 2 = -1 from rfl, neg_neg, zpow_one, zpow_neg_one]
      ring

end Natural

section NaturalWeights

open WeylModule

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (hx : x default = 1)

include hx in
/-- The invariant pairing of the natural module is injective. -/
theorem naturalPairing_injective : Function.Injective (naturalPairing C B ζ x hx) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h0 := LinearMap.congr_fun hw (highestWeightVector C B ζ x)
  have h1 := LinearMap.congr_fun hw (lowVector C B ζ x)
  rw [naturalPairing_apply, naturalCoord_highestWeightVector] at h0
  rw [naturalPairing_apply, naturalCoord_lowVector] at h1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, mul_one, zero_sub, sub_zero,
    LinearMap.zero_apply, neg_eq_zero] at h0 h1
  apply (naturalCoord C B ζ x hx).injective
  rw [map_zero]
  ext j
  fin_cases j
  · exact h1
  · exact (Units.mul_right_eq_zero _).1 h0

include hx in
/-- The endomorphisms of the natural module are the scalars. -/
theorem exists_eq_smul_of_isRepHom_natural {f : WeylModule C B ζ x →ₗ[B] WeylModule C B ζ x}
    (hf : Hopf.IsRepHom (WeylModule.action C B ζ x) (WeylModule.action C B ζ x) f) :
    ∃ c : B, f = c • LinearMap.id := by
  have h1 : naturalCoord C B ζ x hx (f (highestWeightVector C B ζ x)) 1 = 0 := by
    have h := hf.apply (RestrictedUq.E (RootDatum.rootLattice C) B ζ default 1)
      (highestWeightVector C B ζ x)
    rw [action_E_one_highestWeightVector, map_zero] at h
    have h2 := congrArg (fun u => naturalCoord C B ζ x hx u 0) h
    simp only [map_zero, Pi.zero_apply, ← smul_eq_action, naturalCoord_E_one_smul,
      Matrix.cons_val_zero] at h2
    exact h2.symm
  obtain ⟨c, hv⟩ : ∃ c : B, f (highestWeightVector C B ζ x) = c • highestWeightVector C B ζ x := by
    have h := eq_smul_add_smul C B ζ x hx (f (highestWeightVector C B ζ x))
    rw [h1, zero_smul, add_zero] at h
    exact ⟨_, h⟩
  have hl : f (lowVector C B ζ x) = c • lowVector C B ζ x := by
    have h := hf.apply (RestrictedUq.F (RootDatum.rootLattice C) B ζ default 1)
      (highestWeightVector C B ζ x)
    rw [action_F_one_highestWeightVector] at h
    rw [h, hv, map_smul, action_F_one_highestWeightVector]
  refine ⟨c, LinearMap.ext fun w => ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : B, w = a • highestWeightVector C B ζ x + b • lowVector C B ζ x :=
    ⟨_, _, eq_smul_add_smul C B ζ x hx w⟩
  rw [map_add, map_smul, map_smul, hv, hl, LinearMap.smul_apply, LinearMap.id_apply, smul_add,
    smul_comm a, smul_comm b]

include hx in
/-- The weights of the natural module are `1` and `-1`. -/
theorem weight_natural_eq_or {y : I → ℤ}
    (h : RestrictedUq.weightSpace (WeylModule.action C B ζ x) y ≠ ⊥) :
    y default = 1 ∨ y default = -1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h
  refine hw0 ((naturalCoord C B ζ x hx).injective ?_)
  rw [map_zero]
  ext j
  fin_cases j
  · exact naturalCoord_zero_of_mem_weightSpace C B ζ x hx hcon.1 hw
  · exact naturalCoord_one_of_mem_weightSpace C B ζ x hx hcon.2 hw

include hx in
/-- The highest weight of the natural module is one of its weights. -/
theorem weightSpace_natural_ne_bot [Nontrivial B] :
    RestrictedUq.weightSpace (WeylModule.action C B ζ x) x ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨highestWeightVector C B ζ x,
    highestWeightVector_mem_weightSpace C B ζ x, fun h0 => ?_⟩
  have h := congrArg (fun u => naturalCoord C B ζ x hx u 0) h0
  simp only [naturalCoord_highestWeightVector, Pi.single_eq_same, map_zero, Pi.zero_apply] at h
  exact one_ne_zero h

include hx in
/-- The weight `-1` is a weight of the natural module. -/
theorem weightSpace_natural_neg_ne_bot [Nontrivial B] {y : I → ℤ} (hy : y default = -1) :
    RestrictedUq.weightSpace (WeylModule.action C B ζ x) y ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨lowVector C B ζ x,
    lowVector_mem_weightSpace C B ζ x hx hy, fun h0 => ?_⟩
  have h := congrArg (fun u => naturalCoord C B ζ x hx u 1) h0
  simp only [naturalCoord_lowVector, Pi.single_eq_same, map_zero, Pi.zero_apply] at h
  exact one_ne_zero h

end NaturalWeights

section NaturalField

open WeylModule

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)
  (x : I → ℤ) (hx : x default = 1)

/-- The natural module is isomorphic to its dual, by its invariant pairing. -/
noncomputable def naturalDualEquiv :
    WeylModule C k ζ x ≃ₗ[k] Module.Dual k (WeylModule C k ζ x) :=
  haveI : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (naturalCoord C k ζ x hx).symm
  LinearMap.linearEquivOfInjective (naturalPairing C k ζ x hx)
    (naturalPairing_injective C k ζ x hx) Subspace.dual_finrank_eq.symm

include hx in
/-- An idempotent endomorphism of the natural module is `0` or the identity. -/
theorem eq_zero_or_eq_id_of_isRepHom_natural
    {f : WeylModule C k ζ x →ₗ[k] WeylModule C k ζ x}
    (hf : Hopf.IsRepHom (WeylModule.action C k ζ x) (WeylModule.action C k ζ x) f)
    (h : f ∘ₗ f = f) : f = 0 ∨ f = LinearMap.id := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_isRepHom_natural C k ζ x hx hf
  have h1 := congrArg (fun u => naturalCoord C k ζ x hx u 0)
    (LinearMap.congr_fun h (highestWeightVector C k ζ x))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    naturalCoord_highestWeightVector, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h1
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h1 with h0 | h0
  · left
    rw [h0, zero_smul]
  · right
    rw [h0, one_smul]

variable [Algebra ℚ k]

include hx in
/-- In rank one the natural module has a dual Weyl filtration: it is the dual of a Weyl
module, namely of itself. -/
theorem hasDualWeylFiltration_natural :
    HasDualWeylFiltration C k ζ (WeylModule C k ζ x) := by
  have h : Hopf.IsRepHom (WeylModule.action C k ζ x)
      (Hopf.dualRep (WeylModule.action C k ζ x)) (naturalDualEquiv C k ζ x hx).toLinearMap :=
    isRepHom_naturalPairing C k ζ x hx
  exact hasFiltration_of_linearEquiv_apply _
    (i := ⟨x, fun i => by rw [Unique.eq_default i, hx]; exact zero_le_one⟩)
    (h.toLinearEquiv (naturalDualEquiv C k ζ x hx))

include hx in
/-- In rank one the natural module is a tilting module, at every value of the parameter. -/
theorem isTilting_natural : IsTilting C k ζ (WeylModule C k ζ x) :=
  ⟨hasWeylFiltration_weylModule C k ζ
      (fun i => by rw [Unique.eq_default i, hx]; exact zero_le_one),
    hasDualWeylFiltration_natural C k ζ x hx⟩

end NaturalField

section WeightTwo

open WeylModule

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k] (ζ : kˣ)
  (x y : I → ℤ) (hx : x default = 2)

include hx in
/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, let `f` be a homomorphism from the Weyl
module of highest weight `2` to the dual of a Weyl module `W`.  The functionals in the image of
`f` vanish at every vector `w'` of `W` on which `K_i` acts by a scalar `c ≠ -1` and which `F_i`
kills if `c = 1`: on the coordinate vectors of weight `±2` the element `K_i` acts by `-1`, and
the one of weight `0` is the image under `F_i` of the highest weight vector. -/
theorem dualWeylPairing_weylModule_two_apply_eq_zero
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1)
    (f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      DualWeylModule C k ζ y)
    {w' : WeylModule C k ζ y} {c : k}
    (hK : RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root default) •
      w' = c • w')
    (hc : c ≠ -1)
    (hF : c = 1 → RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • w' = 0)
    (w : WeylModule C k ζ x) :
    dualWeylPairing C k ζ y f w w' = 0 := by
  have hx' : x default = ((2 : ℕ) : ℤ) := hx
  have hinv : (((ζ ^ C.d default)⁻¹ : kˣ) : k) ^ 2 = -1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      hq, inv_neg_one]
  -- the functional `w ↦ f w w'`
  set g : WeylModule C k ζ x →ₗ[k] k :=
    (LinearMap.applyₗ w' : Module.Dual k (WeylModule C k ζ y) →ₗ[k] k) ∘ₗ
      dualWeylPairing C k ζ y f with hg
  have hgK : ∀ j : Fin (2 + 1),
      (((ζ ^ C.d default) ^ (-(((2 : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ))) : kˣ) : k) *
          g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single j 1)) =
        c * g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single j 1)) := by
    intro j
    have h := dualWeylPairing_smul C k ζ y f
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ (-(RootDatum.rootLattice C).root default))
      ((rankOneCoord C k ζ x 2 hx').symm (Pi.single j 1)) w'
    rw [K_neg_root_smul_rankOneCoord_symm_single, RestrictedUq.antipode_K, neg_neg, hK, map_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
    exact h
  have h0 : g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 0 1)) = 0 := by
    have h := hgK 0
    have e : -(((2 : ℕ) : ℤ) - 2 * (((0 : Fin (2 + 1)) : ℕ) : ℤ)) = -2 := rfl
    rw [e, zpow_neg, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val, hinv] at h
    have h' : (c + 1) * g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 0 1)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.1 h').resolve_left fun h1 => hc (eq_neg_of_add_eq_zero_left h1)
  have h2 : g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 2 1)) = 0 := by
    have h := hgK 2
    have e : -(((2 : ℕ) : ℤ) - 2 * (((2 : Fin (2 + 1)) : ℕ) : ℤ)) = 2 := rfl
    rw [e, zpow_ofNat, Units.val_pow_eq_pow_val, hq] at h
    have h' : (c + 1) * g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 2 1)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.1 h').resolve_left fun h1 => hc (eq_neg_of_add_eq_zero_left h1)
  have h1 : g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 1 1)) = 0 := by
    have h := hgK 1
    have e : -(((2 : ℕ) : ℤ) - 2 * (((1 : Fin (2 + 1)) : ℕ) : ℤ)) = 0 := rfl
    rw [e, zpow_zero, Units.val_one, one_mul] at h
    by_cases hc1 : c = 1
    · have hb : (rankOneCoord C k ζ x 2 hx').symm (Pi.single 1 1) =
          RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 •
            (rankOneCoord C k ζ x 2 hx').symm (Pi.single 0 1) := by
        apply (rankOneCoord C k ζ x 2 hx').injective
        ext j'
        rw [rankOneCoord_F_smul_symm_single, LinearEquiv.apply_symm_apply]
        fin_cases j' <;> simp
      have h3 := dualWeylPairing_smul C k ζ y f
        (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1)
        ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 0 1)) w'
      rw [RestrictedUq.antipode_F_one, neg_smul, ← smul_smul, hF hc1, smul_zero, neg_zero,
        map_zero, ← hb] at h3
      exact h3
    · have h' : (c - 1) * g ((rankOneCoord C k ζ x 2 hx').symm (Pi.single 1 1)) = 0 := by
        linear_combination -h
      exact (mul_eq_zero.1 h').resolve_left fun h1 => hc1 (sub_eq_zero.1 h1)
  have hz : g ∘ₗ (rankOneCoord C k ζ x 2 hx').symm.toLinearMap = 0 := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    fin_cases j
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have h := LinearMap.congr_fun hz (rankOneCoord C k ζ x 2 hx' w)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  exact h

include hx in
/-- In rank one, at a parameter with `ζ_i ^ 2 = -1` the Weyl module of highest weight `2` has no
dual Weyl filtration: it does not map onto the dual of a Weyl module. -/
theorem not_hasDualWeylFiltration_weylModule_two
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    ¬ HasDualWeylFiltration C k ζ (WeylModule C k ζ x) := by
  intro h
  have hx' : x default = ((2 : ℕ) : ℤ) := hx
  have : Nontrivial (WeylModule C k ζ x) :=
    (rankOneCoord C k ζ x 2 hx').symm.injective.nontrivial
  have : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (rankOneCoord C k ζ x 2 hx').symm
  obtain ⟨⟨y, hy⟩, f, hf⟩ := HasFiltration.exists_surjective h
  -- a vector at which all functionals in the image of `f` vanish is zero
  have hnd : ∀ w' : WeylModule C k ζ y,
      (∀ w, dualWeylPairing C k ζ y f w w' = 0) → w' = 0 := by
    intro w' hw'
    refine (Module.forall_dual_apply_eq_zero_iff k w').1 fun φ => ?_
    obtain ⟨w, hw⟩ := hf φ
    have h1 : dualWeylPairing C k ζ y f w = φ := hw
    rw [← h1]
    exact hw' w
  obtain ⟨m, hm⟩ : ∃ m : ℕ, y default = m :=
    ⟨(y default).toNat, (Int.toNat_of_nonneg (hy default)).symm⟩
  have : Module.Finite k (WeylModule C k ζ y) :=
    Module.Finite.equiv (rankOneCoord C k ζ y m hm).symm
  have hm2 : m ≤ 2 := by
    have h1 : Module.finrank k (Module.Dual k (WeylModule C k ζ y)) ≤
        Module.finrank k (WeylModule C k ζ x) :=
      LinearMap.finrank_le_finrank_of_surjective (f := dualWeylPairing C k ζ y f) hf
    rw [Subspace.dual_finrank_eq, (rankOneCoord C k ζ y m hm).finrank_eq,
      (rankOneCoord C k ζ x 2 hx').finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    omega
  have hne : ∀ j : Fin (m + 1), (rankOneCoord C k ζ y m hm).symm (Pi.single j 1) ≠ 0 := by
    intro j h0
    have h1 := congrArg (fun v => rankOneCoord C k ζ y m hm v j) h0
    simp at h1
  have h11 : (1 : k) ≠ -1 := by
    have := algebraRat.charZero k
    intro h1
    have h2 : (2 : k) = 0 := by linear_combination h1
    exact two_ne_zero h2
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · -- the dual of `W(0)`: the functionals vanish at its generator
    refine hne 0 (hnd _ (dualWeylPairing_weylModule_two_apply_eq_zero C k ζ x y hx hq f (c := 1)
      ?_ h11 fun _ => ?_))
    · have e : ((0 : ℕ) : ℤ) - 2 * (((0 : Fin (0 + 1)) : ℕ) : ℤ) = 0 := rfl
      rw [K_root_smul_rankOneCoord_symm_single, e, zpow_zero, Units.val_one]
    · apply (rankOneCoord C k ζ y 0 hm).injective
      ext j'
      rw [rankOneCoord_F_smul_symm_single, map_zero]
      fin_cases j'
      simp
  · -- the dual of `W(1)`: the functionals vanish at its highest weight vector
    refine hne 0 (hnd _ (dualWeylPairing_weylModule_two_apply_eq_zero C k ζ x y hx hq f
      (c := ((ζ ^ C.d default : kˣ) : k)) ?_ (fun hc => ?_) fun hc => ?_))
    · have e : ((1 : ℕ) : ℤ) - 2 * (((0 : Fin (1 + 1)) : ℕ) : ℤ) = 1 := rfl
      rw [K_root_smul_rankOneCoord_symm_single, e, zpow_one]
    · rw [hc, neg_one_sq] at hq
      exact (h11 hq).elim
    · rw [hc, one_pow] at hq
      exact (h11 hq).elim
  · -- the dual of `W(2)`: the functionals vanish at its vector of weight `0`
    refine hne 1 (hnd _ (dualWeylPairing_weylModule_two_apply_eq_zero C k ζ x y hx hq f (c := 1)
      ?_ h11 fun _ => ?_))
    · have e : ((2 : ℕ) : ℤ) - 2 * (((1 : Fin (2 + 1)) : ℕ) : ℤ) = 0 := rfl
      rw [K_root_smul_rankOneCoord_symm_single, e, zpow_zero, Units.val_one]
    · have h3 := Units.mul_inv (ζ ^ C.d default)
      have h4 : qInt (ζ ^ C.d default) 2 = 0 := by
        rw [qInt_two]
        linear_combination (((ζ ^ C.d default)⁻¹ : kˣ) : k) * hq -
          ((ζ ^ C.d default : kˣ) : k) * h3
      apply (rankOneCoord C k ζ y 2 hm).injective
      ext j'
      rw [rankOneCoord_F_smul_symm_single, map_zero]
      fin_cases j'
      · simp
      · simp
      · simp [qBinomial_one_right, h4]

include hx in
/-- In rank one, at a parameter with `ζ_i ^ 2 = -1` the Weyl module of highest weight `2` is not
a tilting module. -/
theorem not_isTilting_weylModule_two (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    ¬ IsTilting C k ζ (WeylModule C k ζ x) :=
  fun h => not_hasDualWeylFiltration_weylModule_two C k ζ x hx hq h.2

end WeightTwo

section Object

universe u

variable {I : Type} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ) (n : ℕ)

/-- The Weyl module of highest weight `n` of a quantum group of rank one, as a finite-dimensional
representation of the restricted quantum group. -/
noncomputable def rankOneWeyl : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ) :=
  haveI : Module.Finite k (WeylModule C k ζ (fun _ => (n : ℤ))) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ (fun _ => (n : ℤ)) n rfl).symm
  { V := WeylModule C k ζ (fun _ => (n : ℤ))
    ρ := WeylModule.action C k ζ (fun _ => (n : ℤ)) }

/-- The Weyl module of highest weight `n` of a quantum group of rank one is not zero. -/
theorem nontrivial_rankOneWeyl : Nontrivial (rankOneWeyl C ζ n).V :=
  (WeylModule.rankOneCoord C k ζ (fun _ => (n : ℤ)) n rfl).symm.injective.nontrivial

end Object

section SimpleRoot

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one the simple root is the weight `2`. -/
theorem simpleRoot_of_unique (i : I) : C.simpleRoot i = fun _ => 2 := by
  funext j
  rw [Unique.eq_default i, Unique.eq_default j]
  exact C.cartan_diag default

/-- In rank one the sums of simple roots have nonnegative coordinate. -/
theorem nonneg_of_mem_closure_simpleRoot {z : I → ℤ}
    (hz : z ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : 0 ≤ z default := by
  induction hz using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [simpleRoot_of_unique]
    exact zero_le_two
  | zero => exact le_rfl
  | add y z _ _ hy hz => exact add_nonneg hy hz

end SimpleRoot

end Tilting

namespace QuantumGroup

section RootOfUnity

variable {F : Type*} [Field F] (ξ : Fˣ)

/-- When `ξ ^ 2` has order `ℓ ≥ 2`, the quantum integer `[m]` at `ξ` vanishes exactly when `ℓ`
divides `m`. -/
theorem qInt_natCast_eq_zero_iff_orderOf_dvd (hℓ : 2 ≤ orderOf (ξ ^ 2)) (m : ℕ) :
    qInt ξ (m : ℤ) = 0 ↔ orderOf (ξ ^ 2) ∣ m := by
  have hv : (ξ : F) - (ξ : F)⁻¹ ≠ 0 := by
    intro h0
    have h1 : ξ ^ 2 = 1 := by
      apply Units.ext
      have hv0 : (ξ : F) ≠ 0 := ξ.ne_zero
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      field_simp at h0
      linear_combination h0
    rw [h1, orderOf_one] at hℓ
    omega
  rw [qInt_eq_zero_iff ξ hv, orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← zpow_natCast]
  norm_cast

/-- When `ξ ^ 2` has order `ℓ ≥ 2`, the quantum factorial `[n]!` at `ξ` does not vanish for
`n < ℓ`. -/
theorem qFactorial_ne_zero_of_lt_orderOf (hℓ : 2 ≤ orderOf (ξ ^ 2)) {n : ℕ}
    (hn : n < orderOf (ξ ^ 2)) : qFactorial ξ n ≠ 0 := by
  rw [qFactorial, Finset.prod_ne_zero_iff]
  intro j hj
  have h1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, Ne, qInt_natCast_eq_zero_iff_orderOf_dvd ξ hℓ]
  intro hdvd
  have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
  have := Finset.mem_range.1 hj
  omega

end RootOfUnity

end QuantumGroup
