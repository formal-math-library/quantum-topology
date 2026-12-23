/-
Representations of quantum sl(2) that kill the small quantum group, at the extreme weights.
-/
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergClassical
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergTensor
import Mathlib.Algebra.Lie.Sl2

/-!
# The pullback of the natural module of `𝔰𝔩₂`

Let `q` be a primitive root of unity of odd order `l > 1`.

* `QuantumGroup.RestrictedUq.exists_killsSmall_natural`: an irreducible representation of quantum
  `𝔰𝔩₂` that kills the first divided powers, of type 1, with a vector of weight `l` killed by
  every `E^(n)` and a nonzero one of weight `-l`.
* `QuantumGroup.RestrictedUq.KillsSmall.nonneg_of_eigen`: on a finite-dimensional representation
  that kills the first divided powers a vector killed by `E^(l)` has a nonnegative eigenvalue of
  `[K; 0 choose l]`.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open CartanDatum

variable {q : ℂˣ} {l : ℕ}

/-- The natural module of `𝔰𝔩₂` pulled back along the quantum Frobenius homomorphism. -/
theorem exists_killsSmall_natural (hl : Odd l) (hl1 : 1 < l) (hq : IsPrimitiveRoot (q : ℂ) l) :
    ∃ (m : ℕ) (φ : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q →ₐ[ℂ]
        Module.End ℂ (Fin m → ℂ)) (w u : Fin m → ℂ),
      Hopf.IsIrreducibleRep φ ∧ KillsSmall φ l ∧ IsTypeOne φ ∧
      w ≠ 0 ∧ w ∈ weightSpace φ (fun _ => (l : ℤ)) ∧
      (∀ i r, r ≠ 0 → φ (E (RootDatum.rootLattice (typeA 1)) ℂ q i r) w = 0) ∧
      u ≠ 0 ∧ u ∈ weightSpace φ fun _ => -(l : ℤ) := by
  have hu := IsPrimitiveRoot.coe_units_iff.1 hq
  have hprim : ∀ i, IsPrimitiveRoot (q ^ (typeA 1).d i) l := fun i => by
    rw [show (typeA 1).d i = 1 from rfl, pow_one]
    exact hu
  obtain ⟨m, φ, w, hirr, hφ, hw0, hwE, hwh⟩ := exists_killsSmall_irreducible (k := ℂ)
    (isFiniteType_typeA 1) hl1 hl hprim hu.pow_eq_one
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (x := fun _ => 1) fun _ => zero_le_one
  set e := φ (E (RootDatum.rootLattice (typeA 1)) ℂ q 0 l)
  set f := φ (F (RootDatum.rootLattice (typeA 1)) ℂ q 0 l)
  set h := φ (kBinomial (RootDatum.rootLattice (typeA 1)) ℂ q 0 0 l)
  have hw : h w = w := by simpa using hwh 0
  have hef : e (f w) = f (e w) + h w := LinearMap.congr_fun (hφ.e_mul_f 0) w
  have hhf : h (f w) = (-1 : ℂ) • f w := by
    refine (LinearMap.congr_fun (hφ.h_mul_f 0 0) w).trans ?_
    change f (h w - (((typeA 1).cartan 0 0 : ℤ) : ℂ) • w) = _
    rw [hw, (typeA 1).cartan_diag, map_sub, map_smul, show ((2 : ℤ) : ℂ) = 1 + 1 by norm_num]
    module
  rw [hwE 0, map_zero, zero_add, hw] at hef
  have hweight := hφ.mem_weightSpace_of_eigen (a := fun _ => (1 : ℤ)) hwh
  refine ⟨m, φ, w, f w, hirr, hφ, IsTypeOne.of_irreducible hirr hweight hw0, hw0,
    by simpa [Pi.smul_def] using hweight, fun i r hr => hφ.E_apply_eq_zero (hwE i) r hr,
    fun h0 => hw0 (by rw [← hef, h0, map_zero]), ?_⟩
  have := hφ.mem_weightSpace_of_eigen (a := fun _ => (-1 : ℤ)) (w := f w) fun i => by
    rw [Subsingleton.elim i 0]
    simpa using hhf
  simpa [Pi.smul_def] using this

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Dominance for quantum `𝔰𝔩₂` modules killing the first divided powers. -/
theorem KillsSmall.nonneg_of_eigen {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    {φ : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q →ₐ[ℂ] Module.End ℂ W}
    (hφ : KillsSmall φ l) {v : W} (hv : v ≠ 0)
    (he : φ (E (RootDatum.rootLattice (typeA 1)) ℂ q 0 l) v = 0) {a : ℤ}
    (hh : φ (kBinomial (RootDatum.rootLattice (typeA 1)) ℂ q 0 0 l) v = (a : ℂ) • v) :
    0 ≤ a := by
  have key : ∀ {x y : Module.End ℂ W} {c : ℂ}, x * y = y * (x + algebraMap ℂ _ c) →
      ⁅x, y⁆ = c • y := fun hxy => by
    rw [Ring.lie_def, hxy, mul_add, add_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def]
  set e := φ (E (RootDatum.rootLattice (typeA 1)) ℂ q 0 l)
  set f := φ (F (RootDatum.rootLattice (typeA 1)) ℂ q 0 l)
  set h := φ (kBinomial (RootDatum.rootLattice (typeA 1)) ℂ q 0 0 l)
  have h2 : (((typeA 1).cartan 0 0 : ℤ) : ℂ) = 2 := by rw [(typeA 1).cartan_diag]; norm_num
  by_cases h0 : h = 0
  · have : (a : ℂ) = 0 := by
      rw [h0, LinearMap.zero_apply] at hh
      exact (smul_eq_zero.1 hh.symm).resolve_right hv
    exact (Int.cast_eq_zero.1 this).ge
  have t : IsSl2Triple h e f :=
    { h_ne_zero := h0
      lie_e_f := by rw [Ring.lie_def, hφ.e_mul_f 0, add_sub_cancel_left]
      lie_h_e_nsmul := by
        rw [key (hφ.h_mul_e 0 0), h2, ← Nat.cast_smul_eq_nsmul ℂ]
        rfl
      lie_h_f_nsmul := by
        rw [key (c := -2) (by rw [map_neg, ← sub_eq_add_neg, ← h2]; exact hφ.h_mul_f 0 0),
          ← Nat.cast_smul_eq_nsmul ℂ]
        simp }
  have P : t.HasPrimitiveVectorWith v (a : ℂ) := ⟨hv, hh, he⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have : a = (n : ℤ) := by exact_mod_cast hn
  omega

end QuantumGroup.RestrictedUq

end
