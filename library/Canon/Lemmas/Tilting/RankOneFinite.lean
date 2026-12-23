/-
Highest weight vectors of finite-dimensional modules over the restricted quantum group of rank
one.
-/
import Canon.Lemmas.Tilting.RankOneHighest

/-!
# Highest weight vectors of finite-dimensional modules, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field,
and let `X` be a finite-dimensional `U`-module.

* `Tilting.exists_linearMap_weylModule_of_highestWeight`: a nonzero vector `v` of weight `x`
  killed by the divided powers `E^(r)`, `r ≠ 0`, has a dominant weight, and is the image of the
  highest weight vector under a homomorphism from the Weyl module of highest weight `x`.
-/

namespace Tilting

open QuantumGroup Module

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]

/-- In rank one, let `v` be a nonzero vector of weight `x` of a finite-dimensional module that
the divided powers `E^(r)`, `r ≠ 0`, kill.  Then `x` is dominant, and there is a homomorphism
from the Weyl module of highest weight `x` that sends the highest weight vector to `v`. -/
theorem exists_linearMap_weylModule_of_highestWeight [Module.Finite k X] {x : I → ℤ} {v : X}
    (hv : v ∈ RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x)
    (hE : ∀ r : ℕ, r ≠ 0 → RestrictedUq.E (RootDatum.rootLattice C) k ζ default r • v = 0)
    (hv0 : v ≠ 0) :
    C.IsDominant x ∧
      ∃ f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
        f (WeylModule.highestWeightVector C k ζ x) = v := by
  have hE' : ∀ r : ℕ, r ≠ 0 →
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
        (RestrictedUq.E (RootDatum.rootLattice C) k ζ default r) v = 0 := hE
  have hF : ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
        (RestrictedUq.F (RootDatum.rootLattice C) k ζ default s) v = 0 := by
    have hfin := RestrictedUq.finite_setOf_weightSpace_ne_bot
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
    have hinj : Function.Injective (fun (s : ℕ) (_ : I) => x default - 2 * (s : ℤ)) := by
      intro s s' h
      have := congrFun h default
      simp only at this
      omega
    obtain ⟨S, hS⟩ := (hfin.preimage hinj.injOn).bddAbove
    refine ⟨S + 1, fun s hs => ?_⟩
    have h := RestrictedUq.F_apply_mem_weightSpace hv s
    by_contra hcon
    have hmem : s ∈ (fun (s : ℕ) (_ : I) => x default - 2 * (s : ℤ)) ⁻¹'
        {z | RestrictedUq.weightSpace (Algebra.lsmul k k X :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥} :=
      (Submodule.ne_bot_iff _).2 ⟨_, h, hcon⟩
    have := hS hmem
    omega
  have hdom : 0 ≤ x default := by
    by_contra hneg
    have h := F_apply_eq_zero_of_highestWeight hv default hE' hF (r := 0)
      (by exact_mod_cast not_le.1 hneg)
    rw [RestrictedUq.F_zero, map_one, Module.End.one_apply] at h
    exact hv0 h
  have hx : x default = ((x default).toNat : ℤ) := (Int.toNat_of_nonneg hdom).symm
  have hF' : ∀ r : ℕ, (x default).toNat < r →
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
        (RestrictedUq.F (RootDatum.rootLattice C) k ζ default r) v = 0 :=
    fun r hr => F_apply_eq_zero_of_highestWeight hv default hE' hF (by omega)
  have hφ := isRepHom_weylLift C k ζ x (x default).toNat hx _ v hv hE' hF'
  refine ⟨fun i => by rw [Unique.eq_default i]; exact hdom,
    { weylLift C k ζ x (x default).toNat hx
        (Algebra.lsmul k k X :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) v with
      map_smul' := fun a w => LinearMap.congr_fun (hφ a) w }, ?_⟩
  exact weylLift_highestWeightVector C k ζ x (x default).toNat hx _ v

end Tilting
