/-
Maximal weights and highest weight vectors of finite-dimensional modules over the restricted
quantum group of a Cartan datum of finite type.
-/
import Canon.Lemmas.Tilting.General.Weights
import Canon.Lemmas.Tilting.HighestWeightBound
import Canon.Lemmas.Tilting.Ribbon.WeylUniversal

/-!
# Maximal weights and highest weight vectors of finite-dimensional modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field, and write `y ≤ x` for two weights when `x - y` is a sum of simple roots.  From the second
statement on the field has characteristic zero.

* `Tilting.exists_maximal_weight_of_isFiniteType`: a nonzero finite-dimensional representation
  of type 1 has a weight `x` such that no weight of it is strictly above `x`.
* `Tilting.isDominant_and_exists_isRepHom_weylModule`: a nonzero vector of weight `x` of a
  finite-dimensional representation, killed by the divided powers `E_i^(r)`, `r ≠ 0`, has a
  dominant weight and is the image of the highest weight vector under a homomorphism from the
  Weyl module of highest weight `x`.
* `Tilting.isDominant_and_exists_isRepHom_weylModule_of_maximal`,
  `Tilting.exists_linearMap_weylModule_of_maximal_of_isFiniteType`: so is every nonzero vector
  of a weight `x` of a finite-dimensional representation, or module, none of whose weights is
  strictly above `x`.

The second statement joins the universal property of the Weyl modules
(`Tilting.exists_isRepHom_weylModule`) with the vanishing of `F_i^(r) v` for `r > x i`
(`Tilting.F_apply_eq_zero_of_highestWeight`), which holds because a finite-dimensional
representation has finitely many weights.
-/

namespace Tilting

open QuantumGroup Module

section Maximal

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

/-- In finite type, a nonzero finite-dimensional representation of type 1 has a maximal weight:
a weight `x` such that no weight of the representation is strictly above `x`. -/
theorem exists_maximal_weight_of_isFiniteType (hC : C.IsFiniteType) [Module.Finite k X]
    [Nontrivial X] (hρ : RestrictedUq.IsTypeOne ρ) :
    ∃ x : I → ℤ, RestrictedUq.weightSpace ρ x ≠ ⊥ ∧
      ∀ z : I → ℤ, RestrictedUq.weightSpace ρ z ≠ ⊥ →
        z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x := by
  obtain ⟨y, hy⟩ := hρ.exists_weightSpace_ne_bot
  obtain ⟨x, hx, -, hmax⟩ := RestrictedUq.exists_maximal_weight_ge hC ρ hy
  exact ⟨x, hx, hmax⟩

end Maximal

section HighestWeight

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]

/-- In finite type, let `v` be a nonzero vector of weight `x` of a finite-dimensional
representation, killed by the divided powers `E_i^(r)`, `r ≠ 0`.  Then `x` is dominant, and `v`
is the image of the highest weight vector under a homomorphism from the Weyl module of highest
weight `x`. -/
theorem isDominant_and_exists_isRepHom_weylModule (hC : C.IsFiniteType) [Module.Finite k X]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X} {x : I → ℤ} {v : X}
    (hv : v ∈ RestrictedUq.weightSpace ρ x) (hv0 : v ≠ 0)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) v = 0) :
    C.IsDominant x ∧ ∃ f : WeylModule C k ζ x →ₗ[k] X,
      Hopf.IsRepHom (WeylModule.action C k ζ x) ρ f ∧
        f (WeylModule.highestWeightVector C k ζ x) = v := by
  classical
  -- `F_i^(s) v` has the weight `x - s α_i`, and only finitely many of these are weights
  have hF : ∀ i, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i s) v = 0 := by
    intro i
    have hfin := RestrictedUq.finite_setOf_weightSpace_ne_bot ρ
    have hinj : Function.Injective (fun (s : ℕ) (l : I) => x l - C.cartan l i * (s : ℤ)) := by
      intro s s' h
      have hi := congrFun h i
      simp only [C.cartan_diag] at hi
      omega
    obtain ⟨S, hS⟩ := (hfin.preimage hinj.injOn).bddAbove
    refine ⟨S + 1, fun s hs => ?_⟩
    have h := RestrictedUq.F_apply_mem_weightSpace_sub hv i s
    by_contra hcon
    have hmem : s ∈ (fun (s : ℕ) (l : I) => x l - C.cartan l i * (s : ℤ)) ⁻¹'
        {z | RestrictedUq.weightSpace ρ z ≠ ⊥} :=
      (Submodule.ne_bot_iff _).2 ⟨_, h, hcon⟩
    have := hS hmem
    omega
  have hdom : C.IsDominant x := by
    intro i
    by_contra hneg
    have h := F_apply_eq_zero_of_highestWeight hv i (hE i) (hF i) (r := 0)
      (by exact_mod_cast not_le.1 hneg)
    rw [RestrictedUq.F_zero, map_one, Module.End.one_apply] at h
    exact hv0 h
  exact ⟨hdom, exists_isRepHom_weylModule C hC ζ hdom ρ hv hE
    fun i r hr => F_apply_eq_zero_of_highestWeight hv i (hE i) (hF i) hr⟩

/-- In finite type, let `v` be a nonzero vector of weight `x` of a finite-dimensional
representation none of whose weights is strictly above `x`.  Then `x` is dominant, and `v` is
the image of the highest weight vector under a homomorphism from the Weyl module of highest
weight `x`. -/
theorem isDominant_and_exists_isRepHom_weylModule_of_maximal (hC : C.IsFiniteType)
    [Module.Finite k X]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X} {x : I → ℤ} {v : X}
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (hv0 : v ≠ 0) :
    C.IsDominant x ∧ ∃ f : WeylModule C k ζ x →ₗ[k] X,
      Hopf.IsRepHom (WeylModule.action C k ζ x) ρ f ∧
        f (WeylModule.highestWeightVector C k ζ x) = v := by
  refine isDominant_and_exists_isRepHom_weylModule C ζ hC hv hv0 fun i r hr => ?_
  -- `E_i^(r) v` has the weight `x + r α_i`, which is strictly above `x`
  have h := RestrictedUq.E_apply_mem_weightSpace_add hv i r
  by_contra hne
  have hz := hmax _ ((Submodule.ne_bot_iff _).2 ⟨_, h, hne⟩) (by
    have hsub : (fun l => x l + C.cartan l i * (r : ℤ)) - x = r • C.simpleRoot i := by
      funext l
      simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, nsmul_eq_mul]
      ring
    rw [hsub]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) r)
  have hi := congrFun hz i
  simp only [C.cartan_diag] at hi
  have : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  omega

variable [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]

/-- In finite type, let `v` be a nonzero vector of weight `x` of a finite-dimensional module
none of whose weights is strictly above `x`.  Then `x` is dominant, and there is a homomorphism
from the Weyl module of highest weight `x` that sends the highest weight vector to `v`. -/
theorem exists_linearMap_weylModule_of_maximal_of_isFiniteType (hC : C.IsFiniteType)
    [Module.Finite k X] {x : I → ℤ} {v : X}
    (hv : v ∈ RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (hv0 : v ≠ 0) :
    C.IsDominant x ∧
      ∃ f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
        f (WeylModule.highestWeightVector C k ζ x) = v := by
  obtain ⟨hdom, f, hf, hfv⟩ :=
    isDominant_and_exists_isRepHom_weylModule_of_maximal C ζ hC hv hmax hv0
  exact ⟨hdom, { f with map_smul' := fun a w => LinearMap.congr_fun (hf a) w }, hfv⟩

end HighestWeight

end Tilting
