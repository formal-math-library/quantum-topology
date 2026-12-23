/-
The first homology of a group with coefficients in a permutation module on the integers.
-/
import Canon.TwistedAlexander.Divisibility
import Canon.Lemmas.TwistedAlexander.IntegerHom
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Homology with coefficients in a permutation module on the integers

Let `ψ : Γ → ℤ` be a homomorphism with image `d ℤ`, `d ≠ 0`, and let `Γ` act on a free module `A`
with a basis `b` indexed by the integers by `g • b j = b (j + ψ g)`.  The integers form `d`
orbits, each a copy of `Γ / ker ψ`, so `A` is the module induced from the kernel of `ψ` by the
free module on `ℤ/d` with trivial action: the class of `g ⊗ e_i` corresponds to `g⁻¹ • b_i`
(`TwistedAlexanderB.orbitInducedEquiv`).  By Shapiro's lemma the homology of `Γ` with
coefficients in `A` is the homology of the kernel of `ψ` with coefficients in that free module
(`TwistedAlexanderB.orbitHomologyEquiv`).

Over the integers the first homology of a group with trivial coefficients `V` is the tensor
product of its abelianisation with `V`.  Hence, if the abelianisation of the kernel of `ψ` is
free of finite rank `r`, the first homology of `Γ` with coefficients in `A` is free of rank `d r`
(`TwistedAlexanderB.free_finite_finrank_groupHomology_one_of_basis`), where `d` is the
divisibility of `ψ`.  With `A = ℤ[t^{±1}]`, on which `g` acts as multiplication by `t^{ψ(g)}`,
this is the group of the infinite cyclic covering of a fibred class.
-/

open scoped TensorProduct

noncomputable section

namespace TwistedAlexanderB

section Induced

variable {Γ : Type} [Group Γ] (ψ : Γ →* Multiplicative ℤ) (d : ℕ) (k : Type) [CommRing k]

/-- The module induced from the kernel of `ψ` by its trivial representation on the free
`k`-module on `ℤ/d`. -/
abbrev OrbitInduced : Type :=
  Representation.IndV ψ.ker.subtype (Representation.trivial k ↥ψ.ker (ZMod d →₀ k))

/-- The class of `g ⊗ v` in the induced module. -/
abbrev orbitInducedMk (g : Γ) : (ZMod d →₀ k) →ₗ[k] OrbitInduced ψ d k :=
  Representation.IndV.mk ψ.ker.subtype (Representation.trivial k ↥ψ.ker (ZMod d →₀ k)) g

/-- In the induced module, `g ⊗ v` and `g' ⊗ v` have the same class when `ψ g = ψ g'`. -/
theorem orbitInducedMk_eq_of_map_eq {g g' : Γ} (h : ψ g = ψ g') (v : ZMod d →₀ k) :
    orbitInducedMk ψ d k g v = orbitInducedMk ψ d k g' v := by
  have hs : g * g'⁻¹ ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have h := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k Γ).comp ψ.ker.subtype)
      (Representation.trivial k ↥ψ.ker (ZMod d →₀ k))) ⟨_, hs⟩
    ((MonoidAlgebra.single g' 1 : MonoidAlgebra k Γ) ⊗ₜ[k] v)
  rw [Representation.tprod_apply, TensorProduct.map_tmul] at h
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, map_mul,
    Module.End.mul_apply, Representation.ofMulAction_single, smul_eq_mul, inv_mul_cancel, mul_one,
    Representation.isTrivial_def, LinearMap.id_coe, id_eq] at h
  exact h

variable {A : Type} [AddCommGroup A] [Module k A] (ρ : Representation k Γ A)
  (b : Module.Basis ℤ k A)

variable {ψ k} in
/-- The kernel of `ψ` fixes the basis. -/
theorem apply_basis_of_mem_ker (hb : ∀ g j, ρ g (b j) = b (j + (ψ g).toAdd)) {s : Γ}
    (hs : s ∈ ψ.ker) (j : ℤ) : ρ s (b j) = b j := by
  rw [hb, MonoidHom.mem_ker.mp hs, toAdd_one, add_zero]

/-- The map from the induced module to `A`: the class of `g ⊗ e_i` goes to `g⁻¹ • b_i`. -/
def orbitInducedToModule (hb : ∀ g j, ρ g (b j) = b (j + (ψ g).toAdd)) :
    OrbitInduced ψ d k →ₗ[k] A :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift
      ((Finsupp.lsum k fun g : Γ =>
        LinearMap.toSpanSingleton k ((ZMod d →₀ k) →ₗ[k] A)
          (ρ g⁻¹ ∘ₗ Finsupp.lsum k fun i : ZMod d =>
            LinearMap.toSpanSingleton k A (b (i.val : ℤ)))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    (fun s => by
      refine TensorProduct.ext' fun x v => ?_
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
      | single g c =>
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v w hv hw =>
          rw [TensorProduct.tmul_add, map_add, map_add, hv, hw]
        | single i n =>
          have hc : ∀ (g : Γ) (c : k), MonoidAlgebra.coeffLinearEquiv k
              (MonoidAlgebra.single g c) = Finsupp.single g c := fun _ _ => rfl
          have hs : ρ (s : Γ)⁻¹ (b (i.val : ℤ)) = b (i.val : ℤ) :=
            apply_basis_of_mem_ker ρ b hb (ψ.ker.inv_mem s.2) _
          simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
            MonoidHom.comp_apply, Subgroup.coe_subtype, Representation.ofMulAction_single,
            smul_eq_mul, TensorProduct.lift.tmul, LinearEquiv.coe_coe, hc, Finsupp.lsum_single,
            LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Representation.isTrivial_def,
            LinearMap.id_apply, mul_inv_rev, map_mul, Module.End.mul_apply, map_smul, hs])

/-- The map `orbitInducedToModule` sends the class of `g ⊗ e_i` to `g⁻¹ • b_i`. -/
theorem orbitInducedToModule_mk_single (hb : ∀ g j, ρ g (b j) = b (j + (ψ g).toAdd)) (g : Γ)
    (i : ZMod d) (n : k) :
    orbitInducedToModule ψ d k ρ b hb (orbitInducedMk ψ d k g (Finsupp.single i n)) =
      n • ρ g⁻¹ (b (i.val : ℤ)) := by
  have hc : MonoidAlgebra.coeffLinearEquiv k (MonoidAlgebra.single g (1 : k)) =
      Finsupp.single g 1 := rfl
  simp only [orbitInducedToModule, orbitInducedMk, Representation.IndV.mk, LinearMap.comp_apply,
    TensorProduct.mk_apply, Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul,
    LinearEquiv.coe_coe, hc, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    map_smul]

/-- The map from `A` to the induced module: for `t` with `ψ t = d`, the basis vector `b_j` goes to
the class of `t^{-(j / d)} ⊗ e_{j mod d}`. -/
def moduleToOrbitInduced (t : Γ) : A →ₗ[k] OrbitInduced ψ d k :=
  b.constr k fun j : ℤ =>
    orbitInducedMk ψ d k (t ^ (-(j / (d : ℤ)))) (Finsupp.single (j : ZMod d) 1)

/-- The map `moduleToOrbitInduced` sends `b_j` to the class of `t^{-(j / d)} ⊗ e_{j mod d}`. -/
theorem moduleToOrbitInduced_basis (t : Γ) (j : ℤ) :
    moduleToOrbitInduced ψ d k b t (b j) =
      orbitInducedMk ψ d k (t ^ (-(j / (d : ℤ)))) (Finsupp.single (j : ZMod d) 1) :=
  b.constr_basis k _ j

/-- The induced module is `A`: for `ψ` with values in `d ℤ` and `t` with `ψ t = d ≠ 0`, the map
that sends the class of `g ⊗ e_i` to `g⁻¹ • b_i` is an isomorphism from the module induced from
the kernel of `ψ` by the free module on `ℤ/d` to `A`. -/
def orbitInducedEquiv [NeZero d] (hb : ∀ g j, ρ g (b j) = b (j + (ψ g).toAdd)) (t : Γ)
    (ht : (ψ t).toAdd = d) (hd : ∀ g, (d : ℤ) ∣ (ψ g).toAdd) : OrbitInduced ψ d k ≃ₗ[k] A :=
  LinearEquiv.ofLinearMap (orbitInducedToModule ψ d k ρ b hb) (moduleToOrbitInduced ψ d k b t)
    (by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, moduleToOrbitInduced_basis,
        orbitInducedToModule_mk_single, one_smul, hb, map_inv, map_zpow, toAdd_inv, toAdd_zpow, ht,
        ZMod.val_intCast, smul_eq_mul]
      congr 1
      have := Int.emod_add_mul_ediv j d
      linarith)
    (by
      refine Representation.IndV.hom_ext _ _ fun g => Finsupp.lhom_ext fun i n => ?_
      obtain ⟨m, hm⟩ := hd g
      have hi : ((i.val : ℤ) + -(d * m)) / (d : ℤ) = -m := by
        have h0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne d)
        rw [← mul_neg, Int.add_mul_ediv_left _ _ h0,
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ZMod.val_lt i), zero_add]
      have hcast : (((i.val : ℤ) + -(d * m) : ℤ) : ZMod d) = i := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, neg_zero, add_zero]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_comp,
        orbitInducedToModule_mk_single, map_smul, hb, map_inv, toAdd_inv, hm,
        moduleToOrbitInduced_basis, hi, neg_neg, hcast, ← map_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      refine orbitInducedMk_eq_of_map_eq ψ d k ?_ _
      apply Multiplicative.toAdd.injective
      rw [map_zpow, toAdd_zpow, ht, hm, smul_eq_mul, mul_comm])

/-- The isomorphism `orbitInducedEquiv` carries the induced representation to the given one. -/
theorem orbitInducedEquiv_comp_ind [NeZero d] (hb : ∀ g j, ρ g (b j) = b (j + (ψ g).toAdd))
    (t : Γ) (ht : (ψ t).toAdd = d) (hd : ∀ g, (d : ℤ) ∣ (ψ g).toAdd) (g : Γ) :
    (orbitInducedEquiv ψ d k ρ b hb t ht hd).toLinearMap ∘ₗ
        Representation.ind ψ.ker.subtype (Representation.trivial k ↥ψ.ker (ZMod d →₀ k)) g =
      ρ g ∘ₗ (orbitInducedEquiv ψ d k ρ b hb t ht hd).toLinearMap := by
  refine Representation.IndV.hom_ext _ _ fun h => Finsupp.lhom_ext fun i n => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change orbitInducedToModule ψ d k ρ b hb
      (Representation.ind ψ.ker.subtype (Representation.trivial k ↥ψ.ker (ZMod d →₀ k)) g
        (orbitInducedMk ψ d k h (Finsupp.single i n))) =
    ρ g (orbitInducedToModule ψ d k ρ b hb (orbitInducedMk ψ d k h (Finsupp.single i n)))
  rw [Representation.ind_mk, orbitInducedToModule_mk_single, orbitInducedToModule_mk_single,
    map_smul, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

/-- **Shapiro's lemma for a permutation module on the integers.**  Let `ψ : Γ → ℤ` have image
`d ℤ` with `d ≠ 0`, and let `Γ` act on a free `k`-module `A` with a basis indexed by the integers
by `g • b j = b (j + ψ g)`.  Then the homology of `Γ` with coefficients in `A` is the homology of
the kernel of `ψ` with coefficients in the free `k`-module on `ℤ/d`, with trivial action; in every
degree. -/
def orbitHomologyEquiv [NeZero d] (hb : ∀ g j, ρ g (b j) = b (j + (ψ g).toAdd)) (t : Γ)
    (ht : (ψ t).toAdd = d) (hd : ∀ g, (d : ℤ) ∣ (ψ g).toAdd) (n : ℕ) :
    groupHomology (Rep.of ρ) n ≃ₗ[k] groupHomology (Rep.trivial k ↥ψ.ker (ZMod d →₀ k)) n :=
  (CategoryTheory.Iso.trans
    (groupHomology.mapIso (A := Rep.ind ψ.ker.subtype (Rep.trivial k ↥ψ.ker (ZMod d →₀ k)))
      (B := Rep.of ρ) (MulEquiv.refl Γ) (orbitInducedEquiv ψ d k ρ b hb t ht hd)
      (orbitInducedEquiv_comp_ind ψ d k ρ b hb t ht hd) n).symm
    (by
      classical
      exact groupHomology.indIso ψ.ker (Rep.trivial k ↥ψ.ker (ZMod d →₀ k)) n)).toLinearEquiv

end Induced

/-- Freeness, finiteness and the rank of abelian groups pass along an additive equivalence,
whatever the `ℤ`-module structures are. -/
theorem free_finite_finrank_of_addEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (e : M ≃+ N) [Module.Free ℤ N] [Module.Finite ℤ N] :
    Module.Free ℤ M ∧ Module.Finite ℤ M ∧ Module.finrank ℤ M = Module.finrank ℤ N := by
  let e' : M ≃ₗ[ℤ] N := e.toLinearEquiv fun c a => by
    simpa using map_intCast_smul e ℤ ℤ c a
  exact ⟨Module.Free.of_equiv e'.symm, Module.Finite.equiv e'.symm, e'.finrank_eq⟩

/-- Let `ψ : Γ → ℤ` be a non-trivial homomorphism of divisibility `d` whose kernel has free
abelianisation of finite rank `r`, and let `Γ` act on a free abelian group with a basis indexed
by the integers by `g • b j = b (j + ψ g)`.  Then the first homology of `Γ` with these
coefficients is free of rank `d r`: the integers form `d` orbits, each a copy of `Γ / ker ψ`, and
by Shapiro's lemma the homology of `Γ` with coefficients in `ℤ[Γ / ker ψ]` is that of `ker ψ`,
whose first homology with integer coefficients is its abelianisation. -/
theorem free_finite_finrank_groupHomology_one_of_basis {Γ : Type} [Group Γ]
    (ψ : Γ →* Multiplicative ℤ) (hψ : ψ ≠ 1)
    [Module.Free ℤ (Additive (Abelianization ↥ψ.ker))]
    [Module.Finite ℤ (Additive (Abelianization ↥ψ.ker))]
    {A : Type} [AddCommGroup A] (ρ' : Representation ℤ Γ A) (b : Module.Basis ℤ ℤ A)
    (hb : ∀ g j, ρ' g (b j) = b (j + (ψ g).toAdd)) :
    Module.Free ℤ (groupHomology (Rep.of ρ') 1) ∧ Module.Finite ℤ (groupHomology (Rep.of ρ') 1) ∧
      Module.finrank ℤ (groupHomology (Rep.of ρ') 1) =
        ψ.divisibility * Module.finrank ℤ (Additive (Abelianization ↥ψ.ker)) := by
  have hdiv : ψ.divisibility = sSup (rootSet ψ) := by
    rw [MonoidHom.divisibility, if_neg hψ]
    rfl
  obtain ⟨t, ht⟩ := exists_intVal_eq_sSup_rootSet hψ
  have hd : ∀ g, ((ψ.divisibility : ℕ) : ℤ) ∣ (ψ g).toAdd := by
    rw [hdiv]
    exact (mem_rootSet_iff ψ _).mp (sSup_rootSet_mem hψ)
  have : NeZero ψ.divisibility := ⟨by rw [hdiv]; exact (sSup_rootSet_pos hψ).ne'⟩
  have ht' : (ψ t).toAdd = ψ.divisibility := by
    rw [hdiv]
    exact ht
  obtain ⟨h₁, h₂, h₃⟩ := @free_finite_finrank_of_addEquiv (groupHomology (Rep.of ρ') 1)
    (Additive (Abelianization ↥ψ.ker) ⊗[ℤ] (ZMod ψ.divisibility →₀ ℤ)) _ _ _
    TensorProduct.leftModule
    ((orbitHomologyEquiv ψ ψ.divisibility ℤ ρ' b hb t ht' hd 1).toAddEquiv.trans
      (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ ↥ψ.ker (ZMod ψ.divisibility →₀ ℤ))))
    inferInstance inferInstance
  refine ⟨h₁, h₂, ?_⟩
  rw [h₃, Module.finrank_tensorProduct, Module.finrank_finsupp_self, ZMod.card, mul_comm]

end TwistedAlexanderB
