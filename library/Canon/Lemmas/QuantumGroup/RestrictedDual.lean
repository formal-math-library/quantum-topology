/-
Duals of representations of type 1 of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Duals of type 1 representations of the restricted quantum group

The dual of a representation of the restricted quantum group carries the action through the
antipode.  The antipode sends `K_i` to its inverse, and on a vector of weight `x` the antipode of
the binomial element `[K_i; 0 choose t]` acts as `[-x i choose t]`: this follows from the antipode
axiom, the coproduct of the binomial elements and Vandermonde's identity.  So the functionals
dual to a basis of weight vectors are weight vectors of the opposite weights.

* `Hopf.antipode_pow`: the antipode commutes with powers.
* `QuantumGroup.RestrictedUq.antipode_kBinomial_zero_apply_of_mem_weightSpace`: the action of
  the antipode of `[K_i; 0 choose t]` on a weight vector.
* `QuantumGroup.RestrictedUq.coord_mem_weightSpace_dualRep`: the coordinate functionals of a
  basis of weight vectors are weight vectors of the dual, of the opposite weights.
* `QuantumGroup.RestrictedUq.IsTypeOne.dualRep`: over a field, the dual of a finite-dimensional
  representation of type 1 is of type 1.
-/

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The antipode of a Hopf algebra commutes with powers. -/
theorem antipode_pow (a : A) (n : ℕ) :
    HopfAlgebra.antipode R (a ^ n) = HopfAlgebra.antipode R a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HopfAlgebra.antipode_one]
  | succ n ih => rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, ih, pow_succ']

end Hopf

namespace QuantumGroup

namespace RestrictedUq

open Finset

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- On a vector of weight `x` the antipode of the binomial element `[K_i; 0 choose t]` acts as
the Gaussian binomial coefficient `[-x i choose t]` at `ζ_i`. -/
theorem antipode_kBinomial_zero_apply_of_mem_weightSpace {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) (i : I) (t : ℕ) :
    ρ (HopfAlgebra.antipode B (kBinomial (RootDatum.rootLattice C) B ζ i 0 t)) v =
      qBinomialInt (ζ ^ C.d i) (-(x i)) t • v := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    set u' : B := ((((ζ ^ C.d i) ^ x i)⁻¹ : Bˣ) : B) with hu'
    -- the antipode axiom for the binomial element, applied to `v`
    have h1 := congrArg (fun a => ρ a v) (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := B)
      (kBinomial (RootDatum.rootLattice C) B ζ i 0 t))
    simp only [comul_kBinomial_zero, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      counit_kBinomial_zero, AlgHom.commutes, LinearMap.sum_apply, Module.algebraMap_end_apply,
      map_mul, Module.End.mul_apply] at h1
    -- each term
    have hterm : ∀ j ∈ range (t + 1),
        ρ (HopfAlgebra.antipode B
            (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ j *
              kBinomial (RootDatum.rootLattice C) B ζ i 0 (t - j)))
          (ρ (K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) ^ (t - j))
            (ρ (kBinomial (RootDatum.rootLattice C) B ζ i 0 j) v)) =
          (u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) j) •
            ρ (HopfAlgebra.antipode B (kBinomial (RootDatum.rootLattice C) B ζ i 0 (t - j))) v := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [(hv i).2 j, map_smul, K_neg_root_pow_apply_of_mem_weightSpace hv, map_smul, map_smul,
        HopfAlgebra.antipode_mul_antidistrib, Hopf.antipode_pow, antipode_K, map_mul,
        Module.End.mul_apply, K_neg_root_pow_apply_of_mem_weightSpace hv, map_smul, smul_smul,
        smul_smul, ← hu']
      congr 1
      have hp : u' ^ t = u' ^ j * u' ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hjt]
      rw [hp]
      ring
    rw [sum_congr rfl hterm, sum_range_succ', Nat.sub_zero, qBinomialInt_zero_right, mul_one] at h1
    have hih : ∀ j ∈ range t,
        (u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) (j + 1)) •
          ρ (HopfAlgebra.antipode B
            (kBinomial (RootDatum.rootLattice C) B ζ i 0 (t - (j + 1)))) v =
          (u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) (j + 1) *
            qBinomialInt (ζ ^ C.d i) (-(x i)) (t - (j + 1))) • v := by
      intro j hj
      rw [ih (t - (j + 1)) (by have := mem_range.mp hj; omega), smul_smul]
    rw [sum_congr rfl hih, ← sum_smul] at h1
    -- Vandermonde's identity for `-x i` and `x i`
    have h2 := qBinomialInt_add (ζ ^ C.d i) (-(x i)) (x i) t
    rw [neg_add_cancel, qBinomialInt_zero, zpow_neg, ← hu', sum_range_succ', Nat.sub_zero,
      pow_zero, one_mul, qBinomialInt_zero_right, mul_one] at h2
    have h3 : ∑ j ∈ range t, u' ^ (j + 1) * qBinomialInt (ζ ^ C.d i) (-(x i)) (t - (j + 1)) *
          (u' ^ (t - (j + 1)) * qBinomialInt (ζ ^ C.d i) (x i) (j + 1)) =
        ∑ j ∈ range t, u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) (j + 1) *
          qBinomialInt (ζ ^ C.d i) (-(x i)) (t - (j + 1)) := by
      refine sum_congr rfl fun j hj => ?_
      have hp : u' ^ t = u' ^ (j + 1) * u' ^ (t - (j + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by have := mem_range.mp hj; omega)]
      rw [hp]
      ring
    rw [h3] at h2
    rw [h2, add_smul, add_right_inj, mul_comm, mul_smul] at h1
    have hu : (((ζ ^ C.d i) ^ x i : Bˣ) : B) ^ t * u' ^ t = 1 := by
      rw [← mul_pow, hu', Units.mul_inv, one_pow]
    have h4 := congrArg (fun w => ((((ζ ^ C.d i) ^ x i : Bˣ) : B) ^ t) • w) h1
    simp only [smul_smul, hu, one_smul, ← mul_assoc, one_mul] at h4
    exact h4

/-- The coordinate functionals of a basis of weight vectors are weight vectors of the dual
representation, of the opposite weights. -/
theorem coord_mem_weightSpace_dualRep {ι : Type*} (b : Module.Basis ι B V) (x : ι → I → ℤ)
    (hb : ∀ j, b j ∈ weightSpace ρ (x j)) (j : ι) :
    b.coord j ∈ weightSpace (Hopf.dualRep ρ) (-(x j)) := by
  classical
  intro i
  have hc : ∀ l, b.coord j (b l) = if l = j then 1 else 0 := fun l => by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨b.ext fun l => ?_, fun t => b.ext fun l => ?_⟩
  · rw [Hopf.dualRep_apply_apply, antipode_K, K_neg_root_apply_of_mem_weightSpace (hb l),
      map_smul, LinearMap.smul_apply, hc, Pi.neg_apply, zpow_neg]
    by_cases h : l = j
    · rw [h]
    · rw [if_neg h, smul_zero, smul_zero]
  · rw [Hopf.dualRep_apply_apply, antipode_kBinomial_zero_apply_of_mem_weightSpace (hb l),
      map_smul, LinearMap.smul_apply, hc, Pi.neg_apply]
    by_cases h : l = j
    · rw [h]
    · rw [if_neg h, smul_zero, smul_zero]

/-- Over a field, the dual of a finite-dimensional representation of type 1 of the restricted
quantum group is of type 1: the functionals dual to a basis of weight vectors are weight
vectors. -/
theorem IsTypeOne.dualRep {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} (h : IsTypeOne ρ) :
    IsTypeOne (Hopf.dualRep ρ) := by
  classical
  set S : Set V := ⋃ x : I → ℤ, (weightSpace ρ x : Set V) with hS
  have hspan : Submodule.span k S = ⊤ := by
    rw [hS, ← Submodule.iSup_eq_span]
    exact h
  obtain ⟨s, hsS, hs, hli⟩ := exists_linearIndependent k S
  let b : Module.Basis s k V := Module.Basis.mk hli (by rw [Subtype.range_coe, hs, hspan])
  have hbS : ∀ j : s, ∃ x : I → ℤ, b j ∈ weightSpace ρ x := fun j => by
    have hj : (j : V) ∈ S := hsS j.2
    rw [hS, Set.mem_iUnion] at hj
    obtain ⟨x, hx⟩ := hj
    exact ⟨x, by rw [Module.Basis.mk_apply]; exact hx⟩
  choose x hx using hbS
  have : _root_.Finite s := Module.Finite.finite_basis b
  have : Fintype s := Fintype.ofFinite s
  rw [IsTypeOne, eq_top_iff]
  rintro φ -
  rw [← b.sum_dual_apply_smul_coord φ]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (-(x j)) (coord_mem_weightSpace_dualRep b x hx j)

end RestrictedUq

end QuantumGroup
