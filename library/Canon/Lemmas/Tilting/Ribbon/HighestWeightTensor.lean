/-
Highest weight vectors of `M ⊗ X*` from linear maps `X → M` that commute with the raising
operators of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Ribbon.Naturality
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Mathlib.LinearAlgebra.Contraction

/-!
# Highest weight vectors of `M ⊗ X*`

Let `M` and `X` be modules of the restricted quantum group at a unit `ζ` of a field `k` of
characteristic zero, `X` finite-dimensional of type 1.  A linear map `h : X → M` is a tensor
`v` of `M ⊗ X*`.  If `h` commutes with the divided powers `E_i^(r)`, then `E_i^(r) v = 0` for
`r ≠ 0`; if moreover `h` shifts weights by `b`, then `v` has weight `b`
(`Tilting.exists_highestWeight_tensorRep_dualRep`).

* `Hopf.tensorDualHom`: the map `M ⊗ X* → Hom(X, M)`; the contraction of `M ⊗ X* ⊗ X` in its
  terms (`Hopf.rid_lTensor_contractLeft_assoc`), its injectivity for `X` finite free
  (`Hopf.tensorDualHom_injective`), the action of `a ⊗ b` (`Hopf.tensorDualHom_map_dualRep`).
* `QuantumGroup.RestrictedUq.sum_smul_E_mul_E_eq_zero`: the antipode axiom for `E_i^(r)`,
  `r ≠ 0`, as an identity between products `E_i^(s) E_i^(r - s)`.
* `QuantumGroup.RestrictedUq.IsTypeOne.exists_basis_mem_weightSpace`: a finite-dimensional
  module of type 1 has a basis of weight vectors.
* `Tilting.exists_forall_E_F_apply_eq_zero`: in a finite-dimensional module of type 1 the
  divided powers `E_i^(r)` and `F_i^(r)` with `r` large are zero.

The identity `E_i^(r) v = 0`: under `M ⊗ X* → Hom(X, M)` the operator `a ⊗ b` is
`f ↦ a ∘ f ∘ S b`, so by the coproduct of `E_i^(r)` the image of `E_i^(r) v` is
`∑ s, c_s E_i^(s) ∘ h ∘ S (K_i^s E_i^(r - s))`; as `h` commutes with the `E_i^(t)` this is
`(∑ s, c_s' E_i^(s) E_i^(r - s)) ∘ h ∘ K_i^(-r)`, and the sum is zero by the antipode axiom.
-/

namespace Hopf

open TensorProduct

section TensorDual

variable {R M X : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid X]
  [Module R X]

/-- The map `M ⊗ X* → Hom(X, M)` that sends `m ⊗ ξ` to `x ↦ ξ x • m`. -/
noncomputable def tensorDualHom : M ⊗[R] Module.Dual R X →ₗ[R] X →ₗ[R] M :=
  dualTensorHom R X M ∘ₗ (TensorProduct.comm R M (Module.Dual R X)).toLinearMap

/-- The value of `M ⊗ X* → Hom(X, M)` on a pure tensor. -/
@[simp]
theorem tensorDualHom_tmul (m : M) (ξ : Module.Dual R X) (x : X) :
    tensorDualHom (m ⊗ₜ[R] ξ) x = ξ x • m := by
  simp [tensorDualHom]

/-- The contraction of an element of `M ⊗ X*` with a vector of `X`, through the evaluation
`X* ⊗ X → R`, is the value of the corresponding linear map. -/
theorem rid_lTensor_contractLeft_assoc (t : M ⊗[R] Module.Dual R X) (x : X) :
    (TensorProduct.rid R M) ((contractLeft R X).lTensor M
        (TensorProduct.assoc R M (Module.Dual R X) X (t ⊗ₜ[R] x))) =
      tensorDualHom t x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m ξ => simp [contractLeft_apply]
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, ha, hb, map_add,
      LinearMap.add_apply]

end TensorDual

section TensorDualInj

variable {R M X : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup X]
  [Module R X]

/-- For a finite free module `X` the map `M ⊗ X* → Hom(X, M)` is injective. -/
theorem tensorDualHom_injective [Module.Free R X] [Module.Finite R X] :
    Function.Injective (tensorDualHom : M ⊗[R] Module.Dual R X →ₗ[R] X →ₗ[R] M) := by
  have h : (tensorDualHom : M ⊗[R] Module.Dual R X →ₗ[R] X →ₗ[R] M) =
      (dualTensorHomEquiv R X M).toLinearMap ∘ₗ
        (TensorProduct.comm R M (Module.Dual R X)).toLinearMap := by
    ext m ξ x
    simp [tensorDualHom]
  rw [h]
  exact (dualTensorHomEquiv R X M).injective.comp
    (TensorProduct.comm R M (Module.Dual R X)).injective

end TensorDualInj

section Action

variable {R A M X : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid X] [Module R X]

/-- Under `M ⊗ X* → Hom(X, M)` the operator `ρ a ⊗ σ* b` becomes `f ↦ ρ a ∘ f ∘ σ (S b)`. -/
theorem tensorDualHom_map_dualRep (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R X)
    (a b : A) (t : M ⊗[R] Module.Dual R X) :
    tensorDualHom (TensorProduct.map (ρ a) (dualRep σ b) t) =
      ρ a ∘ₗ tensorDualHom t ∘ₗ σ (HopfAlgebra.antipode R b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m ξ =>
    ext x
    simp
  | add s t hs ht =>
    rw [map_add, map_add, hs, ht, map_add, LinearMap.add_comp, LinearMap.comp_add]

end Action

end Hopf

namespace QuantumGroup.RestrictedUq

open Finset

section AntipodeIdentity

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The antipode of `K_i^s E_i^(t)` is a multiple of `E_i^(t) K_i^(-(t + s))`. -/
theorem antipode_K_pow_mul_E (i : I) (s t : ℕ) :
    HopfAlgebra.antipode B (K R B ζ (R.root i) ^ s * E R B ζ i t) =
      ((-1 : B) ^ t * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (t * (t - 1))) •
        (E R B ζ i t * K R B ζ (-R.root i) ^ (t + s)) := by
  rw [HopfAlgebra.antipode_mul_antidistrib, Hopf.antipode_pow, antipode_K, antipode_E,
    smul_mul_assoc, mul_assoc, ← pow_add]

/-- The antipode axiom for the divided power `E_i^(r)`, `r ≠ 0`, with the powers of `K_i`
removed: `∑ s, c_s E_i^(s) E_i^(r - s) = 0`, where `c_s` is the coefficient of
`E_i^(s) ⊗ K_i^s E_i^(r - s)` in the coproduct times the coefficient of the antipode of
`E_i^(r - s)`. -/
theorem sum_smul_E_mul_E_eq_zero (i : I) {r : ℕ} (hr : r ≠ 0) :
    ∑ s ∈ range (r + 1),
      ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (r - s)) *
        ((-1 : B) ^ (r - s) * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ ((r - s) * (r - s - 1)))) •
        (E R B ζ i s * E R B ζ i (r - s)) = 0 := by
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := B) (E R B ζ i r)
  rw [comul_E, counit_E, if_neg hr, map_zero, map_sum, map_sum] at h
  have h3 : (∑ s ∈ range (r + 1),
      ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (r - s)) *
        ((-1 : B) ^ (r - s) * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ ((r - s) * (r - s - 1)))) •
        (E R B ζ i s * E R B ζ i (r - s))) * K R B ζ (-R.root i) ^ r = 0 := by
    refine (sum_mul _ _ _).trans ((sum_congr rfl fun s hs => ?_).trans h)
    have hsr : r - s + s = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hs))
    rw [map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipode_K_pow_mul_E,
      hsr, mul_smul_comm, smul_smul, smul_mul_assoc, mul_assoc]
  have hK : K R B ζ (-R.root i) ^ r * K R B ζ (R.root i) ^ r = 1 := by
    have hc : Commute (K R B ζ (-R.root i)) (K R B ζ (R.root i)) := by
      rw [Commute, SemiconjBy, K_neg_mul_K, K_mul_K_neg]
    rw [← hc.mul_pow, K_neg_mul_K, one_pow]
  have h2 := congrArg (· * K R B ζ (R.root i) ^ r) h3
  simp only [zero_mul, mul_assoc] at h2
  rwa [hK, mul_one] at h2

end AntipodeIdentity

end QuantumGroup.RestrictedUq

namespace QuantumGroup.RestrictedUq

open TensorProduct Finset

section WeightBasis

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {X : Type*} [AddCommGroup X] [Module k X]
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

/-- A finite-dimensional module of type 1 over a field has a finite basis of weight vectors. -/
theorem IsTypeOne.exists_basis_mem_weightSpace [Module.Finite k X] (hσ : IsTypeOne σ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k X) (y : Fin n → I → ℤ),
      ∀ j, b j ∈ weightSpace σ (y j) := by
  classical
  set S : Set X := ⋃ x : I → ℤ, (weightSpace σ x : Set X) with hS
  have hspan : Submodule.span k S = ⊤ := by
    rw [hS, ← Submodule.iSup_eq_span]
    exact hσ
  obtain ⟨s, hsS, hs, hli⟩ := exists_linearIndependent k S
  let b : Module.Basis s k X := Module.Basis.mk hli (by rw [Subtype.range_coe, hs, hspan])
  have hbS : ∀ j : s, ∃ x : I → ℤ, b j ∈ weightSpace σ x := fun j => by
    have hj : (j : X) ∈ S := hsS j.2
    rw [hS, Set.mem_iUnion] at hj
    obtain ⟨x, hx⟩ := hj
    exact ⟨x, by rw [Module.Basis.mk_apply]; exact hx⟩
  choose x hx using hbS
  have : _root_.Finite s := Module.Finite.finite_basis b
  have : Fintype s := Fintype.ofFinite s
  refine ⟨Fintype.card s, b.reindex (Fintype.equivFin s), fun j => x ((Fintype.equivFin s).symm j),
    fun j => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact hx _

end WeightBasis

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup TensorProduct Finset

section HighestWeightTensor

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k]

/-- In a finite-dimensional module of type 1 every vector is killed by the divided powers
`E_i^(r)` and `F_i^(r)` with `r` large. -/
theorem exists_forall_E_F_apply_eq_zero [Fintype I] (ζ : kˣ) {M : Type*} [AddCommGroup M]
    [Module k M] [Module.Finite k M]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M}
    (hρ : RestrictedUq.IsTypeOne ρ) (m : M) :
    ∃ N : ℕ, ∀ i (r : ℕ), N ≤ r →
      ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) m = 0 ∧
      ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) m = 0 := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  exact ⟨N, fun i r hr => ⟨by rw [(hN i r hr).1, LinearMap.zero_apply],
    by rw [(hN i r hr).2, LinearMap.zero_apply]⟩⟩

variable [Algebra ℚ k]

/-- Let `ρ` on `M` and `σ` on `X` be modules of the restricted quantum group, `σ`
finite-dimensional of type 1, and `h : X → M` a linear map that commutes with the divided powers
`E_i^(r)` and sends vectors of weight `y` to vectors of weight `y + b`.  Then there is a vector
`v` of weight `b` of `M ⊗ X*`, killed by the `E_i^(r)`, `r ≠ 0`, whose contraction with `x` is
`h x`. -/
theorem exists_highestWeight_tensorRep_dualRep (ζ : kˣ) {M X : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup X] [Module k X] [Module.Finite k X]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M}
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}
    (hσ : RestrictedUq.IsTypeOne σ) (h : X →ₗ[k] M) (b : I → ℤ)
    (hwt : ∀ y, ∀ x ∈ RestrictedUq.weightSpace σ y, h x ∈ RestrictedUq.weightSpace ρ (y + b))
    (hE : ∀ i (r : ℕ) (x : X), h (σ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) x) =
      ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) (h x)) :
    ∃ v : M ⊗[k] Module.Dual k X,
      v ∈ RestrictedUq.weightSpace (Hopf.tensorRep ρ (Hopf.dualRep σ)) b ∧
      (∀ i (r : ℕ), r ≠ 0 → Hopf.tensorRep ρ (Hopf.dualRep σ)
        (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) v = 0) ∧
      ∀ x : X, (TensorProduct.rid k M).toLinearMap
        ((contractLeft k X).lTensor M (TensorProduct.assoc k M (Module.Dual k X) X (v ⊗ₜ x))) =
          h x := by
  obtain ⟨n, bas, y, hbas⟩ := hσ.exists_basis_mem_weightSpace
  obtain ⟨v, hv⟩ : ∃ v : M ⊗[k] Module.Dual k X, v = ∑ j, h (bas j) ⊗ₜ[k] bas.coord j := ⟨_, rfl⟩
  have hvh : Hopf.tensorDualHom v = h := by
    ext x
    rw [hv, map_sum, LinearMap.sum_apply]
    simp only [Hopf.tensorDualHom_tmul, Module.Basis.coord_apply, ← map_smul]
    rw [← map_sum, bas.sum_repr]
  refine ⟨v, ?_, fun i r hr => ?_, fun x => ?_⟩
  · rw [hv]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h1 := RestrictedUq.tmul_mem_weightSpace (hwt _ _ (hbas j))
      (RestrictedUq.coord_mem_weightSpace_dualRep bas y hbas j)
    rwa [add_neg_cancel_comm] at h1
  · refine Hopf.tensorDualHom_injective ?_
    rw [map_zero, Hopf.tensorRep_eq_extTensorRep, RestrictedUq.comul_E, map_sum,
      LinearMap.sum_apply, map_sum]
    ext x
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have hterm : ∀ s ∈ range (r + 1),
        Hopf.tensorDualHom ((Hopf.extTensorRep ρ (Hopf.dualRep σ)
          (((((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (r - s))) •
            (RestrictedUq.E (RootDatum.rootLattice C) k ζ i s ⊗ₜ[k]
              (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i) ^ s *
                RestrictedUq.E (RootDatum.rootLattice C) k ζ i (r - s))))) v) x =
        ρ (((((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (r - s)) *
          ((-1 : k) ^ (r - s) * (((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ ((r - s) * (r - s - 1)))) •
          (RestrictedUq.E (RootDatum.rootLattice C) k ζ i s *
            RestrictedUq.E (RootDatum.rootLattice C) k ζ i (r - s)))
          (h (σ (RestrictedUq.K (RootDatum.rootLattice C) k ζ
            (-(RootDatum.rootLattice C).root i) ^ r) x)) := by
      intro s hs
      have hsr : r - s + s = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hs))
      rw [map_smul, LinearMap.smul_apply, Hopf.extTensorRep_tmul, map_smul, LinearMap.smul_apply,
        Hopf.tensorDualHom_map_dualRep, hvh, RestrictedUq.antipode_K_pow_mul_E, hsr,
        LinearMap.comp_apply, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply]
      simp only [map_smul, LinearMap.smul_apply, hE, map_mul, Module.End.mul_apply, smul_smul]
    rw [sum_congr rfl hterm, ← LinearMap.sum_apply, ← map_sum,
      RestrictedUq.sum_smul_E_mul_E_eq_zero _ _ _ i hr, map_zero, LinearMap.zero_apply]
  · rw [LinearEquiv.coe_coe, Hopf.rid_lTensor_contractLeft_assoc, hvh]

end HighestWeightTensor

end Tilting
