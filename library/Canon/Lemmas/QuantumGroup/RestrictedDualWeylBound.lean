/-
Dual Weyl modules of the restricted quantum group: the dimension of a finite-dimensional
submodule of type 1 of a coinduced module.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDualWeyl
import Canon.Lemmas.Tilting.General.ChevalleyDual
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Finite-dimensional submodules of type 1 of a coinduced module

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a field
`k` of characteristic zero, `I(x)` the module coinduced from the character `x` of the negative
quantum Borel subalgebra, and `Δ(x)` the Weyl module of highest weight `x`.

* `antipode_surjective`: the antipode of `U` is surjective.
* `IsTypeOne.apply_K_apply_of_forall_ne`, `IsTypeOne.apply_kBinomial_apply_of_forall_ne`: a
  linear form on a module of type 1 that kills the vectors of the weights other than `x`
  transforms through the character `x` under the quantum Cartan subalgebra.
* `finrank_le_finrank_weylModule`: a finite-dimensional submodule `N` of type 1 of `I(x)` has
  at most the dimension of `Δ(x)`.  The evaluation `f ↦ f 1` on `N` is a vector of the twist by
  the Chevalley involution of the dual of `N` that has the weight `x` and is killed by the
  divided powers `E_i^(r)`, so it is the image of the highest weight vector under a homomorphism
  from `Δ(x)`; the transpose of this homomorphism is an injection of `N` into the dual of
  `Δ(x)`, because the antipode is surjective and a map of `I(x)` is determined by the
  evaluations of its images.
-/

namespace QuantumGroup

namespace RestrictedUq

open DualWeylModule

section Antipode

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- In finite type the antipode of the restricted quantum group is surjective: its square is
the conjugation by `K_{2ρ}`. -/
theorem antipode_surjective (hC : C.IsFiniteType) :
    Function.Surjective (HopfAlgebra.antipode k :
      RestrictedUq (RootDatum.rootLattice C) k ζ →
        RestrictedUq (RootDatum.rootLattice C) k ζ) := fun b => by
  have hg := isPivotalElem_K_twoRho C ζ hC (k := k)
  exact ⟨HopfAlgebra.antipode k
    (HopfAlgebra.antipode k (K (RootDatum.rootLattice C) k ζ C.twoRho) * b *
      K (RootDatum.rootLattice C) k ζ C.twoRho), by
    rw [hg.antipode_antipode, ← mul_assoc, ← mul_assoc, hg.mul_antipode_cancel, one_mul,
      mul_assoc, hg.mul_antipode_cancel, mul_one]⟩

end Antipode

section Character

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ}
  {l : V →ₗ[B] B}

/-- A linear form on a representation of type 1 that kills the vectors of the weights other
than `x` transforms through the character `x` under the elements `K_μ`. -/
theorem IsTypeOne.apply_K_apply_of_forall_ne (h : IsTypeOne ρ)
    (hl : ∀ y, y ≠ x → ∀ v ∈ weightSpace ρ y, l v = 0) (μ : I →₀ ℤ) (v : V) :
    l (ρ (K (RootDatum.rootLattice C) B ζ μ) v) = ((ζ ^ C.weight x μ : Bˣ) : B) * l v := by
  refine h.induction (p := fun v => l (ρ (K (RootDatum.rootLattice C) B ζ μ) v) =
    ((ζ ^ C.weight x μ : Bˣ) : B) * l v) ?_ (fun a b ha hb => ?_) (fun y v hv => ?_) v
  · rw [map_zero, map_zero, mul_zero]
  · rw [map_add, map_add, ha, hb, map_add, mul_add]
  · rw [K_apply_of_mem_weightSpace hv μ, map_smul, smul_eq_mul]
    by_cases hy : y = x
    · rw [hy]
    · rw [hl y hy v hv, mul_zero, mul_zero]

/-- A linear form on a representation of type 1 that kills the vectors of the weights other
than `x` transforms through the character `x` under the binomial elements
`[K_i; c choose t]`. -/
theorem IsTypeOne.apply_kBinomial_apply_of_forall_ne (h : IsTypeOne ρ)
    (hl : ∀ y, y ≠ x → ∀ v ∈ weightSpace ρ y, l v = 0) (i : I) (c : ℤ) (t : ℕ) (v : V) :
    l (ρ (kBinomial (RootDatum.rootLattice C) B ζ i c t) v) =
      qBinomialInt (ζ ^ C.d i) (x i + c) t * l v := by
  refine h.induction (p := fun v => l (ρ (kBinomial (RootDatum.rootLattice C) B ζ i c t) v) =
    qBinomialInt (ζ ^ C.d i) (x i + c) t * l v) ?_ (fun a b ha hb => ?_) (fun y v hv => ?_) v
  · rw [map_zero, map_zero, mul_zero]
  · rw [map_add, map_add, ha, hb, map_add, mul_add]
  · rw [kBinomial_apply_of_mem_weightSpace hv i c t, map_smul, smul_eq_mul]
    by_cases hy : y = x
    · rw [hy]
    · rw [hl y hy v hv, mul_zero, mul_zero]

end Character

namespace DualWeylModule.CoinducedModule

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {x : I → ℤ}

/-- A map of the coinduced module transforms through the character `x` under the powers of the
elements `K_μ`. -/
theorem apply_K_pow_mul (f : CoinducedModule C B ζ x) (μ : I →₀ ℤ) (n : ℕ)
    (y : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    f.1 (K (RootDatum.rootLattice C) B ζ μ ^ n * y) =
      ((ζ ^ C.weight x μ : Bˣ) : B) ^ n * f.1 y := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, apply_K_mul, ih, pow_succ', mul_assoc]

/-- The evaluation on a submodule of type 1 of the coinduced module kills the vectors of the
weights other than `x`. -/
theorem eval_eq_zero_of_mem_weightSpace
    {N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (CoinducedModule C B ζ x)}
    {y : I → ℤ} (hy : y ≠ x) {f : N}
    (hf : f ∈ weightSpace (Algebra.lsmul B B N :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N) y) :
    eval C B ζ x (f : CoinducedModule C B ζ x) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  refine eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ C.d i) hi _ ?_ fun t => ?_
  · have h2 := congrArg (fun g : N => eval C B ζ x (g : CoinducedModule C B ζ x)) (hf i).1
    change eval C B ζ x (K (RootDatum.rootLattice C) B ζ
      ((RootDatum.rootLattice C).root i) • (f : CoinducedModule C B ζ x)) =
        eval C B ζ x ((((ζ ^ C.d i) ^ y i : Bˣ) : B) • (f : CoinducedModule C B ζ x)) at h2
    rw [eval_K_smul, map_smul, smul_eq_mul, Tilting.WeylModule.weight_root, zpow_mul,
      zpow_natCast] at h2
    exact h2.symm
  · have h2 := congrArg (fun g : N => eval C B ζ x (g : CoinducedModule C B ζ x)) ((hf i).2 t)
    change eval C B ζ x (kBinomial (RootDatum.rootLattice C) B ζ i 0 t •
      (f : CoinducedModule C B ζ x)) =
        eval C B ζ x (qBinomialInt (ζ ^ C.d i) (y i) t • (f : CoinducedModule C B ζ x)) at h2
    rw [eval_kBinomial_smul, map_smul, smul_eq_mul, add_zero] at h2
    exact h2.symm

end DualWeylModule.CoinducedModule

section Bound

open Tilting

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {x : I → ℤ}

/-- In finite type over a field of characteristic zero, a finite-dimensional submodule of
type 1 of the module coinduced from the character `x` has at most the dimension of the Weyl
module of highest weight `x`. -/
theorem finrank_le_finrank_weylModule (hC : C.IsFiniteType)
    {N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (CoinducedModule C k ζ x)}
    [Module.Finite k N]
    (h1 : IsTypeOne (Algebra.lsmul k k N :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N)) :
    Module.finrank k N ≤ Module.finrank k (WeylModule C k ζ x) := by
  classical
  set ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N :=
    Algebra.lsmul k k N with hρ
  -- the evaluation on `N`
  set ε : Module.Dual k N := CoinducedModule.eval C k ζ x ∘ₗ N.subtype.restrictScalars k with hε
  have hεapp : ∀ n : N, ε n = CoinducedModule.eval C k ζ x (n : CoinducedModule C k ζ x) :=
    fun _ => rfl
  by_cases hε0 : ε = 0
  · -- then `N = 0`
    have hN : ∀ n : N, n = 0 := fun n => Subtype.ext
      (CoinducedModule.eq_zero_of_forall_eval_smul fun u => by
        have h := hεapp (u • n)
        rw [hε0, LinearMap.zero_apply] at h
        exact h.symm)
    have : Subsingleton N := ⟨fun a b => by rw [hN a, hN b]⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  -- the evaluation has the weight `-x` in the dual of `N`
  have hεproj : ε ∘ₗ weightProj ρ x = ε := by
    refine h1.ext fun y v hv => ?_
    rw [LinearMap.comp_apply, h1.weightProj_apply_eq_ite hv x]
    split_ifs with hyx
    · rfl
    · rw [map_zero, hεapp]
      exact (CoinducedModule.eval_eq_zero_of_mem_weightSpace hyx hv).symm
  have hεw : ε ∈ weightSpace (Hopf.dualRep ρ) (-x) := by
    have h := h1.comp_weightProj_mem_weightSpace_dualRep ε x
    rwa [hεproj] at h
  -- the divided powers `F_i^(r)` kill it
  have hεF : ∀ i (r : ℕ), r ≠ 0 →
      Hopf.dualRep ρ (F (RootDatum.rootLattice C) k ζ i r) ε = 0 := by
    intro i r hr
    refine LinearMap.ext fun n => ?_
    rw [Hopf.dualRep_apply_apply, antipode_F, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.zero_apply, hεapp]
    change _ • CoinducedModule.eval C k ζ x
      ((K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i) ^ r *
        F (RootDatum.rootLattice C) k ζ i r) • (n : CoinducedModule C k ζ x)) = 0
    rw [CoinducedModule.eval_smul, CoinducedModule.apply_K_pow_mul,
      ← mul_one (F (RootDatum.rootLattice C) k ζ i r), CoinducedModule.apply_F_mul _ i hr,
      mul_zero, smul_zero]
  -- so it is the image of the highest weight vector of the Weyl module
  obtain ⟨hdom, h, hh, hhv⟩ := isDominant_and_exists_isRepHom_weylModule C ζ hC
    (ρ := (Hopf.dualRep ρ).comp (chevalley (RootDatum.rootLattice C) k ζ)) (x := x) (v := ε)
    (by
      have h := mem_weightSpace_comp_chevalley hεw
      rwa [neg_neg] at h) hε0
    (fun i r hr => by
      rw [AlgHom.comp_apply, chevalley_E]
      exact hεF i r hr)
  have := finite_weylModule C hC ζ hdom
  -- the transpose of this homomorphism is injective
  have hinj : Function.Injective h.flip := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    refine Subtype.ext (CoinducedModule.eq_zero_of_forall_eval_smul fun u => ?_)
    obtain ⟨c, rfl⟩ := antipode_surjective C ζ hC u
    have h2 := LinearMap.congr_fun (hh (chevalley (RootDatum.rootLattice C) k ζ c))
      (WeylModule.highestWeightVector C k ζ x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hhv, AlgHom.comp_apply,
      chevalley_chevalley] at h2
    have h3 := LinearMap.congr_fun h2 n
    rw [Hopf.dualRep_apply_apply, hεapp] at h3
    have h4 := LinearMap.congr_fun hn (WeylModule.action C k ζ x
      (chevalley (RootDatum.rootLattice C) k ζ c) (WeylModule.highestWeightVector C k ζ x))
    rw [LinearMap.flip_apply, LinearMap.zero_apply] at h4
    rw [h4] at h3
    exact h3.symm
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
    (le_of_eq (Subspace.dual_finrank_eq))

end Bound

end RestrictedUq

end QuantumGroup
