/-
Uniform lifting of weight vectors through tensor products of a Weyl module with a twisted Weyl
module.
-/
import Canon.Lemmas.Tilting.Ribbon.QuotientPresentation

/-!
# Uniform lifting of weight vectors

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero, `ζ` a unit of `k`
and `x` a dominant weight.  For a finite set `Ω` of weights there is one dominant weight `a`
such that every vector of weight `x` of every finite-dimensional module of type 1 with weights
in `Ω` is the image of the tensor of the two generators under a homomorphism from
`Δ(a + x) ⊗ Δ(a)^ω`, the tensor product of a Weyl module with the twist of a Weyl module by the
Chevalley involution (`Tilting.exists_forall_isRepHom_tensorRep_weylModule`).

The weight `a` has all coordinates equal to a bound `N` of the numbers `ω i - x i`, `ω ∈ Ω`:
then `x + r α_i` is not in `Ω` for `r > N`, so the divided powers `E_i^(r)`, `r > N`, kill the
vectors of weight `x`, and `Tilting.exists_isRepHom_tensorRep_weylModule_of_E_apply_eq_zero`
applies.
-/

universe u

namespace Tilting

open QuantumGroup TensorProduct

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a dominant weight `x` and a finite set `Ω` of weights there is a dominant weight `a`
such that every vector of weight `x` of a finite-dimensional module of type 1 with weights in
`Ω` is the image of the tensor of the two highest weight vectors under a homomorphism from the
tensor product of the Weyl module `Δ(a + x)` with the twist of the Weyl module `Δ(a)` by the
Chevalley involution. -/
theorem exists_forall_isRepHom_tensorRep_weylModule (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) (Ω : Finset (I → ℤ)) :
    ∃ a : I → ℤ, C.IsDominant a ∧
      ∀ (B : Type*) [AddCommGroup B] [Module k B] [Module.Finite k B]
        (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B),
        RestrictedUq.IsTypeOne σ →
        (∀ z : I → ℤ, RestrictedUq.weightSpace σ z ≠ ⊥ → z ∈ Ω) →
        ∀ m ∈ RestrictedUq.weightSpace σ x,
          ∃ φ : WeylModule C k ζ (a + x) ⊗[k] WeylModule C k ζ a →ₗ[k] B,
            Hopf.IsRepHom (Hopf.tensorRep (WeylModule.action C k ζ (a + x))
              ((WeylModule.action C k ζ a).comp
                (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))) σ φ ∧
            φ (WeylModule.highestWeightVector C k ζ (a + x) ⊗ₜ
              WeylModule.highestWeightVector C k ζ a) = m := by
  classical
  set N : ℕ := Ω.sup fun ω => Finset.univ.sup fun i => (ω i - x i).toNat with hN
  have hNle : ∀ ω ∈ Ω, ∀ i, (ω i - x i).toNat ≤ N := fun ω hω i =>
    le_trans (Finset.le_sup (f := fun i => (ω i - x i).toNat) (Finset.mem_univ i))
      (Finset.le_sup (f := fun ω => Finset.univ.sup fun i => (ω i - x i).toNat) hω)
  have ha : C.IsDominant fun _ : I => (N : ℤ) := fun _ => Int.natCast_nonneg N
  have hb : C.IsDominant ((fun _ : I => (N : ℤ)) + x) := fun i =>
    add_nonneg (Int.natCast_nonneg N) (hx i)
  refine ⟨fun _ => (N : ℤ), ha, fun B _ _ _ σ hσ hΩ m hm => ?_⟩
  refine exists_isRepHom_tensorRep_weylModule_of_E_apply_eq_zero C hC ζ hσ hm ha hb
    fun i r hr => ?_
  by_contra hne
  have hmem := RestrictedUq.E_apply_mem_weightSpace_add hm i r
  have hω := hΩ _ ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hne⟩)
  have hle := hNle _ hω i
  simp only [C.cartan_diag] at hle
  have hr' : (N : ℤ) < r := hr
  omega

end Tilting
