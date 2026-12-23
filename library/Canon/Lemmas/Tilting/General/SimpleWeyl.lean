/-
A simple Weyl module of dominant highest weight is a tilting module, in finite type.
-/
import Canon.Lemmas.Tilting.General.Costandard
import Canon.Lemmas.Tilting.WeylFiltrationWeyl

/-!
# Simple Weyl modules are tilting modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field of characteristic zero, and write `Δ(x)` for the Weyl module of highest weight `x`.

* `Tilting.exists_linearEquiv_dual_weylModule_of_isSimple`: if `Δ(y)` is the twist of `Δ(x)` by
  the Chevalley involution and `Δ(x)` is a simple module, then `Δ(x)` is isomorphic to the dual
  of `Δ(y)`.
* `Tilting.isTilting_weylModule_of_isSimple`: a Weyl module of dominant highest weight that is a
  simple module is a tilting module.

The dual of `Δ(y)` has the weights of `Δ(x)`, so a functional of weight `x` on `Δ(y)` is the
image of the highest weight vector under a homomorphism from `Δ(x)`
(`Tilting.isDominant_and_exists_isRepHom_weylModule_of_maximal`), which is injective as `Δ(x)`
is simple and bijective as the dimensions agree.  The twist of `Δ(x)` is a Weyl module by
`Tilting.exists_linearEquiv_weylModule_comp_chevalley`.
-/

universe u

namespace Tilting

open QuantumGroup Module

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- In finite type, let `x` and `y` be dominant weights such that the Weyl module of highest
weight `y` is the twist by the Chevalley involution of the Weyl module of highest weight `x`.
If the latter is a simple module, it is isomorphic to the dual of the former. -/
theorem exists_linearEquiv_dual_weylModule_of_isSimple (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y)
    (e₀ : WeylModule C k ζ y ≃ₗ[k] WeylModule C k ζ x)
    (he₀ : Hopf.IsRepHom (WeylModule.action C k ζ y)
      ((WeylModule.action C k ζ x).comp (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))
      e₀.toLinearMap)
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x),
      N = ⊥ ∨ N = ⊤) :
    ∃ e : WeylModule C k ζ x ≃ₗ[k] Module.Dual k (WeylModule C k ζ y),
      Hopf.IsRepHom (WeylModule.action C k ζ x) (Hopf.dualRep (WeylModule.action C k ζ y))
        e.toLinearMap := by
  have hfinx : Module.Finite k (WeylModule C k ζ x) := finite_weylModule C hC ζ hx
  have hfiny : Module.Finite k (WeylModule C k ζ y) := finite_weylModule C hC ζ hy
  have hTy : RestrictedUq.IsTypeOne (WeylModule.action C k ζ y) := WeylModule.isTypeOne C k ζ y
  -- the weights of the dual of `Δ(y)` are weights of `Δ(x)`, hence lie below `x`
  have hwt : ∀ z : I → ℤ,
      RestrictedUq.weightSpace (Hopf.dualRep (WeylModule.action C k ζ y)) z ≠ ⊥ →
        RestrictedUq.weightSpace (WeylModule.action C k ζ x) z ≠ ⊥ := by
    intro z hz
    have h1 := hTy.weightSpace_neg_ne_bot_of_dualRep hz
    have h2 := RestrictedUq.weightSpace_ne_bot_of_injective he₀ e₀.injective h1
    rwa [RestrictedUq.weightSpace_comp_chevalley, neg_neg] at h2
  have hmax : ∀ z : I → ℤ,
      RestrictedUq.weightSpace (Hopf.dualRep (WeylModule.action C k ζ y)) z ≠ ⊥ →
        z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x := fun z hz hzx =>
    hC.eq_of_sub_mem_closure hzx
      (WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ (hwt z hz))
  -- the dual of `Δ(y)` has a nonzero functional of weight `x`
  have hx' : RestrictedUq.weightSpace (Hopf.dualRep (WeylModule.action C k ζ y)) x ≠ ⊥ := by
    have hv : e₀.symm (WeylModule.highestWeightVector C k ζ x) ∈
        RestrictedUq.weightSpace (WeylModule.action C k ζ y) (-x) := by
      refine RestrictedUq.map_weightSpace_le he₀.symm (-x) ⟨_, ?_, rfl⟩
      rw [RestrictedUq.weightSpace_comp_chevalley, neg_neg]
      exact WeylModule.highestWeightVector_mem_weightSpace C k ζ x
    have hne : RestrictedUq.weightSpace (WeylModule.action C k ζ y) (-x) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨_, hv, fun h0 =>
        WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hx
          ((LinearEquiv.map_eq_zero_iff e₀.symm).1 h0)⟩
    intro h0
    have hfr := hTy.finrank_weightSpace_dualRep x
    rw [h0, finrank_bot] at hfr
    exact hne (Submodule.finrank_eq_zero.1 hfr.symm)
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hx'
  obtain ⟨-, f, hf, hfv⟩ :=
    isDominant_and_exists_isRepHom_weylModule_of_maximal C ζ hC hm hmax hm0
  -- the kernel of `f` is a proper submodule of the simple module `Δ(x)`
  have hinj : Function.Injective f := by
    let N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x) :=
      { carrier := {w | f w = 0}
        add_mem' := fun {a b} ha hb => by
          change f (a + b) = 0
          rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero f
        smul_mem' := fun a w hw => by
          change f (WeylModule.action C k ζ x a w) = 0
          rw [hf.apply, hw, map_zero] }
    rcases h N with hN | hN
    · exact (injective_iff_map_eq_zero f).2 fun w hw =>
        (Submodule.mem_bot _).1 (hN ▸ (show w ∈ N from hw))
    · have : WeylModule.highestWeightVector C k ζ x ∈ N := hN ▸ Submodule.mem_top
      exact absurd (hfv ▸ this : m = 0) hm0
  have hdim : finrank k (WeylModule C k ζ x) =
      finrank k (Module.Dual k (WeylModule C k ζ y)) := by
    rw [Subspace.dual_finrank_eq, e₀.finrank_eq]
  exact ⟨LinearMap.linearEquivOfInjective f hinj hdim,
    fun a => LinearMap.ext fun w => hf.apply a w⟩

/-- In finite type, a Weyl module of dominant highest weight that is a simple module is a
tilting module: it is the dual of a Weyl module of dominant highest weight. -/
theorem isTilting_weylModule_of_isSimple (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x),
      N = ⊥ ∨ N = ⊤) :
    IsTilting C k ζ (WeylModule C k ζ x) := by
  obtain ⟨y, hy, e₀, he₀⟩ := exists_linearEquiv_weylModule_comp_chevalley C ζ hC hx
  obtain ⟨e, he⟩ := exists_linearEquiv_dual_weylModule_of_isSimple C ζ hC hx hy e₀ he₀ h
  exact ⟨hasWeylFiltration_weylModule C k ζ hx,
    hasFiltration_of_linearEquiv_apply _ (i := ⟨y, hy⟩) (he.toLinearEquiv e)⟩

end Tilting
