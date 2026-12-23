import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer
import Canon.Bridge.Proofs.QuantumGroup.TiltingEquivalence
import Canon.Lemmas.SharedLemmasB.Proofs.CartanFiniteType
import Canon.Other.Proofs.QuantumGroup.Tilting

/-!
# Tilting modules of the specialised Lusztig form

The proofs use modules over `Canon.LusztigSpecialisation`, the official definitions modules over the
restricted quantum group `QuantumGroup.RestrictedUq`. The two algebras are isomorphic by
`QuantumGroup.RestrictedUq.otherEquiv`, and on a space on which they act alike the Weyl filtrations,
the tilting modules and the indecomposable tilting modules of a given highest weight are the same.

## Main results

* `Published3.Links.hasWeylFiltration_iff`, `Published3.Links.isTilting_iff`.
* `Published3.Links.isIndecomposableTilting_iff`: for a Cartan datum of finite type and a module of
  type 1.
-/

universe u

open QuantumGroup CategoryTheory

namespace Published3.Links

section Modules

variable {I : Type} (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V]
  (h : ∀ (u : RestrictedUq (RootDatum.rootLattice C) k ζ) (v : V),
    RestrictedUq.otherEquiv C k ζ u • v = u • v)

include h

/-- On a space on which the two algebras act alike, a Weyl filtration for the one is a Weyl
filtration for the other. -/
theorem hasWeylFiltration_iff :
    Canon.LusztigSpecialisation.HasWeylFiltration C.toOther ζ V ↔
      Tilting.HasWeylFiltration C k ζ V :=
  (Tilting.hasWeylFiltration_iff_other C ζ h).symm

/-- On a space on which the two algebras act alike, the tilting modules are the same. -/
theorem isTilting_iff :
    Canon.LusztigSpecialisation.IsTilting C.toOther ζ V ↔ Tilting.IsTilting C k ζ V :=
  (Tilting.isTilting_iff_other C ζ h).symm

end Modules

section Indecomposable

variable {I : Type} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [CharZero k]
  [Algebra ℚ k] (ζ : kˣ) (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))

omit [Fintype I] in
/-- A representation is indecomposable, that is, its only idempotent endomorphisms are `0` and the
identity, exactly when the module of the other algebra on its space has no proper direct
summand. -/
private theorem isIndecomposableModule_iff :
    Canon.IsIndecomposableModule (Canon.LusztigSpecialisation C.toOther ζ)
        ((RestrictedUq.otherFunctor C ζ).obj M) ↔
      Nontrivial M.V ∧ ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M := by
  set X := (RestrictedUq.otherFunctor C ζ).obj M
  have hact : ∀ (u : RestrictedUq (RootDatum.rootLattice C) k ζ) (v : M.V),
      RestrictedUq.otherEquiv C k ζ u • (show X from v) = M.ρ u v := fun u v =>
    DFunLike.congr_fun (RestrictedUq.otherFunctor_obj_action C ζ M u) v
  refine and_congr Iff.rfl ⟨fun h e he => ?_, fun h p q hpq => ?_⟩
  · let f : X →ₗ[Canon.LusztigSpecialisation C.toOther ζ] X :=
      { e.1.toAddHom with
        map_smul' := fun a v => by
          obtain ⟨u, rfl⟩ := (RestrictedUq.otherEquiv C k ζ).surjective a
          exact (congrArg e.1 (hact u v)).trans
            ((LinearMap.congr_fun (e.2 u) v).trans (hact u (e.1 v)).symm) }
    have hf : IsIdempotentElem f := LinearMap.ext fun v =>
      LinearMap.congr_fun (congrArg Subtype.val he) v
    rcases h _ _ (LinearMap.IsIdempotentElem.isCompl hf) with h₀ | h₀
    · left
      exact Hopf.FDRep.hom_ext (LinearMap.ext fun v =>
        LinearMap.congr_fun (LinearMap.range_eq_bot.1 h₀) v)
    · right
      refine Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_)
      exact LinearMap.ker_eq_bot.1 h₀ (LinearMap.congr_fun (congrArg Subtype.val he) v)
  · let f := p.projection q hpq
    have hf : IsIdempotentElem f := Submodule.isIdempotentElem_projection hpq
    let e : M ⟶ M := ⟨f.restrictScalars k, fun u => LinearMap.ext fun v =>
      (congrArg f (hact u v).symm).trans ((map_smul f _ _).trans (hact u (f v)))⟩
    have he : e ≫ e = e := Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hf v)
    rcases h e he with h₀ | h₀
    · left
      rw [← Submodule.range_projection hpq]
      exact LinearMap.range_eq_bot.2 (LinearMap.ext fun v =>
        LinearMap.congr_fun (congrArg Subtype.val h₀) v)
    · right
      rw [← Submodule.ker_projection hpq]
      exact LinearMap.ker_eq_bot.2 fun v w hvw =>
        (LinearMap.congr_fun (congrArg Subtype.val h₀) v).symm.trans
          (hvw.trans (LinearMap.congr_fun (congrArg Subtype.val h₀) w))

/-- For a Cartan datum of finite type, a representation `M` of the restricted quantum group is an
indecomposable tilting module of highest weight `n` exactly when it is of type 1 and the module of
`Canon.LusztigSpecialisation` on its space satisfies
`Canon.LusztigSpecialisation.IsHighestWeightTilting`. -/
theorem isIndecomposableTilting_iff (hC : C.IsFiniteType) (n : I → ℕ) :
    Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ ((RestrictedUq.otherFunctor C ζ).obj M) ∧
        Canon.LusztigSpecialisation.IsHighestWeightTilting C.toOther ζ
          ((RestrictedUq.otherFunctor C ζ).obj M) n ↔
      Tilting.IsIndecomposableTilting C ζ (fun i => (n i : ℤ)) M := by
  have hw : ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y =
      Canon.LusztigSpecialisation.weightSpace C.toOther ζ
        ((RestrictedUq.otherFunctor C ζ).obj M) y := fun y => by
    rw [← RestrictedUq.weightSpace_otherRep]
    congr 1
    exact (AlgHom.ext fun u => RestrictedUq.otherFunctor_obj_action C ζ M u).symm
  have hg : Canon.LusztigSpecialisation.IsGreatestWeight C.toOther ζ
      ((RestrictedUq.otherFunctor C ζ).obj M) (fun i => (n i : ℤ)) ↔
      RestrictedUq.weightSpace M.ρ (fun i => (n i : ℤ)) ≠ ⊥ ∧
        ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
          (fun i => (n i : ℤ)) - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
    simp only [hw, Canon.LusztigSpecialisation.IsGreatestWeight, C.mem_closure_range_simpleRoot_iff,
      C.rootHom_weightLattice_toOther]
    refine (and_iff_right (C.isFiniteType_toOther hC)).trans
      (and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ => ?_)
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, by rw [e]; abel⟩
    · rintro ⟨β, hβ, e⟩
      exact ⟨Finsupp.equivFunOnFinite.symm β, hβ, by
        rw [Finsupp.coe_equivFunOnFinite_symm, ← e]; abel⟩
  rw [Tilting.IsIndecomposableTilting, ← hg, ← isIndecomposableModule_iff,
    Tilting.isTilting_iff_otherFunctor]
  exact and_assoc.symm

end Indecomposable

end Published3.Links
