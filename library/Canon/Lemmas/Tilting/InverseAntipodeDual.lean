import Canon.Lemmas.Tilting.PivotalElement
import Canon.Tilting.Basic

/-!
# The two dual representations

A Hopf algebra acts on the linear functionals of a representation through its antipode or through
the inverse of the antipode.  With a pivotal element, such as `K_{2ρ}` in the restricted quantum
group of a Cartan datum of finite type, the two representations are isomorphic.  So a dual Weyl
filtration may be defined with either of them.

## Main results

* `Hopf.IsPivotalElem.exists_dual_equiv`: the isomorphism, for a Hopf algebra with a pivotal
  element.
* `QuantumGroup.RestrictedUq.exists_dual_equiv`: the isomorphism for the restricted quantum group.
* `Tilting.hasDualWeylFiltration_iff`: dual Weyl filtrations by either dual.
-/

open HopfAlgebra

namespace Hopf

variable {k A V : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]

/-- The dual of a representation of a Hopf algebra with a pivotal element, on which the algebra acts
through the antipode, is isomorphic to the one on which it acts through the inverse `S'` of the
antipode. -/
theorem IsPivotalElem.exists_dual_equiv {g : A} (hg : IsPivotalElem k g)
    (ρ : A →ₐ[k] Module.End k V) {S' : A → A} (hS' : ∀ x, antipode k (S' x) = x) :
    ∃ e : Module.Dual k V ≃ₗ[k] Module.Dual k V, ∀ (x : A) (φ : Module.Dual k V),
      e (φ ∘ₗ ρ (antipode k x)) = e φ ∘ₗ ρ (S' x) := by
  have h₁ : ρ g ∘ₗ ρ (antipode k g) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, hg.isGroupLikeElem.mul_antipode_cancel, map_one]
    rfl
  have h₂ : ρ (antipode k g) ∘ₗ ρ g = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, hg.isGroupLikeElem.antipode_mul_cancel, map_one]
    rfl
  refine ⟨(LinearEquiv.ofLinearMap (ρ g) (ρ (antipode k g)) h₁ h₂).dualMap, fun x φ => ?_⟩
  have h : antipode k x * g = g * S' x := by
    conv_lhs => rw [← hS' x, hg.antipode_antipode, mul_assoc,
      hg.isGroupLikeElem.antipode_mul_cancel, mul_one]
  refine LinearMap.ext fun v => congrArg φ ?_
  exact LinearMap.congr_fun ((map_mul ρ _ _).symm.trans ((congrArg ρ h).trans (map_mul ρ _ _))) v

end Hopf

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k V : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  [AddCommGroup V] [Module k V]

/-- The two actions of the restricted quantum group on the functionals of a representation, through
the antipode and through its inverse `S'`, give isomorphic representations. -/
theorem exists_dual_equiv (hC : C.IsFiniteType)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    {S' : RestrictedUq (RootDatum.rootLattice C) k ζ → RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hS' : ∀ x, antipode k (S' x) = x) :
    ∃ e : Module.Dual k V ≃ₗ[k] Module.Dual k V,
      ∀ (x : RestrictedUq (RootDatum.rootLattice C) k ζ) (φ : Module.Dual k V),
        e (φ ∘ₗ ρ (antipode k x)) = e φ ∘ₗ ρ (S' x) :=
  (isPivotalElem_K_twoRho C ζ hC).exists_dual_equiv ρ hS'

end RestrictedUq

end QuantumGroup

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k V : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]

/-- A module is the dual of a Weyl module exactly when it is isomorphic to the module of the
functionals, on which the algebra acts through the antipode or through its inverse. -/
theorem nonempty_linearEquiv_dualWeylModule_iff (hC : C.IsFiniteType)
    {S' : RestrictedUq (RootDatum.rootLattice C) k ζ → RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hS' : (∀ u, S' u = antipode k u) ∨ ∀ u, antipode k (S' u) = u) (x : I → ℤ) :
    Nonempty (V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] DualWeylModule C k ζ x) ↔
      ∃ e : V ≃+ Module.Dual k (WeylModule C k ζ x), ∀ u v w, e (u • v) w = e v (S' u • w) := by
  obtain ⟨E, hE⟩ : ∃ E : Module.Dual k (WeylModule C k ζ x) ≃ₗ[k]
      Module.Dual k (WeylModule C k ζ x), ∀ u φ,
        E (φ ∘ₗ WeylModule.action C k ζ x (antipode k u)) =
          E φ ∘ₗ WeylModule.action C k ζ x (S' u) := by
    rcases hS' with h | h
    · exact ⟨.refl k _, fun u φ => by rw [h]; rfl⟩
    · exact RestrictedUq.exists_dual_equiv C ζ hC _ h
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toAddEquiv.trans E.toAddEquiv, fun u v w => ?_⟩
    exact LinearMap.congr_fun ((congrArg E (e.map_smul u v)).trans (hE u (e v))) w
  · rintro ⟨e, he⟩
    refine ⟨{ e.trans E.symm.toAddEquiv with map_smul' := fun u v => ?_ }⟩
    refine E.injective ((E.apply_symm_apply _).trans (Eq.trans ?_ (hE u (E.symm (e v))).symm))
    rw [E.apply_symm_apply]
    exact LinearMap.ext (he u v)

/-- **The two dual Weyl filtrations agree.**  A module has a dual Weyl filtration exactly when it
has a finite chain of submodules whose quotients are the modules of functionals on Weyl modules of
dominant highest weights, on which the algebra acts through the antipode or, just as well, through
its inverse. -/
theorem hasDualWeylFiltration_iff (hC : C.IsFiniteType)
    {S' : RestrictedUq (RootDatum.rootLattice C) k ζ → RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hS' : (∀ u, S' u = antipode k u) ∨ ∀ u, antipode k (S' u) = u) :
    HasDualWeylFiltration C k ζ V ↔
      ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V),
        F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ Monotone F ∧ ∀ j : Fin n, ∃ x : I → ℤ, C.IsDominant x ∧
          ∃ e : (F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ)) ≃+
              Module.Dual k (WeylModule C k ζ x),
            ∀ u v w, e (u • v) w = e v (S' u • w) := by
  refine exists_congr fun n => exists_congr fun F => and_congr_right' (and_congr_right'
    (and_congr Fin.monotone_iff_le_succ.symm (forall_congr' fun j => ?_)))
  exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, (nonempty_linearEquiv_dualWeylModule_iff hC hS' x.1).1 h⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (nonempty_linearEquiv_dualWeylModule_iff hC hS' x).2 h⟩⟩

end Tilting
