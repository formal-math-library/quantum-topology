/-
Multiplicities as dimensions of spaces of homomorphisms.
-/
import Canon.Lemmas.RingTheory.CompositionMultiplicity
import Canon.QuantumGroup.QuantumAffineRestriction
import Canon.Lemmas.QuantumGroup.HighestWeight.LengthGrading
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# Multiplicities in semisimple representations

In a semisimple finite-dimensional representation the multiplicity of `L(λ)` is the dimension of
the space of homomorphisms from `L(λ)`.

## Main statements

* `Uq.multiplicity_eq_finrank_hom`.
-/

namespace QuantumGroup.Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (q : ℂˣ)
  (R : LatticeDatum C Λ)

/-- The homomorphisms from the simple highest weight module `L(λ)` to a representation `M`, a
subspace of the linear maps. -/
def homFromSimple (M : Hopf.FDRep ℂ (Uq ℂ q R)) (wt : Λ →+ ℤ) :
    Submodule ℂ (SimpleModule q R wt →ₗ[ℂ] M.V) where
  carrier := {f | Hopf.IsRepHom (Algebra.lsmul ℂ ℂ (SimpleModule q R wt)) M.ρ f}
  add_mem' := fun {f g} hf hg a => by
    rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' := fun a => by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' := fun c f hf a => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

instance (M : Hopf.FDRep ℂ (Uq ℂ q R)) : FiniteDimensional ℂ (RepModule M.ρ) :=
  inferInstanceAs (FiniteDimensional ℂ M.V)

/-- In a semisimple representation `[M : L(λ)]` is the dimension of `Hom(L(λ), M)`. -/
theorem multiplicity_eq_finrank_hom (M : Hopf.FDRep ℂ (Uq ℂ q R)) (wt : Λ →+ ℤ)
    [IsSemisimpleModule (Uq ℂ q R) (RepModule M.ρ)] :
    multiplicity q R M wt = Module.finrank ℂ (homFromSimple q R M wt) := by
  classical
  have hL : IsSimpleModule (Uq ℂ q R) (SimpleModule q R wt) := SimpleModule.isSimpleModule q R wt
  have : Module.Finite (Uq ℂ q R) (RepModule M.ρ) := Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨n, S, e₀, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (Uq ℂ q R) (RepModule M.ρ)
  let e : RepModule M.ρ ≃ₗ[Uq ℂ q R] Π j, S j := e₀.trans DFinsupp.linearEquivFunOnFintype
  have := hS
  obtain ⟨hb, ht⟩ := (exists_compositionSeries q R M).choose_spec
  rw [multiplicity, CompositionMultiplicity.chainCount_of_pi e _ hb ht]
  let h₁ : homFromSimple q R M wt ≃ₗ[ℂ] (SimpleModule q R wt →ₗ[Uq ℂ q R] RepModule M.ρ) :=
    { toFun := fun f => ⟨⟨f.1, f.1.map_add⟩, fun z u => LinearMap.congr_fun (f.2 z) u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨g.restrictScalars ℂ, fun z => LinearMap.ext fun u => map_smul g z u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let h₂ : (SimpleModule q R wt →ₗ[Uq ℂ q R] RepModule M.ρ) ≃ₗ[ℂ]
      Π j, SimpleModule q R wt →ₗ[Uq ℂ q R] S j :=
    { toFun := fun f j => (LinearMap.proj j).comp (e.toLinearMap.comp f)
      map_add' := fun f g => funext fun j => by rw [LinearMap.comp_add, LinearMap.comp_add]; rfl
      map_smul' := fun c f => funext fun j => by
        rw [LinearMap.comp_smul, LinearMap.comp_smul]; rfl
      invFun := fun g => e.symm.toLinearMap.comp (LinearMap.pi g)
      left_inv := fun f => LinearMap.ext fun u => e.symm_apply_apply (f u)
      right_inv := fun g => funext fun j => LinearMap.ext fun u =>
        congrFun (e.apply_symm_apply (fun i => g i u)) j }
  have hfin : ∀ j, FiniteDimensional ℂ (S j) := fun j =>
    FiniteDimensional.finiteDimensional_submodule ((S j).restrictScalars ℂ)
  have hone : ∀ j, (Nonempty (S j ≃ₗ[Uq ℂ q R] SimpleModule q R wt) →
      Module.finrank ℂ (SimpleModule q R wt →ₗ[Uq ℂ q R] S j) = 1) ∧
      (¬ Nonempty (S j ≃ₗ[Uq ℂ q R] SimpleModule q R wt) →
        Subsingleton (SimpleModule q R wt →ₗ[Uq ℂ q R] S j)) := fun j => by
    refine ⟨fun ⟨g⟩ => ?_, fun hn => ⟨fun f g => ?_⟩⟩
    · have : Module.finrank ℂ (Module.End (Uq ℂ q R) (S j)) = 1 :=
        ((AlgEquiv.ofBijective (Algebra.ofId ℂ (Module.End (Uq ℂ q R) (S j)))
          (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ)).toLinearEquiv.finrank_eq).symm.trans
          (Module.finrank_self ℂ)
      refine Eq.trans (LinearEquiv.finrank_eq (R := ℂ) ?_) this
      exact
        { toFun := fun f => f.comp g.toLinearMap
          map_add' := fun f f' => LinearMap.add_comp g.toLinearMap f' f
          map_smul' := fun c f => LinearMap.smul_comp c f g.toLinearMap
          invFun := fun f => f.comp g.symm.toLinearMap
          left_inv := fun f => LinearMap.ext fun u => congrArg f (g.apply_symm_apply u)
          right_inv := fun f => LinearMap.ext fun u => congrArg f (g.symm_apply_apply u) }
    · have key : ∀ h : SimpleModule q R wt →ₗ[Uq ℂ q R] S j, h = 0 := fun h =>
        (LinearMap.bijective_or_eq_zero h).resolve_left fun hb =>
          hn ⟨(LinearEquiv.ofBijective h hb).symm⟩
      rw [key f, key g]
  have hfd : ∀ j, FiniteDimensional ℂ (SimpleModule q R wt →ₗ[Uq ℂ q R] S j) := fun j => by
    by_cases h : Nonempty (S j ≃ₗ[Uq ℂ q R] SimpleModule q R wt)
    · exact Module.finite_of_finrank_eq_succ ((hone j).1 h)
    · have := (hone j).2 h
      exact Module.Finite.of_finite
  rw [(h₁.trans h₂).finrank_eq, Module.finrank_pi_fintype, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact ((hone j).1 h).symm
  · have := (hone j).2 h
    exact Module.finrank_zero_of_subsingleton.symm

end QuantumGroup.Uq
