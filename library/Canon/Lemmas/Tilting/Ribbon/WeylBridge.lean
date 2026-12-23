/-
The two models of the simple module of the generic quantum group: the quotient of the negative
part and the simple quotient of the Verma module.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTorus
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Canon.QuantumGroup.IntegralForm

/-!
# `V(n)` is the simple quotient of the Verma module, generator to generator

The crystal theory of the integrable highest weight module lives on
`QuantumGroup.IntegrableModule.RootForm C n`, a quotient of the negative part of the quantum group,
while the Weyl modules are built from `QuantumGroup.SimpleModule`, the simple quotient of the Verma
module.  For a Cartan datum of finite type the two are isomorphic as modules over the quantum
group of the root lattice datum, by an isomorphism that carries the highest weight vector of the
first to the canonical generator of the second.

## Main results

* `QuantumGroup.exists_linearEquiv_simpleModule_apply_eq`: a simple module with a highest weight
  vector `v` of weight `wt` is isomorphic to the simple quotient of the Verma module of `wt` by an
  isomorphism that sends `v` to the canonical generator.
* `QuantumGroup.IntegrableModule.RootForm.exists_linearEquiv_simpleModule`: the case of `V(n)`.
-/

namespace QuantumGroup

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {wt : Λ →+ ℤ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V] [IsScalarTower k (Uq k q R) V]

/-- A simple module with a highest weight vector `v` of weight `wt` is isomorphic to the simple
quotient of the Verma module of `wt`, by an isomorphism that sends `v` to the canonical
generator: the map from the Verma module that sends the generator to `v` is onto, and its kernel,
a maximal submodule, is the sum of the proper submodules. -/
theorem exists_linearEquiv_simpleModule_apply_eq
    (hsep : ∀ w : List I, w ≠ [] → ∃ μ, (Uq.serreDatum k q R).wt w μ ≠ 1)
    [IsSimpleModule (Uq k q R) V] {v : V} (hv : IsHighestWeightVector q R V wt v) :
    ∃ e : V ≃ₗ[Uq k q R] SimpleModule q R wt, e v = simpleVac q R wt := by
  set φ := vermaDesc hv with hφ
  have hφv : φ (vermaVac q R wt) = v := vermaDesc_vermaVac hv
  have hsurj : Function.Surjective φ := by
    rcases eq_bot_or_eq_top (LinearMap.range φ) with h | h
    · exfalso
      have hmem : v ∈ LinearMap.range φ := ⟨_, hφv⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hv.1 hmem
    · exact LinearMap.range_eq_top.mp h
  have hco : IsCoatom (LinearMap.ker φ) :=
    isSimpleModule_iff_isCoatom.mp
      ((φ.quotKerEquivOfSurjective hsurj).isSimpleModule_iff.mpr inferInstance)
  have hker : LinearMap.ker φ = VermaModuleB.maximalSubmodule q R wt := by
    rw [VermaModuleB.maximalSubmodule_eq_sSup hsep]
    rcases hco.le_iff.mp (le_sSup (show LinearMap.ker φ ∈
      {N : Submodule (Uq k q R) (VermaModuleB q R wt) | N ≠ ⊤} from hco.1)) with h | h
    · exact absurd h (sSup_ne_top hsep)
    · exact h.symm
  refine ⟨(φ.quotKerEquivOfSurjective hsurj).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker, ?_⟩
  have h1 : (φ.quotKerEquivOfSurjective hsurj).symm v =
      Submodule.Quotient.mk (vermaVac q R wt) := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk, hφv]
  show Submodule.quotEquivOfEq _ _ hker ((φ.quotKerEquivOfSurjective hsurj).symm v) = _
  rw [h1, Submodule.quotEquivOfEq_mk]
  rfl

end General

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The weight `λ` with `⟨h_i, λ⟩ = n i`, as an additive map on the root lattice, is the weight
`C.weight` of the labels `n i`. -/
theorem rootWeight_eq_weight : rootWeight C n = C.weight fun i => (n i : ℤ) := by
  refine Finsupp.addHom_ext fun i m => ?_
  have h1 : rootWeight C n (Finsupp.single i m) = m * ((C.d i : ℤ) * n i) := by
    simp [rootWeight]
  rw [h1, CartanDatum.weight_single]

/-- For a Cartan datum of finite type the module `V(n)` is the simple quotient of the Verma
module of the weight with labels `n`, by an isomorphism over the quantum group of the root
lattice datum that sends the highest weight vector to the canonical generator. -/
theorem exists_linearEquiv_simpleModule [Fintype I] (hC : C.IsFiniteType) :
    ∃ e : IntegrableModule.RootForm C n ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)]
        SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
          (C.weight fun i => (n i : ℤ)),
      e (vector C n) = simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
        (C.weight fun i => (n i : ℤ)) := by
  classical
  have hsimple : IsSimpleModule (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (IntegrableModule.RootForm C n) :=
    isSimpleModule_uqModule C n (RootDatum.rootLattice C) (rootWeight_root C n)
  have hv : IsHighestWeightVector (genericParameter ℚ) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n) (C.weight fun i => (n i : ℤ)) (vector C n) := by
    rw [← rootWeight_eq_weight]
    exact isHighestWeightVector_vector C n (RootDatum.rootLattice C) (rootWeight_root C n)
  exact exists_linearEquiv_simpleModule_apply_eq
    (Uq.serreDatum_wt_ne_one mk0_X_pow_ne_one (LatticeDatum.separates_rootLattice C hC)) hv

end IntegrableModule.RootForm

end QuantumGroup
