/-
The central operators of the Weyl modules: existence, naturality and the values on vectors of
maximal weight.
-/
import Canon.Lemmas.Tilting.Linkage.CentralMaximal

/-!
# The central operator of a Weyl module

For a Cartan datum of finite type, a unit `s` of a field of characteristic zero and a dominant
weight `ν`, the partial trace over the Weyl module `Δ(ν)` of the double braiding is a family of
endomorphisms of the finite-dimensional representations of the restricted quantum group at
`q = s ^ D` that commutes with the homomorphisms between representations of type 1 and
multiplies every vector of weight `x` of such a representation with no weight above `x` by

`χ_ν(x) = ∑_μ dim Δ(ν)_μ · s ^ (2 D (μ, x + ρ))`

(`Tilting.exists_central_operator`).  It takes the place of the action of the central element
that the Drinfel'd map attaches to the quantum trace of `Δ(ν)`.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- For every dominant weight `ν` there is a natural endomorphism `z` of the
finite-dimensional representations of type 1 (the partial trace over the Weyl module `Δ(ν)`
of the double braiding) which multiplies every vector of weight `x` of a representation with
no weight above `x` by `χ_ν(x) = ∑_μ dim Δ(ν)_μ · s ^ (2 D (μ, x + ρ))`. -/
theorem exists_central_operator (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν) :
    ∃ z : ∀ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)), M ⟶ M,
      (∀ (M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))
        (f : M ⟶ N), RestrictedUq.IsTypeOne M.ρ → RestrictedUq.IsTypeOne N.ρ →
          z M ≫ f = f ≫ z N) ∧
      ∀ (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
        RestrictedUq.IsTypeOne M.ρ → ∀ (x : I → ℤ) (m : M.V),
        m ∈ RestrictedUq.weightSpace M.ρ x →
        (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
          y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x) →
        (z M).1 m = (∑ᶠ μ : I → ℤ,
          (Module.finrank k
            (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) *
            ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k)) • m := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hW := isTypeOne_weylObj C s hC hν
  refine ⟨fun M => centralOperator C s hC w (weylObj C s hC hν) M,
    fun M N f hM hN => centralOperator_naturality C s hC hw hW hM hN f,
    fun M hM x m hm hmax => ?_⟩
  rw [centralOperator_apply_of_maximal C s hC hw hW hM hm hmax]
  congr 1
  refine finsum_congr fun μ => ?_
  rw [finrank_weightSpace_weylObj]

end Tilting
