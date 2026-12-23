import Canon.Lemmas.Cluster.SeedMutation
import Canon.Lemmas.QuantumTorus.ScaledFlipRelations

/-!
# Quantum mutations between the skew fields of fractions of quantum tori

## Main results

* `Skein.QuantumTorus.FractionField.algEquiv_ext_basis`: an isomorphism is given by its values on
  the generators of a basis of the lattice.
* `Skein.QuantumTorus.FractionField.isQuantumXMutation_of_isometry`: conjugation by the quantum
  dilogarithm after a monomial isomorphism is a quantum mutation.
-/

open Cluster

namespace Skein.QuantumTorus.FractionField

variable {R : Type*} [CommRing R] [IsDomain R] {t : Rˣ}
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ} {ι : Type*}

/-- Isomorphisms of skew fields of fractions of quantum tori with an alternating form that agree on
the generators of a basis of the lattice are equal. -/
theorem algEquiv_ext_basis (hω' : ∀ x, ω' x x = 0) (b' : Module.Basis ι ℤ Λ')
    {μ ν : FractionField R t ω' ≃ₐ[R] FractionField R t ω}
    (h : ∀ i, μ (toFractionField t ω' (e t ω' (b' i))) = ν (toFractionField t ω' (e t ω' (b' i)))) :
    μ = ν := by
  have hS (x : Skein.QuantumTorus R t ω') :
      toFractionField t ω' x ∈ AlgHom.equalizer μ.toAlgHom ν.toAlgHom :=
    toFractionField_mem_of_closure _ (Set.range b') (by
      rw [← Submodule.span_int_eq_addSubgroupClosure, b'.span_eq, Submodule.top_toAddSubgroup])
      (by
        rintro _ ⟨i, rfl⟩
        refine ⟨h i, ?_⟩
        rw [(isTwisted_toFractionField_e (R := R) t ω').map_neg hω' (b' i)]
        change μ _ = ν _
        rw [map_inv₀, map_inv₀, h i]) x
  have := algHom_ext_e' (R := R) (φ := μ.toAlgHom) (ψ := ν.toAlgHom) fun x => hS (e t ω' x)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun this x

variable [Finite ι] [DecidableEq ι] {N : ℕ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι} {qk : Rˣ}

/-- An isomorphism that is conjugation by the quantum dilogarithm after a monomial isomorphism `P`
is the quantum mutation from the coordinates that `P` sends to those of the mutated basis. -/
theorem isQuantumXMutation_of_isometry (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = t ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) (P : Λ' ≃+ Λ)
    (hP : ∀ x y, ω (P x) (P y) = ω' x y) {μ : FractionField R t ω' ≃ₐ[R] FractionField R t ω}
    (hμ : ∀ x, μ (toFractionField t ω' (e t ω' x)) = toFractionField t ω (e t ω (P x)) *
      dilogRatio qk (toFractionField t ω (e t ω (b k))) (-columnFunctional b ε k (P x))) :
    IsQuantumXMutation N t d ε k qk (fun i => toFractionField t ω (e t ω (b i)))
      (fun i => toFractionField t ω' (e t ω' (P.symm (mutatedBasis b ε k i)))) μ := by
  have hA (y : Λ) : ((monomialEquiv (R := R) (q := t) P hP).symm.trans μ)
      (toFractionField t ω (e t ω y)) = μ (toFractionField t ω' (e t ω' (P.symm y))) := by
    rw [AlgEquiv.trans_apply]
    congr 1
    rw [AlgEquiv.symm_apply_eq, monomialEquiv_e, P.apply_symm_apply]
  obtain ⟨-, -, -, -, hX, -, hk, hi⟩ := isQuantumXMutation_of_conj hN hd hr hε b hb
    (μ := (monomialEquiv (R := R) (q := t) P hP).symm.trans μ) fun y => by
      rw [hA, hμ, P.apply_symm_apply]
  simp only [hA] at hk hi
  refine ⟨hN, hd, hr, hε, hX, ⟨‹Finite ι›,
    (mutatedBasis b ε k).map P.symm.toIntLinearEquiv, fun i j => ?_, fun i => rfl⟩, hk, hi⟩
  rw [← form_mutatedBasis_nsmul hd hε b hb k i j, ← hP]
  simp

end Skein.QuantumTorus.FractionField
