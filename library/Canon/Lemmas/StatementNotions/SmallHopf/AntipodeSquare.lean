/-
The square of the antipode of the finite-dimensional small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# The square of the antipode of the small quantum group

It is the conjugation by the group-like element `K_μ`, where `μ` is the coweight
`G.twoRhoCoweight` of the sum of the positive roots.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The square of the antipode is the conjugation by the element of `G.twoRhoCoweight`. -/
theorem antipode_antipode (h : SmallHopf G q) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) =
      K G q G.twoRhoCoweight * h * K G q (-G.twoRhoCoweight) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  have h := RestrictedUq.antipode_antipode_eq_conj (R := G.latticeDatum) ℂ q G.twoRhoCoweight
    G.twoRhoCoweight_root a.1
  rw [antipode_coe, antipode_coe] at h
  have h' := congrArg (Ideal.Quotient.mk (kernel G q)) (Subtype.ext h :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) =
      ⟨_, RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q G.twoRhoCoweight⟩ * a *
        ⟨_, RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q (-G.twoRhoCoweight)⟩)
  rwa [map_mul, map_mul] at h'

/-- **The square of the antipode is inner.** -/
theorem exists_antipode_antipode_eq : ∃ μ : Λ →+ ℤ, ∀ h : SmallHopf G q,
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ) :=
  ⟨_, antipode_antipode⟩

end StatementNotions.SmallHopf

end
