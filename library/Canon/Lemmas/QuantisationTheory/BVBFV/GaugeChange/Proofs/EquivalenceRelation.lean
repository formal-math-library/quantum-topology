/-
Equivalence of normalised states up to a sign is symmetric and transitive.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.Inverse

/-!
# Equivalence up to a sign is symmetric and transitive

## Main results

* `QuantisationTheory.BVBFV.AreEquivalentUpToSign.symm`
* `QuantisationTheory.BVBFV.AreEquivalentUpToSign.trans`
-/

open BVBFV FurtherNotions.BVBFVTests StatementNotions.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf₁ gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {c : ResidualBases gf} {V : Interaction n P.M ι}
  {Ψ Ψ₁ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- Two states are equivalent up to a sign when the one is equivalent to the other or to its
negative. -/
theorem areEquivalentUpToSign_iff : AreEquivalentUpToSign c gf' V Set.univ Ψ Ψ' ↔
    ∃ ε : StateRing, (ε = 1 ∨ ε = -1) ∧ ∃ u, AreEquivalentThrough c gf' V u Ψ (ε • Ψ') :=
  ⟨fun ⟨ε, u, ξ, hε, hu, _, hξ, hw, hd, h⟩ => ⟨ε, hε, u, hu, ξ, ⟨hξ, hw⟩, hd, h⟩,
    fun ⟨ε, hε, u, hu, ξ, hξ, hd, h⟩ => ⟨ε, u, ξ, hε, hu, trivial, hξ.1, hξ.2, hd, h⟩⟩

/-- **Equivalence up to a sign is transitive.** -/
theorem AreEquivalentUpToSign.trans (hn : n ≠ 0) (hΨ : IsSymmetricFunctional Ψ)
    (hΨ₁ : IsSymmetricFunctional Ψ₁) (h₁ : AreEquivalentUpToSign c gf₁ V Set.univ Ψ Ψ₁)
    (h₂ : AreEquivalentUpToSign (transportedBases c gf₁) gf' V Set.univ Ψ₁ Ψ') :
    AreEquivalentUpToSign c gf' V Set.univ Ψ Ψ' := by
  obtain ⟨ε₁, hε₁, u₁, h₁⟩ := areEquivalentUpToSign_iff.1 h₁
  obtain ⟨ε₂, hε₂, u₂, h₂⟩ := areEquivalentUpToSign_iff.1 h₂
  refine areEquivalentUpToSign_iff.2 ⟨ε₁ * ε₂, ?_, u₂ ∘ u₁, ?_⟩
  · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
  · have hs : IsSymmetricFunctional (G := (transportedBases c gf₁).gaugeData) Ψ₁ := hΨ₁
    have h₂' := h₂.smul hs ε₁
    have h := h₁.trans hn hΨ (hΨ₁.smul ε₁) h₂'
    exact (congrArg (AreEquivalentThrough c gf' V (u₂ ∘ u₁) Ψ) (smul_smul ε₁ ε₂ Ψ')).mp h

/-- **Equivalence up to a sign is symmetric**, where the boundary operator keeps the functionals
symmetric in the letters. -/
theorem AreEquivalentUpToSign.symm (hn : n ≠ 0) (hΨ : IsSymmetricFunctional Ψ)
    (hΨ' : IsSymmetricFunctional Ψ')
    (hΩ : ∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F ∈
        symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator))
    (h : AreEquivalentUpToSign c gf' V Set.univ Ψ Ψ') :
    AreEquivalentUpToSign (transportedBases c gf') gf V Set.univ Ψ' Ψ := by
  obtain ⟨ε, hε, u, h⟩ := areEquivalentUpToSign_iff.1 h
  obtain ⟨v, -, hv⟩ := h.symm hn hΨ (hΨ'.smul ε) hΩ
  have hs : IsSymmetricFunctional (G := (transportedBases c gf').gaugeData) (ε • Ψ') :=
    hΨ'.smul ε
  have h₁ := hv.smul hs ε
  have h₂ : ε • ε • Ψ' = Ψ' := by
    rw [smul_smul, show ε * ε = 1 by rcases hε with rfl | rfl <;> simp, one_smul]
  exact areEquivalentUpToSign_iff.2 ⟨ε, hε, v,
    (congrArg (AreEquivalentThrough (transportedBases c gf') gf V v · (ε • Ψ)) h₂).mp h₁⟩

end QuantisationTheory.BVBFV
