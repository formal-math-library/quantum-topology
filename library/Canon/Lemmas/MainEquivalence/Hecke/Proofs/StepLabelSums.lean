import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SlicePoles

/-!
# Sums over the points of a chain

## Main results

* `MainEquivalence.sum_stepLabel`: sums over the points of a chain over an operation are sums over
  their labels.
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands LanglandsTheory.Hecke LanglandsStatement

namespace MainEquivalence

/-- Sums over the punctured points of a chain over an operation. -/
theorem sum_stepLabel {σ : ModuleOperation.{u + 1}} {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (N : GlobalNode σ) (v : (curveFibre X G σ).obj) (p : Fin σ.tgt.size → ℤ) :
    ∑ s, p (stepLabel N v s) = ∑ᶠ t ∈ N.punctured, p t := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_set_coe_eq_finsum_mem]
  obtain ⟨v, rfl⟩ := v
  have h : (nodeAt (⟨v, rfl⟩ : (curveFibre X G _).obj) N).punctured = N.punctured :=
    congrArg GlobalNode.punctured (GlobalNode.lift_id N)
  exact finsum_eq_of_bijective (fun s ↦ ⟨s.down.1, h ▸ s.down.2⟩)
    ((Equiv.setCongr h).bijective.comp Equiv.ulift.bijective) fun s ↦ rfl

end MainEquivalence
