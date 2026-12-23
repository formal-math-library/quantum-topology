import Canon.Lemmas.MainEquivalence.NilpotentCone.NonemptyZeroSection
import Canon.Lemmas.MainEquivalence.NilpotentCone.Proofs.SectionReading

/-!
# Closed parts of the global nilpotent cone meet the zero section

A closed condition on the singularities of the stack of local systems that lies in the global
nilpotent cone and is not empty contains a point of the zero section: the multiples of a nilpotent
horizontal section degenerate to zero together with the local system.

## Main results

* `LanglandsSpectral.exists_nonempty_inter_zeroSection`
-/

universe u

open CategoryTheory Simplicial SSet CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}

/-- **A closed part of the global nilpotent cone that is not empty meets the zero section.** -/
theorem exists_nonempty_inter_zeroSection (hG : HopfAlgebra.IsReductive k H)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {N : SupportCondition (localSystems X BG)} (hcl : ∀ y, IsClosed (N y))
    (hnil : ∀ y, N y ⊆ nilpotentSupport X H η y)
    {y₀ : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌} (h₀ : (N y₀).Nonempty) :
    ∃ y, (N y ∩ zeroSectionCondition (localSystems X BG) y).Nonempty := by
  obtain ⟨σ, μ, R, hR, hσ⟩ := exists_isSectionReading X hG hη
  exact hR.exists_zeroSection_of_nonempty hG (isEquivalence_toAnimated k)
    (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1
    (isArtinStack_localSystems X hG BG η hη).2.1 hσ hcl hnil h₀

end LanglandsSpectral

end
