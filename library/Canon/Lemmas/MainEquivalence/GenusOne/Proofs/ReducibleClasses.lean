import Canon.Lemmas.MainEquivalence.Connected.ConstantReduction
import Canon.Lemmas.MainEquivalence.GenusOne.LeviClasses
import Canon.Lemmas.MainEquivalence.GenusZero.IrreducibleSystems
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StandardReductions
import Canon.Lemmas.MainEquivalence.Slice.LeviClass

/-!
# Classes with irreducible and reducible local systems

## Main result

* `SatakeTheory.MainEquivalence.two_le_curveGenus`: they exist on curves of genus at least two only.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- **In genus at most one an irreducible local system has no reducible one in its class.** -/
theorem two_le_curveGenus (hG : IsReductive k H) [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra))
    (h : A.toBunPoint.SameClass B.toBunPoint) (hA' : A.IsIrreducible) (hB' : ¬ B.IsIrreducible) :
    2 ≤ curveGenus X := by
  obtain ⟨H', _, _, π, hπ, hinj, Q, c', w, -⟩ := exists_reduction_of_not_isIrreducible hG hB hB'
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨α, hα, g, hg⟩ := exists_simpleRoot_of_not_injective hG P.toBorelTorus hπ hinj
  obtain ⟨l, hl, hlα, hlβ⟩ := exists_maximal_cocharacter hG P.toBorelTorus hα
  obtain ⟨σ, hσ, hσB⟩ := exists_levi_sameClass_of_reduction hB (hg l hl hlβ) c' w
  have hα' := (P.positiveRoots_subset hα.1).2
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  by_contra! hX
  obtain hX | hX : curveGenus X = 0 ∨ curveGenus X = 1 := by omega
  · have := subsingleton_pointDerivation_of_isIrreducible hG hX hA hA'
    exact hα' (Subsingleton.elim _ _)
  · exact not_sameClass_leviBundle hG hX hA hA' hα' hlα.ne' hσ (h.trans hσB.symm)

end SatakeTheory.MainEquivalence

end
