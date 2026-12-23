/-
The bracelet of an integer lamination in both descriptions.
-/
import Canon.Lemmas.Links5.Proofs.TautBracelet.Class
import Canon.Lemmas.Links5.Proofs.TautBracelet.Simple
import Canon.Lemmas.FurtherNotions.Bracelet.TautExists

/-!
# The bracelet of an integer lamination

`MarkedSurface.bracelet` makes the bracelet of an integer lamination from Chebyshev polynomials and
`FurtherNotions.IsLaminationBracelet` from taut loops whose holonomies are powers.  On a compact
oriented surface both are the same.

* `Links5.isLaminationBracelet_iff`: the agreement.
-/

open MarkedSurface FurtherNotions
open scoped Manifold ContDiff

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S} [T2Space S]
  [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]

/-- **The two bracelets of an integer lamination agree**: the product over its loops and arcs of the
classes of taut loops and of powers is the product of Chebyshev polynomials and of powers. -/
theorem isLaminationBracelet_iff (o : Manifold.Orientation (𝓡∂ 2) S)
    {μ : IntegerLamination (𝓡∂ 2) S P} {x : SkeinAlgebra (P : Set S)} :
    IsLaminationBracelet μ x ↔
      x = bracelet (P : Set S) (∑ p ∈ μ.pairs, Finsupp.single p.2.support (p.1 : ℕ)) := by
  refine ⟨eq_bracelet_of_isLaminationBracelet o, ?_⟩
  rintro rfl
  refine ⟨fun p => bracelet (P : Set S) (Finsupp.single p.2.support (p.1 : ℕ)), fun p hp => ?_,
    bracelet_sum_single (SharedLemmasB.exists_integerLamination_iff.1 ⟨μ, rfl⟩).2.1⟩
  obtain h | h : p.2.IsArc ∨ p.2.IsLoop := by
    have := μ.connected p hp
    simp only [CurveDiagram.Connected, CurveDiagram.IsArc, CurveDiagram.IsLoop] at *
    omega
  · exact Or.inr ⟨h, bracelet_single_of_isArc h p.1.pos⟩
  · obtain ⟨D, hD⟩ := Bracelet.exists_isTautBracelet o h
      (isSimple_of_isIrreducible h (μ.isIrreducible p hp)) p.1.pos
    exact Or.inl ⟨D, hD, (mk_eq_bracelet_of_isTautBracelet o hD).symm⟩

end Links5
