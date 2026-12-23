import Canon.Jacobi.ChordSubstitution.Coefficients

/-!
# Series of Jacobi diagrams on the circle with changed coefficients

## Main results

* `StatementNotions.circleSeriesBaseChange_eq_iff`: in every degree a combination of diagrams goes to
  the combination of the same diagrams with the images of the coefficients.
-/

noncomputable section

namespace StatementNotions

open Jacobi SkeinStructure.LoopExpansion

variable {R S : Type*} [CommRing R] [CommRing S] [Invertible (2 : R)] [Invertible (2 : S)]
  (φ : R →+* S)

/-- **The change of coefficients of a series of Jacobi diagrams on the circle**: in every degree, and
for every way to write the term as a combination of diagrams, it is the combination of the same
diagrams with the images of the coefficients. -/
theorem circleSeriesBaseChange_eq_iff
    {x : GradedCompletion (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle)}
    {y : GradedCompletion (TangleSpace.degreePart S fun _ : Unit => SiteKind.circle)} :
    circleSeriesBaseChange φ x = y ↔ ∀ (d : ℕ) (c : TangleDiagram Unit →₀ R),
      GradedCompletion.component _ d x = c.sum (fun D r => r • TangleSpace.of R _ D) →
        GradedCompletion.component _ d y = c.sum fun D r => φ r • TangleSpace.of S _ D := by
  have key : ∀ d (c : TangleDiagram Unit →₀ R),
      GradedCompletion.component _ d x = c.sum (fun D r => r • TangleSpace.of R _ D) →
        GradedCompletion.component _ d (circleSeriesBaseChange φ x) =
          c.sum fun D r => φ r • TangleSpace.of S _ D := fun d c h => by
    rw [show GradedCompletion.component _ d (circleSeriesBaseChange φ x) =
      baseChange φ _ (GradedCompletion.component _ d x) by simp [circleSeriesBaseChange], h,
      map_finsuppSum]
    simp only [map_smulₛₗ, baseChange_of]
  refine ⟨fun h d c hc => h ▸ key d c hc, fun h => GradedCompletion.ext fun d => ?_⟩
  have hx : GradedCompletion.component _ d x ∈
      Submodule.span R (Set.range (TangleSpace.of R fun _ : Unit => SiteKind.circle)) := by
    generalize GradedCompletion.component _ d x = a
    induction a using TangleSpace.induction_on with
    | h0 => exact zero_mem _
    | hof D => exact Submodule.subset_span ⟨D, rfl⟩
    | hadd a b ha hb => exact add_mem ha hb
    | hsmul r a ha => exact Submodule.smul_mem _ r ha
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  rw [key d c hc.symm, h d c hc.symm]

end StatementNotions

end
