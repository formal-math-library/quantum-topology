import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation

/-!
# Open subsets of vector spaces

In the preferred charts the inclusion of an open subset of a vector space has the identity as its
differential, so an open subset inherits a constant orientation.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of the inclusion of an open subset of a vector space is the identity. -/
theorem mfderiv_opens_val (U : TopologicalSpace.Opens E) (x : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x = ContinuousLinearMap.id ℝ E := by
  refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : (fun y => ((chartAt E x).symm y : E)) =ᶠ[nhds (x : E)] id := by
    simpa [Function.comp_def, chartAt_self_eq] using
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) U (x := x)).symm
  refine ((hasFDerivAt_id (x : E)).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h

/-- An open subset of an oriented vector space has the same orientation at every point. -/
theorem ManifoldOrientation.restrict_ofVectorSpace_orient [FiniteDimensional ℝ E]
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) (U : TopologicalSpace.Opens E) (x : U) :
    ((ManifoldOrientation.ofVectorSpace o).restrict U).orient x = o := by
  have h := ManifoldOrientation.isOrientationPreserving_restrict
    (ManifoldOrientation.ofVectorSpace o) U x
  rw [show differential 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x =
    ContinuousLinearMap.id ℝ E from mfderiv_opens_val U x] at h
  exact (preservesOrientation_id _).unique h

end Port

end
