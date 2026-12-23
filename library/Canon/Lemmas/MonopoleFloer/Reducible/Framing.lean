/-
Orientations of reducible critical points.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PointOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators

/-!
# Framings at reducible critical points

The extended Hessian of a non-degenerate critical point on the boundary of the blow-up has no
imaginary eigenvalue.  So the operator on the cylinder that orients the critical point has a
framing.

## Main result

* `MonopoleFloer.exists_isFraming_endOperator_reducible`: the framing.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace MonopoleFloer

section Operators

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The operators that orient a non-degenerate reducible critical point converge, and the late limit
has no imaginary eigenvalue. -/
private theorem exists_isConvergingTerm
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {c : BlownUp Y}
    (hc : IsNondegenerate he u q c) (hr : c.radius = 0) :
    ∃ (hT : SolvableOperator (freeOperator hn)) (K₀ K₁ K₀' K₁' : End ℝ (FrameFields he SpinorPair))
      (K K' : ℝ → End ℝ (FrameFields he SpinorPair)), IsConvergingTerm hT K₀ K₁ K₀' K₁' K K' ∧
      (∀ τ x y, FurtherProofs.InstantonKnot.IsWeakEigenvector (-freeOperator hn + K₁') 0 τ x y →
        x = 0 ∧ y = 0) ∧
      ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q
        (Real.smoothTransition (-t)) c (extendedSection.symm ⇑v)) =
          ⇑(K t v - freeOperator hn v) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨B, hB, hBv, hgap⟩ := exists_reducibleTerm hu hu0 hn hq hT hc
  have hz {w : Extended Y} (hw : IsSmoothExtended w) (h : tripleField e hw = 0) : w = 0 :=
    extendedSection.map_eq_zero_iff.1 (congrArg DFunLike.coe h)
  obtain ⟨K₀, K₁, K₀', K₁', K, K', h1, h2, h3, -⟩ := exists_isConvergingTerm_of_mem_adjointableTerms
    hu hu0 hT hB hBv fun w w' μ hw hw' h1 h2 => by
      obtain ⟨h3, h4⟩ := hgap (tripleField e hw) (tripleField e hw') μ
        (DFunLike.coe_injective ((hBv w _ rfl).symm.trans
          ((congrArg extendedSection h1).trans (map_smul _ _ _))))
        (DFunLike.coe_injective ((hBv w' _ rfl).symm.trans
          ((congrArg extendedSection h2).trans (map_smul _ _ _))))
      exact ⟨hz hw h3, hz hw' h4⟩
  exact ⟨hT, K₀, K₁, K₀', K₁', K, K', h1, h2, h3⟩

/-- The framing for the data of a slice. -/
private theorem exists_isFraming_datum {D : SliceDatum} {c : BlownUp D.Slice}
    (hc : IsNondegenerate D.isLocalFrameOn D.field D.perturbation c) (hr : c.radius = 0) :
    ∃ b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      b.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) := by
  obtain ⟨hT, K₀, K₁, K₀', K₁', K, K', h, hgap, hK⟩ := exists_isConvergingTerm D.contMDiff_field
    D.field_ne_zero D.isTame (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero) hc hr
  exact SliceDatum.exists_isFraming h hgap hK

end Operators

/-- **The operator of a non-degenerate reducible critical point has a framing.** -/
theorem exists_isFraming_endOperator_reducible {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [i : MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {c : BlownUp Y} (hc : IsNondegenerate he u q c) (hr : c.radius = 0) :
    ∃ b : SingularInstanton.Border (ExtendedPath Y) (ExtendedPath Y),
      b.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) := by
  obtain rfl : i = borel Y := BorelSpace.measurable_eq
  exact exists_isFraming_datum
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hc hr

end MonopoleFloer
