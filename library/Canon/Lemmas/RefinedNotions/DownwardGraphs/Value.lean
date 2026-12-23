/-
The surgery invariant in the convention of its source is that of the reversed graph.
-/
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Presentation
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Recolouring

/-!
# The surgery invariant of a graph with reversed bands

The surgery invariant in which downward bands stand for their colours is the surgery invariant of
the graph with all its bands reversed, in the same colours, for the opposite class.

## Main results

* `RefinedNotions.isDownwardSurgeryValue_iff_reversed`: the two surgery invariants.
-/

open CategoryTheory Set RibbonGraphB RibbonDiagramB QuantumGroup UnrolledSl2 AlgebraicTopology CGP
open CGP.ReversedRibbons
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {r : ℕ} [NeZero r]
  {T : DownwardGraph (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {w' : singularCohomologyB ℤ ↥(T.reversed.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- The renormalised invariant with Kirby colours depends on the figure and on the recoloured
annuli. -/
theorem isKirbyColouredValue_ofReversed {n : ℕ}
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {α : Fin n → ℂ} {x : ℂ} (h : IsKirbyColouredValue r Λ κ α x) :
    IsKirbyColouredValue r (DownwardDiagram.ofReversed Λ).reversed κ α x := by
  refine h.imp_right fun ⟨v, hv, hx⟩ => ⟨v, fun V hV => ?_, hx⟩
  obtain ⟨Λ', hΛ', h'⟩ := hv V hV
  refine ⟨Λ', ?_, h'⟩
  have hs (i : Fin n) (s : ℝ) :
      (DownwardDiagram.ofReversed Λ).reversed.strand (κ i) s = Λ.strand (κ i) s :=
    congrArg (Λ.strand (κ i)) (flipParam_flipParam (Λ.graph.annular (κ i)) s)
  unfold Diagram.IsRecolouring
  rw [DownwardDiagram.figure_reversed_ofReversed]
  simp only [hs]
  exact hΛ'

/-- The surgery invariant in the convention of its source is that of the reversed graph, for a class
whose values on loops are those of `ω` on the loops run backwards. -/
theorem isDownwardSurgeryValue_iff_of_areOpposite (hw : AreOpposite w w') {x : ℂ} :
    IsDownwardSurgeryValue r T w x ↔ IsSurgeryValue r T.reversed w' x := by
  constructor
  · rintro ⟨h4, hT, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩
    have : T2Space M := hP.1.1.1.1
    exact ⟨h4, (isDownwardCompatible_iff hw).1 hT, n, L.reverse, Tb.rev, φ, Λ.reversed, κ, g, α, v,
      hP.reversed hw, hα, isDownwardKirbyColouredValue_iff.1 hv, by rw [linkingMatrix_rev]⟩
  · rintro ⟨h4, hT, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩
    have : T2Space M := hP.1.1.1.1
    exact ⟨h4, (isDownwardCompatible_iff hw).2 hT, n, L.reverse, Tb.rev, φ, .ofReversed Λ, κ, g, α,
      v, isDownwardComputablePresentation_ofReversed hP hw, hα,
      isDownwardKirbyColouredValue_iff.2 (isKirbyColouredValue_ofReversed hv),
      by rw [linkingMatrix_rev]⟩

/-- **The surgery invariant in the convention of its source.** The values `N(M, T, ω)` with downward
bands for the colours are the values of `CGP.IsSurgeryValue` on the graph with all its bands
reversed, in the same colours, for the class `-ω`. -/
theorem isDownwardSurgeryValue_iff_reversed (T : DownwardGraph (WeightModuleB r) o)
    {ι : C(↥(T.reversed.support)ᶜ, ↥(T.shape.support)ᶜ)} (hι : ∀ y, (ι y : M) = y)
    (w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    IsDownwardSurgeryValue r T w x ↔ CGP.IsSurgeryValue r T.reversed
      (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x :=
  isDownwardSurgeryValue_iff_of_areOpposite (areOpposite_neg_map hι)

end RefinedNotions
