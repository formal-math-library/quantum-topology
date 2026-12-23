/-
Surgery presentations of ribbon graphs whose downward bands stand for their colours.
-/
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Compatible

/-!
# Surgery presentations with reversed bands

A ribbon graph whose downward bands stand for their colours has the surgery presentations of the
graph with all its bands reversed, when the link is reversed too.

## Main results

* `RefinedNotions.IsDownwardComputablePresentation.reversed`: a surgery presentation, reversed.
* `RefinedNotions.isDownwardComputablePresentation_ofReversed`: the way back.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB CGP CGP.ReversedRibbons
open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The part of a reversed graph in a set. -/
theorem partFigure_reversed (Λ : DownwardDiagram C) (N : Set (ℝ × ℝ × ℝ)) :
    partFigure Λ.reversed N =
      ((fun z => (z.1, -z.2.1, z.2.2)) '' {z ∈ Λ.figure.1 | z.1 ∈ N}, Λ.figure.2) := by
  rw [partFigure, Λ.figure_reversed]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    exact ⟨y, ⟨hy, hn⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hn⟩

omit [IsManifold I ∞ M] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image in a manifold of a figure without its colours. -/
theorem image_blank (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    Figure.image I ψ ((fun z => (z.1, z.2.1, z.2.2.1, (default : Blank))) '' F.1,
        (fun w => (w.1, Arrow.mk (𝟙 default))) '' F.2) =
      ((fun z => ⟨z.1, z.2.1, z.2.2.1, default⟩) '' (Figure.image I ψ F).1,
        (fun w => (w.1, Arrow.mk (𝟙 default))) '' (Figure.image I ψ F).2) := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · simp only [Figure.image, image_image]
  · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hw, hs⟩
    exact ⟨(w.1, w₀.2), ⟨w₀, hw₀, rfl, hs⟩, Prod.ext rfl hw.symm⟩
  · rintro ⟨_, ⟨w₀, hw₀, hw, hs⟩, rfl⟩
    exact ⟨_, ⟨w₀, hw₀, rfl⟩, rfl, hs⟩

variable {T : DownwardGraph C o}
  {w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {w' : singularCohomologyB ℤ ↥(T.reversed.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **A surgery presentation with all its bands reversed** is one of the reversed graph, for the
opposite class. -/
theorem IsDownwardComputablePresentation.reversed {Λ : DownwardDiagram C}
    {κ : Fin n → Fin Λ.shape.graph.ribbons}
    {g : Fin Λ.shape.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsDownwardComputablePresentation T w Tb φ Λ κ g) (hw : AreOpposite w w') :
    IsComputablePresentation T.reversed w' Tb.rev φ Λ.reversed κ g := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨isPresentationColouring_reverseWith T.support_reversed hw h1
    (isSurgeryPresentation_reverseWith h1.1 ?_), h3.imp id fun ⟨hn, z, hz, hp⟩ => ⟨hn, ?_⟩⟩
  · refine Eq.trans ?_ (congrArg (Figure.image I (φ ∘ sphereChart)) (partFigure_reversed Λ
      {p | ∀ i s, p ≠ Λ.shape.strand (κ i) s}).symm)
    refine Eq.trans ?_ (image_neg (φ ∘ sphereChart)
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.shape.strand (κ i) s}, Λ.figure.2)).symm
    rw [h2]
    rfl
  · obtain ⟨_, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, -⟩, rfl⟩ := (congrArg Prod.fst h2).ge hz
    exact ⟨ρ, hp⟩

/-- **A surgery presentation of a reversed graph, reversed back**, is one of the graph. -/
theorem isDownwardComputablePresentation_ofReversed
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T.reversed w' Tb φ Λ κ g) (hw : AreOpposite w w') :
    IsDownwardComputablePresentation T w Tb.rev φ (DownwardDiagram.ofReversed Λ) κ g := by
  obtain ⟨h1, h3⟩ := h
  have hκ (i : Fin n) (s : ℝ) : (DownwardDiagram.ofReversed Λ).shape.strand (κ i) s =
      Λ.strand (κ i) (1 - s) := by
    change Λ.strand (κ i) (flipParam (Λ.graph.annular (κ i)) s) = _
    rw [(h1.1.2.2.1 i).1, flipParam_true]
  have hN (p : ℝ × ℝ × ℝ) : (∀ i s, p ≠ (DownwardDiagram.ofReversed Λ).shape.strand (κ i) s) ↔
      ∀ i s, p ≠ Λ.strand (κ i) s := by
    refine forall_congr' fun i => ⟨fun h s => ?_, fun h s => (hκ i s).symm ▸ h _⟩
    have h1 := h (1 - s)
    rwa [hκ, sub_sub_cancel] at h1
  have hfig : Figure.image I (φ ∘ sphereChart)
      ({z ∈ (DownwardDiagram.ofReversed Λ).figure.1 |
        ∀ i s, z.1 ≠ (DownwardDiagram.ofReversed Λ).shape.strand (κ i) s},
        (DownwardDiagram.ofReversed Λ).figure.2) = (T.strands, T.coupons) := by
    have e : (({z ∈ (DownwardDiagram.ofReversed Λ).figure.1 |
        ∀ i s, z.1 ≠ (DownwardDiagram.ofReversed Λ).shape.strand (κ i) s},
        (DownwardDiagram.ofReversed Λ).figure.2) : Figure C) = ((fun z => (z.1, -z.2.1, z.2.2)) ''
          {z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) := by
      simp only [hN]
      rw [DownwardDiagram.figure_ofReversed]
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
      · rintro ⟨⟨y, hy, rfl⟩, hn⟩
        exact ⟨y, ⟨hy, hn⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hn⟩
    rw [e]
    refine (image_neg (φ ∘ sphereChart)
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2)).trans ?_
    rw [← h1.1.2.2.2]
    exact Prod.ext (congrArg DownwardGraph.strands T.ofReversed_reversed) rfl
  refine ⟨isPresentationColouring_reverseWith T.support_reversed.symm hw.symm h1
    (isSurgeryPresentation_reverseWith h1.1 ?_), hfig, h3.imp id fun ⟨hn, ρ, hρ⟩ =>
      ⟨hn, _, (congrArg Prod.fst hfig).le ⟨_, ⟨⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos,
        0, rfl⟩, fun i => absurd i.2 (by simp [hn])⟩, rfl⟩, hρ⟩⟩
  -- the figure of the graph without its colours
  have h4 : T.shape.figure = Figure.image I (φ ∘ sphereChart)
      ({z ∈ (DownwardDiagram.ofReversed Λ).shape.figure.1 |
        ∀ i s, z.1 ≠ (DownwardDiagram.ofReversed Λ).shape.strand (κ i) s},
        (DownwardDiagram.ofReversed Λ).shape.figure.2) := by
    rw [DownwardDiagram.figure_shape]
    refine Eq.trans ?_ ((image_blank (φ ∘ sphereChart)
      ({z ∈ (DownwardDiagram.ofReversed Λ).figure.1 |
        ∀ i s, z.1 ≠ (DownwardDiagram.ofReversed Λ).shape.strand (κ i) s},
        (DownwardDiagram.ofReversed Λ).figure.2)).symm.trans (congrArg _ (Prod.ext ?_ rfl)))
    · rw [hfig]
      rfl
    · refine Set.ext fun z => ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hn⟩
      · rintro ⟨⟨y, hy, rfl⟩, hn⟩
        exact ⟨y, ⟨hy, hn⟩, rfl⟩
  simp only [hN] at h4
  exact h4

end RefinedNotions
