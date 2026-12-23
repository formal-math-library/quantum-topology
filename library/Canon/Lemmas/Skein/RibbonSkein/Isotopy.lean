/-
Invariants of isotopy of ribbon graphs in a manifold.
-/
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.FamilyPieces
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Invariants of isotopy of ribbon graphs in a manifold

Isotopic ribbon graphs have the same colours of ribbons and coupons, and both have a point or
neither has.

## Main results

* `RibbonGraphB.ManifoldFigure.colours`: the colours of the ribbons of a figure in a manifold.
* `RibbonGraphB.ManifoldFigure.points`: the set of points of a figure in a manifold.
* `RibbonSkein.EmbeddedRibbonGraph.support_eq_points`: the points of a graph are those of its
  figure.
* `RibbonSkein.EmbeddedRibbonGraph.Isotopic.colours_eq`,
  `RibbonSkein.EmbeddedRibbonGraph.Isotopic.couponColours_eq`,
  `RibbonSkein.EmbeddedRibbonGraph.Isotopic.support_eq_empty_iff`.
* `RibbonSkein.EmbeddedRibbonGraph.isotopic_spaceTranslation`: a graph of space is isotopic to
  its translates.
* `RibbonSkein.EmbeddedRibbonGraph.isotopic_of_support_eq_empty`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The colours of the points of the ribbons of a figure in a manifold. -/
def ManifoldFigure.colours (F : ManifoldFigure C I M) : Set C :=
  {X | ∃ z ∈ F.1, z.2.2.2 = X}

/-- The image in a manifold of a figure of space has the colours of the figure. -/
theorem ManifoldFigure.colours_image (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    ManifoldFigure.colours (Figure.image I ψ F) = F.colours := by
  ext X
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- The colours of the squares of a figure in a manifold. -/
def ManifoldFigure.couponColours (F : ManifoldFigure C I M) : Set (Arrow C) :=
  {a | ∃ w ∈ F.2, w.2 = a}

/-- The image in a manifold of a figure of space has squares of the same colours as the
figure. -/
theorem ManifoldFigure.couponColours_image (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    ManifoldFigure.couponColours (Figure.image I ψ F) = {a | ∃ w ∈ F.2, w.2 = a} := by
  ext a
  constructor
  · rintro ⟨w, ⟨w₀, hw₀, hcol, -⟩, rfl⟩
    exact ⟨w₀, hw₀, hcol.symm⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    exact ⟨(ψ ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, rfl⟩

/-- The set of points of a figure in a manifold: the points of its ribbons and the points of its
squares. -/
def ManifoldFigure.points (F : ManifoldFigure C I M) : Set M :=
  Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1

/-- The points of the image in a manifold of a figure of space are the images of the points of
the figure. -/
theorem ManifoldFigure.points_image (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    ManifoldFigure.points (Figure.image I ψ F) =
      ψ '' (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) :=
  Figure.image_fst_union_iUnion_range ψ F

/-- The points of the part of a figure in a set are points of the figure. -/
theorem ManifoldFigure.points_part_subset (F : ManifoldFigure C I M) (K : Set M) :
    (F.part K).points ⊆ F.points := by
  rintro x (⟨z, hz, rfl⟩ | hx)
  · exact Or.inl ⟨z, hz.1, rfl⟩
  · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw.1, hx⟩)

/-- A point of a figure which lies in a set is a point of the part of the figure in the set. -/
theorem ManifoldFigure.inter_subset_points_part (F : ManifoldFigure C I M) (K : Set M) :
    F.points ∩ K ⊆ (F.part K).points := by
  rintro x ⟨(⟨z, hz, rfl⟩ | hx), hK⟩
  · exact Or.inl ⟨z, ⟨hz, hK⟩, rfl⟩
  · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
    exact Or.inr (mem_iUnion₂.2 ⟨w, ⟨hw, ⟨x, hx, hK⟩⟩, hx⟩)

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

namespace EmbeddedRibbonGraph

/-- The points of a ribbon graph in a manifold are the points of its figure. -/
theorem support_eq_points (T : InManifold V o) :
    T.support = ManifoldFigure.points T.figure :=
  InManifold.support_eq_figure T

/-- A map that carries a ribbon graph onto another one keeps the colours of the ribbons. -/
theorem colours_eq_of_carries {φ : M → M} {T T' : InManifold V o}
    (h : InManifold.Carries φ T T') :
    ManifoldFigure.colours T'.figure = ManifoldFigure.colours T.figure := by
  obtain ⟨hs, -⟩ := h
  ext X
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ T'.strands := hz
    rw [hs] at hz'
    obtain ⟨z', hz', rfl⟩ := hz'
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have h2 := mem_image_of_mem (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × V =>
      (⟨φ z.1, mfderiv I I φ z.1 z.2.1, mfderiv I I φ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × V)) (show z ∈ T.strands from hz)
    rw [← hs] at h2
    exact ⟨_, h2, rfl⟩

/-- A deformation inside a drawing keeps the colours of the ribbons. -/
theorem IsDrawnIsotopy.colours_eq {T T' : InManifold V o} (h : IsDrawnIsotopy T T') :
    ManifoldFigure.colours T.figure = ManifoldFigure.colours T'.figure := by
  obtain ⟨P, P', F, -, -, h0, h1, -, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  rw [InManifold.Drawing.figure_graph, InManifold.Drawing.figure_graph,
    ManifoldFigure.colours_image, ManifoldFigure.colours_image, ← h0, ← h1,
    Diagram.colours_figure, Diagram.colours_figure]
  rfl

/-- Isotopic ribbon graphs have ribbons of the same colours. -/
theorem Isotopic.colours_eq {T T' : InManifold V o} (h : Isotopic T T') :
    ManifoldFigure.colours T.figure = ManifoldFigure.colours T'.figure := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, -, -, -, hC⟩ | h := h
    · exact (colours_eq_of_carries hC.carries).symm
    · exact h.colours_eq
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- A map that carries a ribbon graph onto another one keeps the colours of the coupons. -/
theorem couponColours_eq_of_carries {φ : M → M} {T T' : InManifold V o}
    (h : InManifold.Carries φ T T') :
    ManifoldFigure.couponColours T'.figure = ManifoldFigure.couponColours T.figure := by
  obtain ⟨-, hc⟩ := InManifold.carries_iff.1 h
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ T'.coupons := hw
    rw [hc] at hw'
    obtain ⟨w', hw', rfl⟩ := hw'
    exact ⟨w', hw', rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have h2 := mem_image_of_mem (fun w : (unitSquare → M) × Arrow V => (φ ∘ w.1, w.2))
      (show w ∈ T.coupons from hw)
    rw [← hc] at h2
    exact ⟨_, h2, rfl⟩

/-- A deformation inside a drawing keeps the colours of the coupons. -/
theorem IsDrawnIsotopy.couponColours_eq {T T' : InManifold V o} (h : IsDrawnIsotopy T T') :
    ManifoldFigure.couponColours T.figure = ManifoldFigure.couponColours T'.figure := by
  obtain ⟨P, P', F, -, -, h0, h1, -, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  rw [InManifold.Drawing.figure_graph, InManifold.Drawing.figure_graph,
    ManifoldFigure.couponColours_image, ManifoldFigure.couponColours_image, ← h0, ← h1,
    Diagram.couponColours_figure, Diagram.couponColours_figure]
  rfl

/-- Isotopic ribbon graphs have coupons of the same colours. -/
theorem Isotopic.couponColours_eq {T T' : InManifold V o} (h : Isotopic T T') :
    ManifoldFigure.couponColours T.figure = ManifoldFigure.couponColours T'.figure := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, -, -, -, hC⟩ | h := h
    · exact (couponColours_eq_of_carries hC.carries).symm
    · exact h.couponColours_eq
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- A deformation inside a drawing moves a graph without points to a graph without points
only. -/
theorem IsDrawnIsotopy.support_eq_empty_iff {T T' : InManifold V o} (h : IsDrawnIsotopy T T') :
    T.support = ∅ ↔ T'.support = ∅ := by
  obtain ⟨P, P', F, -, -, h0, h1, -, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  have key : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support = ∅ ↔
      IsEmpty (Fin F.graph.ribbons ⊕ Fin F.graph.coupons) := fun ht => by
    rw [← Diagram.iUnion_piece, iUnion_eq_empty]
    exact ⟨fun h => ⟨fun i => ((F.diagram _ ht).piece_nonempty i).ne_empty (h i)⟩,
      fun h i => h.elim i⟩
  rw [InManifold.Drawing.support_graph, InManifold.Drawing.support_graph, image_eq_empty,
    image_eq_empty, ← h0, ← h1, key, key]

/-- A ribbon graph isotopic to a graph without points has no point. -/
theorem Isotopic.support_eq_empty_iff {T T' : InManifold V o} (h : Isotopic T T') :
    T.support = ∅ ↔ T'.support = ∅ := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, -, -, -, hC⟩ | h := h
    · rw [← hC.image_support, image_eq_empty]
    · exact h.support_eq_empty_iff
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- Two ribbon graphs without points are isotopic. -/
theorem isotopic_of_support_eq_empty {T T' : InManifold V o} (h : T.support = ∅)
    (h' : T'.support = ∅) : Isotopic T T' :=
  InManifold.eq_of_support_eq_empty h h' ▸ Isotopic.refl T

/-- **Moving a graph.**  A smooth family of diffeomorphisms of `M` which starts at the identity
and ends at the orientation-preserving diffeomorphism `ψ` is an ambient isotopy from a ribbon
graph to its image under `ψ`. -/
theorem isAmbientIsotopy_mapDiffeomorph {Φ : ℝ → M → M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hdiff : ∀ t, ∃ e : M ≃ₘ^∞⟮I, I⟯ M, ⇑e = Φ t) (ψ : M ≃ₘ^∞⟮I, I⟯ M)
    (hψ : o.Preserves o ψ) (h1 : ⇑ψ = Φ 1) (T : InManifold V o) :
    IsAmbientIsotopy Φ T (InManifold.mapDiffeomorph T ψ hψ) :=
  ⟨hΦ, h0, hdiff, h1 ▸ (InManifold.carries_mapDiffeomorph T ψ hψ).isImage⟩

/-- A ribbon graph of space is isotopic to each of its translates: the translations by the
multiples `t • v`, `0 ≤ t ≤ 1`, form an ambient isotopy. -/
theorem isotopic_spaceTranslation (T : InManifold V spaceManifoldOrientation)
    (v : ℝ × ℝ × ℝ) :
    Isotopic T
      (InManifold.mapDiffeomorph T (spaceTranslation v) (preserves_spaceTranslation v)) := by
  refine IsAmbientIsotopy.isotopic (Φ := fun t x => x + t • v)
    (isAmbientIsotopy_mapDiffeomorph ?_ (fun x => ?_)
      (fun t => ⟨spaceTranslation (t • v), rfl⟩) _ _ (funext fun x => ?_) T)
  · exact contMDiff_snd.add (contMDiff_fst.smul contMDiff_const)
  · show x + (0 : ℝ) • v = x
    rw [zero_smul, add_zero]
  · show x + v = x + (1 : ℝ) • v
    rw [one_smul]

end EmbeddedRibbonGraph

end RibbonSkein
