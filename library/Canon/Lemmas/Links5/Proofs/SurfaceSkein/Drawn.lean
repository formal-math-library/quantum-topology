/-
Ribbon graphs over a surface given by band vectors, drawn from graphs given by normals.
-/
import Canon.Bridge.Proofs.CGP.Graph.Shear
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure

/-!
# Diagrams drawn from diagrams given by normals

A `Canon.SkeinDiagram` is drawn from a `RibbonGraphB.SurfaceDiagram` when its picture has the figure
of the latter and its coupons have the parameters of the latter up to a change along the horizontal
lines of the square, which moves the ends of the ribbons to equidistant places.

## Main definitions and results

* `Links5.SurfaceSkein.IsDrawnFrom`: a diagram given by band vectors is drawn from one given by
  normals.
* `Links5.SurfaceSkein.IsDrawnFrom.congr`: this depends on the figure of the latter only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas unitSquare shear)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}
  {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A change of the first coordinate of the square: along each horizontal line it grows from `0` to
`1`. -/
structure IsSideShift (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  side : ∀ v, g (0, v) = 0 ∧ g (1, v) = 1
  pos : ∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)

/-- The diagram `T`, given by vectors in its bands, is drawn from the diagram `S`, given by normals:
the figure of `S` belongs to the picture of `T`, and every coupon of `T` is one of `S` with its
parameters moved along the horizontal lines of the square. -/
structure IsDrawnFrom (T : SkeinDiagram X Y) (S : SurfaceDiagram U A B) : Prop where
  isFigureOf : IsFigureOf T.picture S.figure
  coupon (c : Fin T.graph.numCoupons) : ∃ (c' : Fin S.graph.coupons) (g : ℝ × ℝ → ℝ),
    IsSideShift g ∧ ∀ q ∈ unitSquare, T.graph.coupon c q = S.plaque c' (shear g q)

/-- The coupons of a diagram are those of every diagram whose figure contains its figure. -/
theorem exists_plaque_eqOn {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A B}
    {S' : SurfaceDiagram U A' B'} (h : S.figure.2 ⊆ S'.figure.2) (c : Fin S.graph.coupons) :
    ∃ c', EqOn (S.plaque c) (S'.plaque c') unitSquare := by
  obtain ⟨c', hc'⟩ := h ⟨c, rfl⟩
  exact ⟨c', fun q hq => (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm⟩

/-- Whether a diagram is drawn from one given by normals depends on the figure of the latter
only. -/
theorem IsDrawnFrom.congr {T : SkeinDiagram X Y} {S S' : SurfaceDiagram U A B}
    (h : IsDrawnFrom T S) (e : S.figure = S'.figure) : IsDrawnFrom T S' where
  isFigureOf := e ▸ h.isFigureOf
  coupon c := by
    obtain ⟨c', g, hg, hc⟩ := h.coupon c
    obtain ⟨c'', h''⟩ := exists_plaque_eqOn (congrArg Prod.snd e).subset c'
    exact ⟨c'', g, hg, fun q hq => (hc q hq).trans
      (h'' ((RibbonGraphB.bijOn_shear hg.contDiff hg.side hg.pos).mapsTo hq))⟩

end Links5.SurfaceSkein

end
