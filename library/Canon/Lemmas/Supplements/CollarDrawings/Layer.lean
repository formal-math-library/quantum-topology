/-
Ribbon graphs drawn in a layer of a bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Ribbon graphs drawn in a layer

A chart of the layer of space between the heights `0` and `1` carries every ribbon diagram over the
square into a bordism, where its free ends reach the marked points of the two ends.

## Main definitions

* `Supplements.layer`: the open layer between the heights `0` and `1`.
* `Supplements.IsLayerChart W c`: the map `c` embeds it into the bordism `W`.
* `Supplements.layerGraph`: the ribbon graph that a diagram draws.

## Main results

* `Supplements.figure_layerGraph`, `Supplements.support_layerGraph`: its figure and its points.
-/

universe v u

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

/-- The open layer of space between the heights `0` and `1`. -/
def layer : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo (0 : ℝ) 1}

theorem isOpen_layer : IsOpen layer := isOpen_Ioo.preimage (by fun_prop)

theorem openCube_subset_layer : openCube ⊆ layer := fun _ hp => hp.2

/-- The map `c` embeds the layer into the bordism `W` and preserves the orientation. -/
structure IsLayerChart {M N : ClosedOrientedManifold 2} (W : BordismB M N)
    (c : ℝ × ℝ × ℝ → W.carrier) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c layer
  injOn : InjOn c layer
  preservesAt : ∀ p ∈ layer, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
    spaceOrientation).PreservesAt W.orientation c p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The part of a figure of space that lies in the open cube. -/
def openPart (F : Figure C) : Figure C := ({z ∈ F.1 | z.1 ∈ openCube}, F.2)

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {c : ℝ × ℝ × ℝ → W.carrier} {A B : Boundary C}

/-- The ribbon graph drawn by a diagram in a layer of a bordism. -/
def layerGraph (hc : IsLayerChart W c) (D : Diagram A B)
    (h₁ : ∀ a ∈ A.pts, ∃ p ∈ S.marks, IsProductEnd W.inCollar layer c false a p)
    (h₂ : ∀ p ∈ S.marks, ∃ a ∈ A.pts, IsProductEnd W.inCollar layer c false a p)
    (h₃ : ∀ a ∈ B.pts, ∃ p ∈ S'.marks, IsProductEnd W.outCollar layer c true a p)
    (h₄ : ∀ p ∈ S'.marks, ∃ a ∈ B.pts, IsProductEnd W.outCollar layer c true a p) :
    CobordismGraph (S := S) (S' := S') W where
  bottom := A
  top := B
  diagram := D
  nhd := layer
  chart _ := c
  isOpen_nhd := isOpen_layer
  support_subset_nhd _ hp := openCube_subset_layer hp.2
  contMDiffOn_chart _ := hc.contMDiffOn
  injOn_chart _ := hc.injOn
  preservesAt_chart _ := hc.preservesAt
  bottom_end a ha := (h₁ a ha).imp fun _ h => ⟨h.1, ⟨(0, 0, 1 / 2), by norm_num [layer]⟩, h.2⟩
  marks_bottom p hp := (h₂ p hp).imp fun _ h => ⟨h.1, ⟨(0, 0, 1 / 2), by norm_num [layer]⟩, h.2⟩
  top_end a ha := (h₃ a ha).imp fun _ h => ⟨h.1, ⟨(0, 0, 1 / 2), by norm_num [layer]⟩, h.2⟩
  marks_top p hp := (h₄ p hp).imp fun _ h => ⟨h.1, ⟨(0, 0, 1 / 2), by norm_num [layer]⟩, h.2⟩

variable (hc : IsLayerChart W c) (D : Diagram A B)
    (h₁ : ∀ a ∈ A.pts, ∃ p ∈ S.marks, IsProductEnd W.inCollar layer c false a p)
    (h₂ : ∀ p ∈ S.marks, ∃ a ∈ A.pts, IsProductEnd W.inCollar layer c false a p)
    (h₃ : ∀ a ∈ B.pts, ∃ p ∈ S'.marks, IsProductEnd W.outCollar layer c true a p)
    (h₄ : ∀ p ∈ S'.marks, ∃ a ∈ B.pts, IsProductEnd W.outCollar layer c true a p)

/-- Its figure is the image of the part of the diagram in the open cube. -/
theorem figure_layerGraph : (layerGraph hc D h₁ h₂ h₃ h₄).figure =
    Figure.image (𝓡∂ (2 + 1)) c (openPart D.figure) :=
  iSup_pos (f := fun _ => Figure.image (𝓡∂ (2 + 1)) c (openPart D.figure))
    (⟨(0, 0, 1 / 2), by norm_num [layer]⟩ : layer.Nonempty)

/-- Its points are the marked points and the image of the points of the diagram in the open
cube. -/
theorem support_layerGraph : (layerGraph hc D h₁ h₂ h₃ h₄).support =
    c '' (D.support ∩ openCube) ∪ W.inEnd '' (MarkedPoint.pt '' S.marks) ∪
      W.outEnd '' (MarkedPoint.pt '' S'.marks) :=
  congrArg (· ∪ _ ∪ _) (iSup_pos (f := fun _ => c '' (D.support ∩ openCube))
    (⟨(0, 0, 1 / 2), by norm_num [layer]⟩ : layer.Nonempty))

end Supplements

end
