/-
The image of a closed ribbon diagram under a map of space.
-/
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.RibbonGraph.EvalLaws.Image
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Images of ribbon diagrams

A ribbon diagram without ends is a ribbon graph of Euclidean 3-space.  The proofs construct the
image of a ribbon diagram under a map of space, in the graph and the parametrisation of the diagram.
As a ribbon graph of Euclidean 3-space it is the one and only image in the official sense.  The
official notion does not apply to diagrams with ends, for which the proofs define the image as well.

## Main definitions

* `Published3.Links.spaceGraph D`: the ribbon graph of Euclidean 3-space of a closed diagram `D`.

## Main results

* `Published3.Links.isImageUnder_spaceGraph_iff`
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Knot (coords3)
open Skein (ofCoords3)
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbon graph of Euclidean 3-space of a ribbon diagram without ends. -/
def spaceGraph (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    InManifold C (Manifold.Orientation.euclidean 3) :=
  (InManifold.Drawing.mk D univ ofCoords3 isOpen_univ (subset_univ _)
    ofCoords3.contMDiff.contMDiffOn injective_ofCoords3.injOn
      fun p _ => preserves_ofCoords3 p).graph

/-- **Images of ribbon diagrams.** Let `Θ` be a smooth map of space that has an image of the closed
ribbon diagram `D`.  Then the ribbon graph of Euclidean 3-space of this image is the only ribbon
graph that is the image under `Θ` of the ribbon graph of `D`. -/
theorem isImageUnder_spaceGraph_iff
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hB : (Boundary.empty : Boundary C).IsCentred) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      E.figure = D.figure.map Θ) (T : InManifold C (Manifold.Orientation.euclidean 3)) :
    Export.IsImageUnder (fun x => ofCoords3 (Θ (coords3 x))) (spaceGraph D) T ↔
      T = spaceGraph (D.image hB hB hΘ hinj hfix hE) := by
  have hΘ' : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  have hι : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 :=
    (ofCoords3.contMDiff (n := ∞)).mdifferentiable (by simp)
  have hfig : (spaceGraph (D.image hB hB hΘ hinj hfix hE)).figure =
      Figure.image (𝓡 3) ((fun x => ofCoords3 (Θ (coords3 x))) ∘ ofCoords3) D.figure := by
    show Figure.image (𝓡 3) ofCoords3 (D.image hB hB hΘ hinj hfix hE).figure = _
    rw [Diagram.figure_image, Figure.image_map hι hΘ']
    refine congrArg (fun f => Figure.image (𝓡 3) f D.figure) (funext fun p => ?_)
    simp
  rw [Figure.image_comp _ _ _ (fun z _ => hι z.1) fun z _ => ?_] at hfig
  · constructor
    · intro h
      exact InManifold.ext_figure ((Prod.ext h.1 h.2).trans hfig.symm)
    · rintro rfl
      exact ⟨congrArg Prod.fst hfig, congrArg Prod.snd hfig⟩
  · exact (ofCoords3.differentiable.comp (hΘ'.comp coords3.differentiable)).mdifferentiable _

end Published3.Links

end
