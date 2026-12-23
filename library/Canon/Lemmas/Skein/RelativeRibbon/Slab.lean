/-
Ribbon graphs with ends on the boundary in the slab.
-/
import Canon.Lemmas.Skein.RelativeRibbon.Basic
import Canon.Lemmas.RibbonGraph.SlabManifold

/-!
# Ribbon graphs with ends in the slab

The slab `ℝ² × [0, 1]` is an oriented 3-manifold whose boundary consists of the bottom plane,
taken as its incoming part, and the top plane, its outgoing part.  Every ribbon diagram of the
cube whose ends are all directed upwards is a ribbon graph in the slab, with ends on the two
planes: the embedding is the inclusion of the slab.

## Main definitions

* `RibbonGraphB.slabLabels top A`: the points of a boundary of the square, as labelled framed
  points of the bottom or of the top plane of the slab.
* `RibbonSkein.slabGraph D hA hB`: the ribbon graph in the slab drawn by the diagram `D`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The retraction of space onto the slab embeds the slab into itself, bottom plane to bottom
plane and top plane to top plane. -/
theorem isSlabEmbedding_slabClamp :
    IsSlabEmbedding slabOrientation slabBottom univ slabClamp :=
  ⟨isOpen_univ, contMDiffOn_slabClamp.mono inter_subset_right,
    injOn_slabClamp.mono inter_subset_right,
    fun _ hp => bijective_mfderivWithin_slabClamp_inter isOpen_univ hp,
    fun _ _ h => preservesAt_slabClamp h,
    fun _ hp => ⟨slabClamp_mem_boundary_inter_slabBottom_iff hp.2,
      slabClamp_mem_boundary_diff_slabBottom_iff hp.2⟩⟩

/-- The points of a boundary of the square as labelled framed points of the bottom plane of the
slab (`top = false`) or of its top plane (`top = true`): a point at the position `(x, y)` with
the framing vector `(a, b)` and the colour `X` gives the point `(x, y, 0)` or `(x, y, 1)` of the
slab, with the horizontal framing vector `(a, b, 0)` and the label `X`. -/
def slabLabels (top : Bool) (A : Boundary V) :
    Set (Σ x : SlabSpace, TangentSpace slabModel x × V) :=
  (fun a => ⟨slabClamp (a.1.1, a.1.2, level top), ((a.2.1.1, a.2.1.2, 0) : ℝ × ℝ × ℝ), a.2.2.1⟩) ''
    A.pts

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The image in the slab of the points of a boundary of the square, under the inclusion of the
slab. -/
theorem Boundary.imageWithin_slabClamp (top : Bool) (A : Boundary V) :
    A.imageWithin slabModel slabClamp (univ ∩ closedSlab) top = slabLabels top A := by
  refine image_congr fun a _ => ?_
  have hp : (a.1.1, a.1.2, level top) ∈
      (univ : Set (ℝ × ℝ × ℝ)) ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} :=
    ⟨mem_univ _, level_mem_Icc top⟩
  have h := mfderivWithin_slabClamp_inter isOpen_univ hp (a.2.1.1, a.2.1.2, 0)
  exact congrArg (fun w : ℝ × ℝ × ℝ =>
    (⟨slabClamp (a.1.1, a.1.2, level top), w, a.2.2.1⟩ :
      Σ x : SlabSpace, TangentSpace slabModel x × V)) h

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The ribbon graph in the slab drawn by a ribbon diagram of the cube whose ends are all
directed upwards: its ribbons begin at the points of the bottom of the diagram, on the bottom
plane, and end at the points of its top, on the top plane. -/
def slabGraph {A B : Boundary V} (D : Diagram A B) (hA : ∀ a ∈ A.pts, a.2.2.2 = true)
    (hB : ∀ b ∈ B.pts, b.2.2.2 = true) :
    RelativeGraph V slabOrientation slabBottom (slabLabels false A) (slabLabels true B) :=
  ⟨Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) D.figure,
    Or.inr ⟨A, B, D, univ, slabClamp, isSlabEmbedding_slabClamp, subset_univ _,
      hA, hB, (Boundary.imageWithin_slabClamp false A).symm,
      (Boundary.imageWithin_slabClamp true B).symm, rfl⟩⟩

end RibbonSkein
