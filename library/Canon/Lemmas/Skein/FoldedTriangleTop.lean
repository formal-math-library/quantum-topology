/-
One folded ideal triangle as a smooth triangulation of the open subset `⊤` of its glued space.
-/
import Canon.Lemmas.Surface.CornerCycle
import Canon.Lemmas.Surface.IdealRealization.SmoothTop

/-!
# The folded triangle

The sides `1` and `2` of one triangle are glued and the side `0` is a boundary edge with both of
its ends at one vertex, while the third vertex is another one.  It is the smallest smooth
triangulation in which an edge returns to its vertex.

* `Surface.foldedTriangle`: the triangulation, smooth by `Surface.isSmooth_foldedTriangle`.
* `Surface.transGen_foldedTriangle`: the start of the side `0` is clockwise to its end.
* `Surface.vertex_foldedTriangle_ne`: the third vertex is another one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The sides of one folded triangle: the sides `1` and `2` carry one label. -/
def foldedTriangleSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 1, 1]

/-- No label of the folded triangle stands on three sides. -/
theorem sideLeTwo_foldedTriangleSide : SideLeTwo foldedTriangleSide := by
  unfold SideLeTwo foldedTriangleSide
  decide

/-- The sides of the folded triangle glue to a surface. -/
instance fact_sideLeTwo_foldedTriangleSide : Fact (SideLeTwo foldedTriangleSide) :=
  ⟨sideLeTwo_foldedTriangleSide⟩

/-- The folded triangle as a triangulation of the open subset `⊤` of its glued space. -/
def foldedTriangle : IdealTriangulation
    (⊤ : TopologicalSpace.Opens (IdealRealization foldedTriangleSide)) Unit (Fin 2) :=
  (IdealTriangulation.ofSide foldedTriangleSide (by unfold foldedTriangleSide; decide)
    sideLeTwo_foldedTriangleSide).onTop

/-- The folded triangle is smooth and positively oriented for the orientation of its glued
space. -/
theorem isSmooth_foldedTriangle :
    foldedTriangle.IsSmooth (𝓡∂ 2)
      ((IdealRealization.orientation (side := foldedTriangleSide)).restrictOpens ⊤) :=
  IdealTriangulation.IsSmooth.onTop ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨IdealRealization.planeFace foldedTriangleSide f,
      fun _ hp => IdealRealization.planeFace_of_mem f hp,
      IdealRealization.contMDiffOn_planeFace f,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩

/-- In the folded triangle the start of the side `0` is clockwise to its end, and no chain of
corners leads back. -/
theorem transGen_foldedTriangle :
    Relation.TransGen (fun p q => CornerGlued foldedTriangle.side q p) ((), 0) ((), 0 + 1) ∧
      ¬ Relation.TransGen (fun p q => CornerGlued foldedTriangle.side q p) ((), 0 + 1) ((), 0) := by
  change Relation.TransGen (fun p q => CornerGlued foldedTriangleSide q p) ((), 0) ((), 0 + 1) ∧
    ¬ Relation.TransGen (fun p q => CornerGlued foldedTriangleSide q p) ((), 0 + 1) ((), 0)
  refine ⟨Relation.TransGen.single ?_, not_transGen_of_forall (fun x => x = ((), 1)) ?_ rfl ?_⟩
  · simp only [CornerGlued, foldedTriangleSide]
    decide
  · simp only [CornerGlued, foldedTriangleSide]
    decide
  · decide

/-- The vertex at the start of the side `0` of the folded triangle differs from the third
vertex. -/
theorem vertex_foldedTriangle_ne :
    foldedTriangle.vertex () 0 ≠ foldedTriangle.vertex () (0 - 1) := by
  intro h
  have key : ∀ a b : Unit × Fin 3, CornerGlued foldedTriangleSide a b →
      decide (a.2 = 2) = decide (b.2 = 2) := by
    simp only [CornerGlued, foldedTriangleSide]
    decide
  have h' : decide ((0 : Fin 3) = 2) = decide ((0 : Fin 3) - 1 = 2) :=
    congrArg (Quot.lift (fun c : Unit × Fin 3 => decide (c.2 = 2)) key) h
  exact absurd h' (by decide)

end Surface
