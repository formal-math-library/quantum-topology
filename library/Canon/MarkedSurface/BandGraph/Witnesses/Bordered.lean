/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample
import Canon.Lemmas.MarkedSurface.BandGraph.AnnulusBandValue
import Canon.MarkedSurface.SnakeGraph.Witnesses.CutSquare
import Canon.MarkedSurface.TaggedArc.Witnesses.Annulus
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Canon.Topology.Surface.MarkedSurface.Bordered
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.Surface.Marked.Annulus

/-!
# The cut square and the cut annulus are bordered

The square in the disc and the annulus with one mark on each side are bordered surfaces with all
marks on the boundary.

## Main results

* `MarkedSurface.CutSquare.isBordered`
* `MarkedSurface.AnnulusModel.isBordered`
* `MarkedSurface.CutSquare.seed_B`, `MarkedSurface.AnnulusModel.seed_B`: seeds with their matrices.
-/

open Set Metric Manifold Module
open scoped Manifold

noncomputable section

namespace MarkedSurface

/-- The model plane of surfaces has dimension two. -/
theorem fact_finrank_plane : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

namespace CutSquare

open SquareModel

/-- The square in the disc, with its four corners marked, is a bordered surface. -/
theorem isBordered [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    IsBordered (ClosedBall.orientation 2) marked := by
  classical
  have hbd : (marked : Set Disc) ∩ (𝓡∂ 2).boundary Disc = marked :=
    inter_eq_left.2 fun y hy => marked_subset_boundary hy
  have h4 := card_marked
  refine ⟨Finset.card_pos.1 (by omega), fun x hx => ?_, fun _ => ?_,
    fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩
  · obtain ⟨p, hp⟩ : marked.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨p, hp, ?_⟩
    have hpre : IsPreconnected ((𝓡∂ 2).boundary Disc) := by
      refine ClosedBall.isEmbedding_val.isInducing.isPreconnected_image.1 ?_
      have : ClosedBall.val '' (𝓡∂ 2).boundary Disc =
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        ext v
        rw [ClosedBall.boundary_eq, mem_sphere_zero_iff_norm]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨ClosedBall.mk v h.le, h, rfl⟩⟩
      rw [this]
      exact isPreconnected_sphere (by rw [← finrank_eq_rank]; simp) 0 1
    exact hpre.subset_connectedComponentIn hx subset_rfl (marked_subset_boundary hp)
  · simp only [mem_insert_iff, mem_singleton_iff]
    omega
  all_goals rw [hbd, ncard_coe_finset] at h; omega

/-- All marks of the square are on its boundary. -/
theorem forall_mem_boundary : ∀ p ∈ marked, p ∈ (𝓡∂ 2).boundary Disc :=
  fun _ h => marked_subset_boundary h

/-- The cut diagonal alone is an ideal triangulation. -/
theorem isIdealTriangulation : Function.Injective arcs ∧ IsIdealTriangulation (range arcs) :=
  realisation.isIdealTriangulation

/-- The matrix of the square is zero, that of the seed of rank one. -/
theorem seed_B :
    Cluster.SemifieldSeed.RankOneExample.seed.B = realisation.matrix := by
  ext a b
  fin_cases a; fin_cases b; decide

end CutSquare

namespace AnnulusModel

open Surface.CutExamples Skein.AnnulusTriangles MarkedModel

/-- The identity of the product of the circle and the interval onto the charted annulus. -/
def ofProd : (Circle × Icc (0 : ℝ) 1) ≃ₜ Annulus :=
  Manifold.ModelChange.homeomorph _ _ _

/-- A point is on the boundary of the annulus when its height is `0` or `1`. -/
theorem mem_boundary_iff (q : Circle × Icc (0 : ℝ) 1) :
    ofProd q ∈ (𝓡∂ 2).boundary Annulus ↔ q.2 = 0 ∨ q.2 = 1 := by
  rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq]
  exact (Equiv.injective _).mem_set_image.trans mem_boundary_ann

/-- Both marks are on the boundary. -/
theorem marked_subset_boundary {p : Annulus} (hp : p ∈ marked) :
    p ∈ (𝓡∂ 2).boundary Annulus :=
  compl_opens_subset_boundary (by rw [compl_opens, ← coe_marked]; exact hp)

/-- The annulus with one mark on each boundary circle is a bordered surface. -/
theorem isBordered [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    IsBordered Skein.AnnulusTriangles.orientation marked := by
  classical
  have hlow : lowMark ∈ marked := by simp [marked]
  have hhigh : highMark ∈ marked := by simp [marked]
  have hno : ∀ {Y : Type} [TopologicalSpace Y],
      ¬ Nonempty ((Circle × Icc (0 : ℝ) 1) ≃ₜ Y) → ¬ Nonempty (Annulus ≃ₜ Y) :=
    fun h ⟨e⟩ => h ⟨ofProd.trans e⟩
  refine ⟨⟨_, hlow⟩, fun x hx => ?_,
    fun h => absurd h (hno not_nonempty_ann_homeomorph_sphere),
    fun h => absurd h (hno not_nonempty_ann_homeomorph_closedBall),
    fun h => absurd h (hno not_nonempty_ann_homeomorph_closedBall),
    fun h => absurd h (hno not_nonempty_ann_homeomorph_closedBall)⟩
  obtain ⟨q, rfl⟩ := ofProd.surjective x
  have hq := (mem_boundary_iff q).1 hx
  have key : ∀ r : Circle × Icc (0 : ℝ) 1, r.2 = q.2 →
      ofProd r ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) (ofProd q) := fun r hr => by
    refine ((isPreconnected_univ.prod (isPreconnected_singleton (x := q.2))).image _
      ofProd.continuous.continuousOn).subset_connectedComponentIn ⟨q, ⟨mem_univ _, rfl⟩, rfl⟩ ?_
      ⟨r, ⟨mem_univ _, hr⟩, rfl⟩
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
    exact (mem_boundary_iff w).2 (by rwa [mem_singleton_iff.1 hw])
  rcases hq with h | h
  · exact ⟨lowMark, hlow, key (ofProd.symm lowMark) ((Subtype.ext annulusHeight_marks.1).trans h.symm)⟩
  · exact ⟨highMark, hhigh,
      key (ofProd.symm highMark) ((Subtype.ext annulusHeight_marks.2).trans h.symm)⟩

/-- All marks of the annulus are on its boundary. -/
theorem forall_mem_boundary : ∀ p ∈ marked, p ∈ (𝓡∂ 2).boundary Annulus :=
  fun _ h => marked_subset_boundary h

/-- The two arcs are an ideal triangulation. -/
theorem isIdealTriangulation : Function.Injective arcs ∧ IsIdealTriangulation (range arcs) :=
  realisation.isIdealTriangulation

/-- The matrix of the annulus is that of the seeds of the band. -/
theorem seed_B (y : Fin 2 → AnnulusBand.P) : (AnnulusBand.seed y).B = realisation.matrix := by
  ext i j
  show (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j =
    -∑ e ∈ Surface.enclosingEdges side (Sum.inl i), ∑ e' ∈ Surface.enclosingEdges side (Sum.inl j),
      Surface.skewAdjacency side e e'
  fin_cases i <;> fin_cases j <;> decide

end AnnulusModel

end MarkedSurface

end
