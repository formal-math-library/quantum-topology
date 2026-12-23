import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipGluing
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.PolygonDisc
import Canon.Other.Proofs.Skein.ChekhovFock.Flip

/-!
# Triangulations without ears

Exchanges of diagonals remove the ears of an ideal triangulation of a connected surface marked on
the boundary, unless all its faces touch the boundary, and then the surface is a disc.

## Main results

* `Canon.IdealTriangulation.exists_hasNoEar_or_disc`: a triangulation without ears, or a disc.
-/

noncomputable section

open Metric

namespace Canon

namespace TriangleGluing

variable {E E' F : Type*} (G : TriangleGluing E F)

/-- Renaming the edges keeps the boundary edges. -/
theorem isBoundaryEdge_relabel_iff (σ : E ≃ E') (e : E) :
    (G.relabel σ).IsBoundaryEdge (σ e) ↔ G.IsBoundaryEdge e := by
  simp [IsBoundaryEdge, incidences, relabel]

/-- Renaming the edges keeps the counts of boundary sides. -/
theorem boundaryCount_relabel (σ : E ≃ E') (f : F) :
    (G.relabel σ).boundaryCount f = G.boundaryCount f := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show (G.relabel σ).side f n = σ (G.side f n) from rfl]
  classical exact if_congr (G.isBoundaryEdge_relabel_iff σ _) rfl rfl

/-- Renaming the edges keeps the measure of ears. -/
theorem earMeasure_relabel (σ : E ≃ E') : (G.relabel σ).earMeasure = G.earMeasure := by
  have hm : ∀ f g, (G.relabel σ).FacesMeet f g ↔ G.FacesMeet f g := fun f g => by
    simp [FacesMeet, relabel]
  have hr : ∀ {s : Set F} {n f}, (G.relabel σ).ReachesIn s n f ↔ G.ReachesIn s n f :=
    fun {s n f} => by
    constructor <;> intro h <;> induction h with
    | done h => exact .done h
    | step h _ ih => exact .step (by simpa [hm] using h) ih
  simp only [earMeasure, innerFaces, boundaryCount_relabel, hr]

end TriangleGluing

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- **No ears unless a disc.** A triangulated connected surface marked on the boundary has a
triangulation with at most one boundary side in each face, or is a closed disc. -/
theorem exists_hasNoEar_or_disc [PreconnectedSpace S.carrier] (hS : S.BoundaryMarked)
    (T : IdealTriangulation S) :
    (∃ T' : IdealTriangulation S, T'.gluing.HasNoEar) ∨
      Nonempty (S.carrier ≃ₜ closedBall (0 : ℂ) 1) := by
  induction hμ : T.gluing.earMeasure using WellFoundedLT.induction generalizing T with
  | ind μ ih =>
    by_cases hno : T.gluing.HasNoEar
    · exact .inl ⟨T, hno⟩
    rcases T.gluing.innerFaces.eq_empty_or_nonempty with hin | hin
    · exact .inr (T.nonempty_homeomorph_closedBall hS hin hno)
    obtain ⟨i, hfl, hlt⟩ :=
      TriangleGluing.exists_flip_earMeasure_lt (T.linked_of_connected hS) hin hno
    obtain ⟨T', hT'⟩ := T.exists_isFlip i hfl
    obtain ⟨h, hflip⟩ := hT'.gluing_isFlip
    have hdec := hlt _ hflip
    rw [TriangleGluing.earMeasure_relabel, hμ] at hdec
    exact ih _ hdec T' rfl

end IdealTriangulation

end Canon
