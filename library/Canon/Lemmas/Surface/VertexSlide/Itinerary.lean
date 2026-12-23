/-
The pieces of a cut normal curve system follow the itinerary steps of its numbers of points.
-/
import Canon.Lemmas.Surface.NormalCurve.Matching
import Canon.Lemmas.Surface.VertexSlide.Defs

/-!
# A cut normal system follows its itinerary

Let a normal curve system of an ideal triangulation be cut at the edges.  The piece `j` of a
curve enters the face `f j` through the side `a j` at a point of some rank.  By the forced
pairing in the face (`Surface.IdealTriangulation.IsNormalSystem.isForcedPair`) and the reversal
of the ranks across an edge (`Surface.IdealTriangulation.IsCutStructure.sideRank_start_succ`),
the state of the piece `j + 1` is the one which `Surface.IsItineraryStep` assigns to the state
of the piece `j`, for the numbers of points of the system on the sides of the faces.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.isItineraryStep`: consecutive pieces of a curve of
  a cut normal system are an itinerary step.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E} {n : ℕ} {γ : Fin n → ℝ → S} {m : Fin n → ℕ}
  {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F} {a b : Fin n → ℤ → Fin 3}
  {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **A cut normal system follows its itinerary.**  Consecutive pieces of a curve of a cut
normal curve system are an itinerary step of the numbers of points of the system on the sides
of the faces: the piece `j` joins its starting point to the point forced by these numbers, and
the piece `j + 1` starts at the same point, seen from the other side of the edge. -/
theorem IsNormalSystem.isItineraryStep (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (i : Fin n)
    (j : ℤ) :
    IsItineraryStep lam.side (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard)
      (f i j, a i j,
        lam.sideRank (⋃ i, range (γ i)) (f i j) (a i j) (y i j (t i j) (a i j + 1)))
      (f i (j + 1), a i (j + 1), lam.sideRank (⋃ i, range (γ i)) (f i (j + 1)) (a i (j + 1))
        (y i (j + 1) (t i (j + 1)) (a i (j + 1) + 1))) := by
  refine ⟨b i j, lam.sideRank (⋃ i, range (γ i)) (f i j) (b i j)
    (y i j (t i (j + 1)) (b i j + 1)), (hn.isForcedPair hcs i j).1, ?_, ?_, ?_⟩
  · exact fun h => (hcs i).side_ne j h.symm
  · exact ((hcs i).side_eq j).symm
  · exact (hcs i).sideRank_start_succ (subset_iUnion (fun i => range (γ i)) i)
      (IsNormalSystem.finite_sideParams hcs) j

end IdealTriangulation

end Surface
