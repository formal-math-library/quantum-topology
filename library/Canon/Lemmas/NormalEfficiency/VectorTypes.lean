/-
Surface types read from the vectors of normal surfaces.
-/
import Canon.Lemmas.NormalEfficiency.Coordinates
import Canon.Lemmas.NormalEfficiency.OrientedTypes
import Canon.Lemmas.NormalEfficiency.PieceSigns
import Canon.Lemmas.NormalEfficiency.SurfaceTypes
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport

/-!
# Surface types read from the vectors of normal surfaces

The vector of a normal surface tells whether the surface is connected, whether it is orientable,
and which surface of non-negative Euler characteristic it is.

## Main results

* `ComparisonTheorems.NormalEfficiency.types_of_isClosedManifold`: the closed connected surfaces of
  non-negative Euler characteristic.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates.types`: the same for normal surfaces and their
  vectors.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates.nonempty_orientation_iff`: orientable surfaces.
-/

open Metric Topology TuraevViro AlgebraicTopology Surface

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface

/-- **The closed connected surfaces of non-negative Euler characteristic** are the sphere, the
projective plane, the torus and the Klein bottle. -/
theorem types_of_isClosedManifold {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (hX : TopManifold.IsClosedManifold 2 X) :
    eulerCharacteristic X ≤ 2 ∧
      (eulerCharacteristic X = 2 ↔
        Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (eulerCharacteristic X = 1 ↔ IsProjectivePlane X) ∧
      (eulerCharacteristic X = 0 ↔
        Nonempty (X ≃ₜ Circle × Circle) ∨ IsNonorientableOfGenus X 2) := by
  obtain ⟨_, _, ⟨_⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hX
  have h := eulerCharacteristic_nonneg_iff (S := X) fun x => by
    let e := Complex.orthonormalBasisOneI.repr.toHomeomorph
    exact ⟨e.transOpenPartialHomeomorph (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm, by simp⟩
  have h2 := eulerCharacteristic_of_sphere (S := X)
  have h1 := eulerCharacteristic_of_isProjectivePlane (S := X)
  have h0 := eulerCharacteristic_of_torus (S := X)
  have h0' := eulerCharacteristic_of_kleinBottle (S := X)
  refine ⟨?_, ⟨fun e => ?_, h2⟩, ⟨fun e => ?_, h1⟩, ⟨fun e => ?_, fun e => e.elim h0 h0'⟩⟩
  · by_contra! hlt
    rcases h.1 (by omega) with h | h | h | h
    · have := h2 h; omega
    · have := h1 h; omega
    · have := h0 h; omega
    · have := h0' h; omega
  all_goals
    rcases h.1 (by omega) with h | h | h | h
    · first | exact h | (have := h2 h; omega)
    · first | exact h | (have := h1 h; omega)
    · first | exact .inl h | (have := h0 h; omega)
    · first | exact .inr h | (have := h0' h; omega)

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

namespace HasCoordinates

variable {S : Set M} {N : T.NormalSurface}

/-- **A normal surface is orientable** exactly when its vector is coorientable. -/
theorem nonempty_orientation_iff (hT : T.IsOrientedIdeal) (hg : T.HasSamePairings g)
    (h : HasCoordinates T S N) :
    Nonempty (TopManifold.Orientation 2 S) ↔ g.IsCoorientable N.pieceCoordinates := by
  rw [← NormalEfficiency.nonempty_orientation_iff hT hg N ((hasCoordinates_iff hg).1 h).2]
  let e : S ≃ₜ inclusion hg '' S := (isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage S
  exact ⟨fun ⟨o⟩ => NormalSurfaces.nonempty_orientation_of_homeomorph e o,
    fun ⟨o⟩ => NormalSurfaces.nonempty_orientation_of_homeomorph e.symm o⟩

/-- A sphere, projective plane, torus or Klein bottle has a connected vector. -/
theorem isConnected_of_type (h : HasCoordinates T S N)
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨ IsProjectivePlane S ∨
      Nonempty (S ≃ₜ Circle × Circle) ∨ IsNonorientableOfGenus S 2) : N.IsConnected := by
  rw [← h.connectedSpace_iff]
  have hs : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  rcases hS with ⟨⟨e⟩⟩ | ⟨q, hq, -⟩ | ⟨⟨e⟩⟩ | ⟨-, q, hq, -⟩
  · exact e.symm.surjective.connectedSpace e.symm.continuous
  · exact hq.surjective.connectedSpace hq.continuous
  · exact e.symm.surjective.connectedSpace e.symm.continuous
  · have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_closedBall zero_le_one)
    exact hq.surjective.connectedSpace hq.continuous

/-- **The types of connected normal surfaces** are read from the Euler characteristics of their
vectors. -/
theorem types (hT : ¬T.HasReversedEdge) (h : HasCoordinates T S N) (hN : N.IsConnected) :
    N.eulerChar ≤ 2 ∧
      (N.eulerChar = 2 ↔ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (N.eulerChar = 1 ↔ IsProjectivePlane S) ∧
      (N.eulerChar = 0 ↔ Nonempty (S ≃ₜ Circle × Circle) ∨ IsNonorientableOfGenus S 2) := by
  have := h.connectedSpace_iff.2 hN
  rw [← h.eulerCharacteristic_eq hT]
  exact types_of_isClosedManifold h.1.1

/-- A connected orientable normal surface has no crosscap. -/
theorem not_isNonorientableOfGenus (h : HasCoordinates T S N) (hN : N.IsConnected)
    (ho : Nonempty (TopManifold.Orientation 2 S)) (k : ℕ) : ¬IsNonorientableOfGenus S k := by
  have := h.connectedSpace_iff.2 hN
  obtain ⟨_, _, ⟨_⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 h.1.1
  exact not_isNonorientableOfGenus_of_orientation ho k

end HasCoordinates

/-- **Vertex-linking surfaces are orientable**, so they are no Klein bottles. -/
theorem IsVertexLinking.nonempty_orientation (hT : T.IsOrientedIdeal) {S : Set M}
    (h : IsVertexLinking T S) :
    Nonempty (TopManifold.Orientation 2 S) ∧ ¬IsNonorientableOfGenus S 2 := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨N, hN⟩ := h.1.exists_hasCoordinates
  obtain ⟨c, hc⟩ := hN.isVertexLinking_iff.1 h
  have ho := (hN.nonempty_orientation_iff hT hg).2 (isCoorientable_of_isVertexLink g hc)
  exact ⟨ho, fun hK => hN.not_isNonorientableOfGenus
    (hN.isConnected_of_type (.inr (.inr (.inr hK)))) ho 2 hK⟩

end ComparisonTheorems.NormalEfficiency
