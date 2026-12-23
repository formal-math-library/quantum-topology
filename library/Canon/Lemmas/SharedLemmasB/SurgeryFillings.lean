/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# Oriented Dehn surgery and Dehn filling

`Manifold3.IsOrientedDehnSurgery` is a relation between oriented smooth manifolds, given by open
solid tori glued to the complement of a link.  `Manifold3.IsDehnFilling` is a relation between
spaces, given by closed solid tori glued to a manifold with boundary.  The results of the first, as
spaces, are the fillings of the exterior of the link along the curves of the same coefficients.

## Main results

* `SharedLemmasB.SurgeryFillings.isDehnFilling`: the result of a surgery is a filling.
* `SharedLemmasB.SurgeryFillings.isDehnFilling_iff`: in a closed manifold every filling is the result
  of a surgery, up to homeomorphism.
-/

open Manifold3
open scoped Manifold ContDiff

namespace SharedLemmasB.SurgeryFillings

variable {n : ℕ} {p q : Fin n → ℤ}

/-- **The result of an oriented Dehn surgery is a Dehn filling** of the exterior of the link, along
the boundary tori of the tube and the curves that run `p i` times along the meridian and `q i` times
along the parallel. -/
theorem isDehnFilling {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery oY T p q oM) :
    IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i)
      (fun i u => ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩) M := by
  obtain ⟨hM, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  exact (isDehnSurgery_iff T p q M).1 (SurgeryData.isDehnSurgery he.isEmbedding hgs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue)

/-- **The Dehn fillings of the exterior of a link in a closed oriented 3-manifold are the results of
the oriented Dehn surgeries**: a space is a filling exactly when it is homeomorphic to a closed
oriented 3-manifold obtained by the surgery with the same coefficients. -/
theorem isDehnFilling_iff {Y : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) Y.carrier n}
    {T : Knot.Tube L} (hT : T.PreservesOrientation Y.orientation) {W : Type*} [TopologicalSpace W] :
    IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i)
        (fun i u => ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩) W ↔
      ∃ N : BordismB.ClosedOrientedManifold 3,
        IsOrientedDehnSurgery Y.orientation T p q N.orientation ∧ Nonempty (N.carrier ≃ₜ W) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y.carrier
  refine ⟨fun h => ?_, fun ⟨N, hN, ⟨e⟩⟩ => (isDehnFilling hN).of_homeomorph_right e⟩
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery Y T hT
    ((isDehnSurgery_iff T p q W).2 h).isCoprime
  exact ⟨N, hN, IsDehnFilling.nonempty_homeomorph (isDehnFilling hN) h⟩

end SharedLemmasB.SurgeryFillings
