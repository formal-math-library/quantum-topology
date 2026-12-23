/-
The complement of a link isotopic to a link with Seifert fibred, non-hyperbolic complement has
volume zero.
-/
import Canon.Manifold3.GeometricVolume
import Canon.Knot.Complement
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Manifold3.HyperbolicPieces

/-!
# Links of the 3-sphere whose complement has no hyperbolic piece have volume zero

A homeomorphism of the 3-sphere that carries a link to an isotopic one carries the complement of
one onto the complement of the other, with its Seifert fibrations and its complete hyperbolic
structures. A connected, locally connected space with a Seifert fibration is cut into Seifert
fibred pieces by the empty family of tori; if moreover every complete hyperbolic structure on it
has infinite volume, its only piece is not hyperbolic, and the volume of its torus decomposition
is zero. Together: the complement of a link that is isotopic to a link with connected, Seifert
fibred complement without complete hyperbolic structure of finite volume, such as a torus knot,
has volume zero.

* `Manifold3.jsjVolume_complement_eq_zero_of_isotopic_of_seifertFibration`: if `L` is isotopic to
  `L'` in the 3-sphere, the complement of `L'` is connected and admits a Seifert fibration, and
  every complete hyperbolic structure on it has infinite volume, then the volume of the
  complement of `L` is `0`.
-/

open scoped Manifold
open Metric

namespace Manifold3

/-- The complements of two isotopic links of the 3-sphere are homeomorphic, by isotopy
extension. -/
private theorem nonempty_homeomorph_complement_of_isotopic {m : ℕ}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.IsotopicB L') :
    Nonempty (↥L.complement ≃ₜ ↥L'.complement) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  have hset : φ '' (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (L'.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    change φ '' L.carrierᶜ = L'.carrierᶜ
    rw [Set.image_compl_eq φ.bijective, hφ]
  exact ⟨(φ.image _).trans (Homeomorph.setCongr hset)⟩

/-- The complement of a link of the 3-sphere that is isotopic to a link whose complement is
connected, admits a Seifert fibration and carries no complete hyperbolic structure of finite
volume has volume zero: the complement is then Seifert fibred itself, so the empty family of
tori is its torus decomposition, and its only piece is not hyperbolic. -/
theorem jsjVolume_complement_eq_zero_of_isotopic_of_seifertFibration {m : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : L.IsotopicB L') (hc : ConnectedSpace ↥L'.complement)
    (hS : Nonempty (Manifold3.SeifertFibration ↥L'.complement))
    (hV : ∀ S : Hyperbolic.CompleteStructure ↥L'.complement, S.volume = ⊤) :
    Manifold3.jsjVolume ↥L.complement = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e⟩ := nonempty_homeomorph_complement_of_isotopic h
  have := Knot.locallyConnectedSpace_opens_sphere L.complement
  have : ConnectedSpace ↥L.complement := e.symm.surjective.connectedSpace e.symm.continuous
  have hb : TopManifold.boundary 3 ↥L.complement = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  unfold jsjVolume
  exact iInf_minimal_tsum_eq_zero_of_seifertFibration ((nonempty_seifertFibration_congr e).2 hS)
    (fun P => ∃ S : Hyperbolic.CompleteStructure
      ↥(P \ TopManifold.boundary 3 ↥L.complement), S.volume < ⊤)
    (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 ↥L.complement))
    (not_exists_completeStructure_univ_diff_of_boundary_eq_empty hb
      fun S => hV (S.transport e.symm))

end Manifold3
