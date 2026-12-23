/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.TopologicalFour.Decomposition.Cone

/-!
# Carrying a slice disc along a homeomorphism of the sphere

A homeomorphism of the 3-sphere extends over the ball by the cone.  So a slice disc with infinite
cyclic group of the complement exists for a knot exactly if it does for the image of the knot.

## Main results

* `TopologicalFour.InfiniteCyclic.exists_isSliceDisc_image`: the transfer.
* `TopologicalFour.InfiniteCyclic.exists_isSliceDisc_of_isotopicB`: the case of isotopic knots.
-/

open Set Metric TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- **Transfer along a homeomorphism of the sphere.**  If a knot bounds a slice disc with path
connected complement and infinite cyclic group, so does its image. -/
theorem exists_isSliceDisc_image
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc D {p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧ PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ)) :
    ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc D {p | ∃ q ∈ h '' K, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := by
  obtain ⟨D, hD, hc, hg⟩ := hK
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_closedBall_of_sphere h
  have himg : Φ '' {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} =
      ({p | ∃ q ∈ h '' K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    ext p
    constructor
    · rintro ⟨x, ⟨q, hq, hqx⟩, rfl⟩
      obtain rfl : x = ⟨q, sphere_subset_closedBall q.2⟩ := Subtype.ext hqx.symm
      exact ⟨h q, ⟨q, hq, rfl⟩, (hΦ q).symm⟩
    · rintro ⟨-, ⟨q, hq, rfl⟩, hp⟩
      exact ⟨⟨q, sphere_subset_closedBall q.2⟩, ⟨q, hq, rfl⟩,
        Subtype.ext ((hΦ q).trans hp)⟩
  refine ⟨Φ '' D, himg ▸ hD.image_homeomorph Φ, ?_⟩
  let e : ↥Dᶜ ≃ₜ ↥(Φ '' D)ᶜ :=
    (Φ.image Dᶜ).trans (Homeomorph.setCongr (image_compl_eq Φ.bijective))
  exact ⟨e.surjective.pathConnectedSpace e.continuous, fun x =>
    ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv x).trans
      (hg (e.symm x)).some⟩⟩

/-- **Transfer along an isotopy.**  The conclusion of the theorem passes from a knot to every
isotopic knot. -/
theorem exists_isSliceDisc_of_isotopicB
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hiso : K.IsotopicB K')
    (hK : ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc D {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ)) :
    ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc D {p | ∃ q ∈ K'.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨h, hh⟩ := hiso.exists_homeomorph_sphere
  have he : h '' K.carrier = K'.carrier := by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext (hh i))
  simpa [he] using exists_isSliceDisc_image h hK

end TopologicalFour.InfiniteCyclic
