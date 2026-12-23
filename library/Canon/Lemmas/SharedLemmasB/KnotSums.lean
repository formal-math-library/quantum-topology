/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.ConnectedSum
import Canon.Knot.KnotSum
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The connected sum of knots in space and in the 3-sphere

`Knot.IsConnectedSum` is a relation between knots of `ℝ³`, and `Knot.knotSum` is a set of knots of
the 3-sphere.  A knot of `ℝ³` is a connected sum of two others exactly when the same holds for their
images in the 3-sphere.

## Main results

* `SharedLemmasB.KnotSums.toSphere_mem_knotSum_iff`: the comparison.
-/

open scoped Manifold

namespace SharedLemmasB.KnotSums

/-- **The two connected sums agree**: the image of a knot of `ℝ³` in the 3-sphere lies in the knot
sum of the images of two knots exactly when the knot is a connected sum of them in `ℝ³`. -/
theorem toSphere_mem_knotSum_iff {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toSphere ∈ Knot.knotSum K₁.toSphere K₂.toSphere ↔ Knot.IsConnectedSum K₁ K₂ K := by
  constructor
  · rintro ⟨k₁, k₂, k, h₁, h₂, h, hk₁, hk₂, hr, hl⟩
    exact ⟨k₁, k₂, k, (Knot.Link.isotopic_toSphere_iff.1 h₁).symm,
      (Knot.Link.isotopic_toSphere_iff.1 h₂).symm, (Knot.Link.isotopic_toSphere_iff.1 h).symm,
      hk₁, hk₂, hr, hl⟩
  · rintro ⟨k₁, k₂, k, h₁, h₂, h, hk₁, hk₂, hr, hl⟩
    exact ⟨k₁, k₂, k, Knot.Link.isotopic_toSphere_iff.2 h₁.symm,
      Knot.Link.isotopic_toSphere_iff.2 h₂.symm, Knot.Link.isotopic_toSphere_iff.2 h.symm,
      hk₁, hk₂, hr, hl⟩

end SharedLemmasB.KnotSums
