import Canon.Other.Proofs.Knot.Sphere.Cable
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy

/-!
# Mirror images of cables and unknots

The `(-p, -q)` curve is the `(p, q)` curve. The reflection of the three-sphere carries cables to
cables and unknots to unknots.
-/

noncomputable section

namespace Canon

/-- The `(-p, -q)` curve is the `(p, q)` curve. -/
theorem cablePattern_neg_neg (p q : ℤ) : cablePattern (-p) (-q) = cablePattern p q := by
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩) <;> rintro ⟨z, rfl⟩ <;>
    exact ⟨z⁻¹, by simp [torusCurve, zpow_neg]⟩

/-- The mirror image of a `(p, q)`-cable is a `(-p, q)`-cable of the mirror companion. -/
theorem IsCable.mirror {p q : ℤ} {C K : Set SphereThree} (h : IsCable p q C K) :
    IsCable (-p) q (sphereFlip '' C) (sphereFlip '' K) := by
  obtain ⟨h0, τ, h1, h2, rfl, φ, hφ, rfl⟩ := h
  refine ⟨h0.neg_left, mirrorTube τ, isOrientationPreservingTube_mirrorTube h1,
    isSeifertFramed_mirrorTube h2, tubeCore_mirrorTube τ, ?_⟩
  have e : mirrorTube τ '' cablePattern (-p) q = sphereFlip '' (τ '' cablePattern p q) := by
    simp only [cablePattern, ← Set.range_comp]
    refine congrArg Set.range (funext fun z => congrArg (fun y => sphereFlip (τ y))
      (Prod.ext rfl (Subtype.ext ?_)))
    simp [halfwayMap, midpoint_eq_smul_add, torusCurve, ← Circle.coe_inv_eq_conj, map_ofNat]
  rw [e]
  refine ⟨sphereFlip.symm.trans (φ.trans sphereFlip), ?_, ?_⟩
  · convert (AreIsotopic.refl sphereFlip.symm).trans_congr
      (hφ.trans_congr (AreIsotopic.refl sphereFlip)) using 1
    ext x
    simp
  · simp [Set.image_image]

/-- The mirror image of an unknot is an unknot. -/
theorem IsUnknotInSphere.sphereFlip_image {K : Set SphereThree} (h : IsUnknotInSphere K) :
    IsUnknotInSphere (sphereFlip '' K) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨sphereFlip.symm.trans (φ.trans sphereFlip), ?_, ?_⟩
  · convert (AreIsotopic.refl sphereFlip.symm).trans_congr
      (hφ.trans_congr (AreIsotopic.refl sphereFlip)) using 1
    ext x
    simp
  · have hS : sphereFlip.symm '' standardCircle = standardCircle := by
      rw [sphereFlip.image_symm]
      ext x
      simp [sphereFlip, standardCircle, SphereThree.mk']
    show (sphereFlip ∘ φ ∘ sphereFlip.symm) '' standardCircle = _
    rw [Set.image_comp, Set.image_comp, hS]

end Canon

end
