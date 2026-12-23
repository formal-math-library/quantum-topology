import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Existence
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Tube
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Manifold.CappedSurface

/-!
# A Seifert surface caps off in the zero surgery

In a tube which the surface meets in the collar towards the longitude, zero surgery is the filling
along the longitude, and the meridian disc of the new solid torus can be glued along it.

## Main results

* `Canon.IsZeroSurgery.exists_isCappedOffSurface`
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

/-- A Seifert surface of a knot caps off in the zero surgery on it. -/
theorem IsZeroSurgery.exists_isCappedOffSurface {K : Knot} {N : Type*} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) (F : SeifertSurface K.1) :
    ∃ (τ : SolidTorus → SphereThree) (Q : Set N), tubeCore τ = K.1.sphereImage ∧
      IsCappedOffSurface τ (toSphereThree '' F.carrier) Q := by
  obtain ⟨τ, -, hτo, hτS, hτK, hcol⟩ := F.exists_collarTube
  obtain ⟨hτ, j, h, hf⟩ := hN.isDehnSurgery_longitude hτo hτS hτK
  have hlong : Homeomorph.prodComm Circle Circle '' meridian = range (torusCurve 0 1) := by
    ext ⟨z, w⟩
    simp [meridian, torusCurve, eq_comm]
  obtain ⟨h', hf', hglue⟩ := hf.exists_gluing (fun _ => Homeomorph.prodComm Circle Circle) fun _ =>
    ⟨hlong.symm ▸ isNontrivialSimpleClosedCurve_range_torusCurve isCoprime_one_right,
      by simp only [hlong]; rfl⟩
  refine ⟨τ, j '' {x | (x : SphereThree) ∈ toSphereThree '' F.carrier} ∪ h' () '' {p | p.1 = 1},
    hτK, ?_, hτ, j, h', ?_, hcol, ?_, rfl⟩
  · obtain ⟨g, hg⟩ := F.exists_hasGenus
    refine ⟨g, ?_, ?_⟩
    · exact (F.isSurfaceOfType_carrier K.2 hg).of_homeomorph
        (isOpenEmbedding_toSphereThree.isEmbedding.homeomorphImage F.carrier)
    rw [← image_manifoldBoundary
      (isOpenEmbedding_toSphereThree.isEmbedding.homeomorphImage F.carrier), hτK,
      Link.sphereImage, ← image_comp]
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, F.mem_manifoldBoundary_carrier_iff.1 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, F.image_subset hp⟩, F.mem_manifoldBoundary_carrier_iff.2 hp, rfl⟩
  · exact hf'
  · ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨t.swap, ht, rfl⟩, rfl⟩, hglue () t⟩
    · rintro ⟨x, ⟨_, ⟨t, ht, rfl⟩, hx⟩, rfl⟩
      refine ⟨_, ⟨t.swap, ht, rfl⟩, (hglue () t.swap).symm.trans (congrArg j (Subtype.ext hx))⟩

end Canon
