import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The disc in the exterior of the standard tube

The exterior of the standard tube in the 3-sphere is a solid torus, whose meridian disc meets the
boundary torus in a longitude.
-/

noncomputable section

open Topology

namespace Canon

open SolidTorus

/-- The complementary solid torus as the exterior of the standard tube. -/
def standardExteriorHomeomorph : SolidTorus ≃ₜ knotExterior standardTube :=
  (planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr knotExterior_standardTube.symm)

/-- The meridian disc of the complementary solid torus. -/
def exteriorMeridianDisc : Set (knotExterior standardTube) :=
  standardExteriorHomeomorph '' {p | p.1 = 1}

theorem isEssentialSurface_exteriorMeridianDisc : IsEssentialSurface exteriorMeridianDisc :=
  isEssentialSurface_image_meridianLevel standardExteriorHomeomorph 1

/-- The boundary torus of the standard tube in the coordinates of the complementary torus. -/
theorem boundaryTorus_standardTube (t : Torus) :
    isTube_standardTube.isTubeFamily.boundaryTorus () t =
      standardExteriorHomeomorph (boundaryMap (t.2, t.1)) :=
  Subtype.ext (planeSwap_standardTube_boundaryMap t.2 t.1).symm

theorem boundaryTorus_preimage_exteriorMeridianDisc :
    isTube_standardTube.isTubeFamily.boundaryTorus () ⁻¹' exteriorMeridianDisc =
      SolidTorus.longitude := by
  ext t
  rw [Set.mem_preimage, boundaryTorus_standardTube, exteriorMeridianDisc,
    standardExteriorHomeomorph.injective.mem_set_image]
  rfl

theorem longitude_eq_range_torusCurve : SolidTorus.longitude = Set.range (torusCurve 0 1) := by
  ext ⟨a, b⟩
  simp [torusCurve, SolidTorus.longitude, eq_comm]

theorem connectedComponentIn_longitude {t : Torus} (ht : t ∈ SolidTorus.longitude) :
    connectedComponentIn SolidTorus.longitude t = SolidTorus.longitude := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace (by fun_prop)
  have hc : IsPreconnected SolidTorus.longitude :=
    longitude_eq_range_torusCurve ▸ isPreconnected_range (torusCurve 0 1).continuous
  exact (connectedComponentIn_subset _ t).antisymm (hc.subset_connectedComponentIn ht subset_rfl)

theorem longitude_slope_zero : (Slope.ofRat (0 : ℚ)).IsRepresentedBy SolidTorus.longitude :=
  Slope.ofCoprime_isRepresentedBy (Rat.isCoprime_num_den 0) longitude_eq_range_torusCurve

theorem longitude_not_slope_meridian : ¬ Slope.meridian.IsRepresentedBy SolidTorus.longitude := by
  rintro ⟨h, e⟩
  obtain ⟨h', e'⟩ := longitude_slope_zero
  have heq : Slope.ofRat (0 : ℚ) = Slope.meridian := e'.symm.trans e
  exact OnePoint.coe_ne_infty (0 : ℚ) (Slope.ofRat_injective heq)

end Canon
