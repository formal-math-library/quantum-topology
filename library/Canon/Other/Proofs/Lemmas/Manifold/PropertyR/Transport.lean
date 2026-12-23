import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MarkedTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Carrying surgery spheres along diffeomorphisms of the three-sphere

An orientation preserving diffeomorphism of the three-sphere taking one knot to another carries
the surgery spheres of the one to those of the other, with the same surgered manifold, the same
marks and the image of the trace; so it carries minimal ones to minimal ones.

## Main definitions

* `Canon.PropertyR.SurgerySphere.transport`

## Main results

* `Canon.PropertyR.SurgerySphere.planar_transport`
* `Canon.PropertyR.SurgerySphere.IsMinimal.transport`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

variable {K K' : Knot} (S : SurgerySphere K) (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
  (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
  (hK : D '' K.1.sphereImage = K'.1.sphereImage)

/-- A surgery sphere of the image of a knot: the tube is carried along and the identification of
the complements is read through the diffeomorphism. -/
def transport : SurgerySphere K' where
  surgered := S.surgered
  tube := D ∘ S.tube
  newTube := S.newTube
  map := S.map ∘ D.symm
  seifert := hK ▸ S.seifert.comp_diffeomorph D hD
  gluing := S.gluing.comp_diffeomorph D hD
  collar := S.collar
  collar_isOpenEmbedding := S.collar_isOpenEmbedding
  collar_isLocalDiffeomorph := S.collar_isLocalDiffeomorph
  marks := S.marks
  newTube_mem_iff := S.newTube_mem_iff

/-- The trace is carried along. -/
theorem planar_transport : (S.transport D hD hK).planar = D '' S.planar := by
  have h : coreCircle (D ∘ S.tube) = D '' coreCircle S.tube := by
    simp only [coreCircle, ← range_comp]
    rfl
  rw [planar, planar, image_inter (f := ⇑D) D.injective,
    image_compl_eq (f := ⇑D) D.bijective, ← h]
  refine congrArg _ ?_
  ext x
  obtain ⟨y, rfl⟩ := D.surjective x
  change S.map (D.symm (D y)) ∈ S.carrier ↔ D y ∈ D '' (S.map ⁻¹' S.carrier)
  rw [D.symm_apply_apply, Function.Injective.mem_set_image (f := ⇑D) D.injective, mem_preimage]

/-- Minimal spheres are carried to minimal ones. -/
theorem IsMinimal.transport (hS : S.IsMinimal) : (S.transport D hD hK).IsMinimal :=
  ⟨hS.1, fun S' hS' => hS.2 (S'.transport D.symm
    (MarkedTransport.isOrientationPreserving_symm D hD) (MarkedTransport.symm_image D hK)) hS'⟩

end Canon.PropertyR.SurgerySphere
