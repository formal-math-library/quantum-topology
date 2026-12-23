import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport

/-!
# Moving the knots of a surgery pair

An orientation-preserving diffeomorphism of the sphere carries either knot of a surgery pair, with
its tube, to another one; the map of the complements is composed with it.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.moveKnot`, `Canon.GordonLuecke.SurgeryPair.moveDual`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

variable (S : SurgeryPair) (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)

private theorem coreCircle_comp (f : Circle × ℂ → SphereThree) :
    coreCircle (D ∘ f) = D '' coreCircle f := by
  rw [coreCircle, coreCircle, ← range_comp]
  rfl

private theorem compl_image (A : Set SphereThree) : (D '' A)ᶜ = D.symm ⁻¹' Aᶜ := by
  ext x
  simp only [mem_compl_iff, mem_preimage]
  refine not_congr ⟨?_, fun hx => ⟨_, hx, D.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [D.symm_apply_apply]

/-- The surgery pair with the knot carried along an orientation-preserving diffeomorphism. -/
def moveKnot (L : Knot)
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
    (hL : D '' S.knot.1.sphereImage = L.1.sphereImage) : SurgeryPair where
  knot := L
  dual := S.dual
  framing := S.framing
  framing_ne_zero := S.framing_ne_zero
  tube := D ∘ S.tube
  dualTube := S.dualTube
  seifert := hL ▸ S.seifert.comp_diffeomorph D hD
  dual_seifert := S.dual_seifert
  map := S.map ∘ D.symm
  contMDiffOn_map := by
    rw [coreCircle_comp, compl_image]
    exact S.contMDiffOn_map.comp D.symm.contMDiff.contMDiffOn fun _ hx => hx
  injOn_map := by
    rw [coreCircle_comp, compl_image]
    exact fun x hx y hy e => D.symm.injective (S.injOn_map hx hy e)
  image_map := by
    rw [coreCircle_comp, compl_image, image_comp,
      image_preimage_eq (f := ⇑D.symm) _ D.symm.surjective, S.image_map]
  orientation_map := fun x hx => by
    have hx' : D.symm x ∉ coreCircle S.tube := fun h =>
      hx (by rw [coreCircle_comp]; exact ⟨_, h, D.apply_symm_apply x⟩)
    have hs : PreservesOrientationAt (ManifoldOrientation.sphere 3)
        (ManifoldOrientation.sphere 3) D.symm x := by
      have hD' : PreservesOrientationAt (ManifoldOrientation.sphere 3)
          (ManifoldOrientation.sphere 3) D (D.symm x) := hD _
      refine hD'.of_comp_left ?_ (D.contMDiff.mdifferentiableAt (by simp))
        (D.symm.contMDiff.mdifferentiableAt (by simp))
      exact (preservesOrientationAt_id x).congr (.of_forall D.apply_symm_apply)
    exact PreservesOrientationAt.comp (g := S.map) (f := D.symm)
      (o' := ManifoldOrientation.sphere 3) (S.orientation_map _ hx') hs
      ((S.contMDiffOn_map.contMDiffAt
        (S.isReciprocalGluing.isOpen_compl.mem_nhds hx')).mdifferentiableAt (by simp))
      (D.symm.contMDiff.mdifferentiableAt (by simp))
  map_tube := fun z w hw => by
    simp only [comp_apply, D.symm_apply_apply]
    exact S.map_tube z w hw

/-- The surgery pair with the dual knot carried along an orientation-preserving diffeomorphism. -/
def moveDual (L : Knot)
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
    (hL : D '' S.dual.1.sphereImage = L.1.sphereImage) : SurgeryPair where
  knot := S.knot
  dual := L
  framing := S.framing
  framing_ne_zero := S.framing_ne_zero
  tube := S.tube
  dualTube := D ∘ S.dualTube
  seifert := S.seifert
  dual_seifert := hL ▸ S.dual_seifert.comp_diffeomorph D hD
  map := D ∘ S.map
  contMDiffOn_map := D.contMDiff.comp_contMDiffOn S.contMDiffOn_map
  injOn_map := fun x hx y hy e => S.injOn_map hx hy (D.injective e)
  image_map := by
    rw [image_comp, S.image_map, coreCircle_comp]
    exact image_compl_eq (f := ⇑D) D.bijective
  orientation_map := fun x hx => by
    exact PreservesOrientationAt.comp (g := D) (f := S.map)
      (o' := ManifoldOrientation.sphere 3) (hD _) (S.orientation_map x hx)
      (D.contMDiff.mdifferentiableAt (by simp))
      ((S.contMDiffOn_map.contMDiffAt
        (S.isReciprocalGluing.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by simp))
  map_tube := fun z w hw => congrArg D (S.map_tube z w hw)

end Canon.GordonLuecke.SurgeryPair

end
