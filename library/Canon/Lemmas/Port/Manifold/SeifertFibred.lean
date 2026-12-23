import Canon.Lemmas.Port.Manifold.Open.EuclideanSubset
import Canon.Lemmas.Port.Manifold.Sphere.SeifertFibration

/-!
# Seifert fibred spaces

Homeomorphic images of Seifert fibred spaces are Seifert fibred, and so is `S¹ × ℂ`, with the
product fibration.
-/

noncomputable section

open Set Topology

namespace Port

theorem exists_isOpenEmbedding_circle_prod_complex :
    ∃ f : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding f := by
  have hT := isOpenEmbedding_standardTubeMap
  have hnp : ∀ s, standardTubeMap s ∈ ({SphereThree.northPole}ᶜ : Set SphereThree) := fun s h => by
    have h' : SphereThree.firstCoord (standardTubeMap s) = 0 := by
      rw [show standardTubeMap s = SphereThree.northPole from h]
      simp [SphereThree.firstCoord, SphereThree.northPole, SphereThree.mk', Complex.ext_iff]
    rw [SphereThree.firstCoord_standardTubeMap] at h'
    simp [(Real.sqrt_pos.2 (one_add_normSq_pos s.2)).ne', Circle.coe_ne_zero] at h'
  refine ⟨fun s => sphereThreeHomeomorph.symm ⟨standardTubeMap s, hnp s⟩, ?_⟩
  refine sphereThreeHomeomorph.symm.isOpenEmbedding.comp ?_
  exact IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal hT

theorem isOrientableManifold_circle_prod_complex : IsOrientableManifold 3 (Circle × ℂ) :=
  exists_isOpenEmbedding_circle_prod_complex.elim fun _ hf =>
    isOrientableManifold_of_isOpenEmbedding hf

end Port
