import Canon.Other.Proofs.Lemmas.Manifold.OpenPush
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting

/-!
# A reducing sphere meets the new core at least twice

The sphere of the setting is tame and bounds no ball, so it meets the core of the new solid torus;
if it does so only once, the knot is an unknot.

## Main results

* `Canon.PropertyR.SurgerySphere.IsReducing.two_le_card_marks`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- The identification of the complements of the two cores is an open embedding. -/
theorem isOpenEmbedding_map : IsOpenEmbedding ((coreCircle S.tube)ᶜ.domRestrict S.map) := by
  have h := S.gluing.isOpenPush.isOpenEmbedding
  rwa [iUnion_const] at h

/-- It is onto the complement of the new core. -/
theorem image_map : S.map '' (coreCircle S.tube)ᶜ = (coreCircle S.newTube)ᶜ := by
  have h := S.gluing.image_compl
  rwa [iUnion_const, iUnion_const] at h

/-- The slice of the collar at height zero is an embedding. -/
theorem isEmbedding_slice :
    IsEmbedding fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => S.collar (x, 0) :=
  S.collar_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The sphere of the setting, as a sphere. -/
def homeomorphSphere : S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  S.isEmbedding_slice.toHomeomorph.symm

/-- The sphere of the setting is two-sided. -/
theorem isTwoSided_carrier : IsTwoSided S.carrier := by
  refine ⟨fun q => S.collar (S.homeomorphSphere q.1, q.2), ?_, fun x => ?_⟩
  · exact S.collar_isOpenEmbedding.comp
      (S.homeomorphSphere.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  · exact congrArg Subtype.val (S.isEmbedding_slice.toHomeomorph.apply_symm_apply x)

/-- The new core meets the sphere exactly over the marks. -/
theorem newTube_zero_mem_carrier_iff (z : Circle) : S.newTube (z, 0) ∈ S.carrier ↔ z ∈ S.marks :=
  S.newTube_mem_iff z 0

/-- A reducing sphere meets the new core. -/
theorem IsReducing.marks_nonempty {S : SurgerySphere K} (hS : S.IsReducing) : S.marks.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  refine hS (boundsBall_of_disjoint_newCore (f := S.tube) (σ := S.newTube)
    (ψ := S.map) S.seifert.1.isOpenEmbedding S.isOpenEmbedding_map S.image_map
    S.homeomorphSphere S.isTwoSided_carrier (disjoint_left.2 ?_))
  rintro x hx ⟨z, rfl⟩
  simpa [h] using (S.newTube_zero_mem_carrier_iff z).1 hx

/-- On a nontrivial knot a reducing sphere meets the new core at least twice. -/
theorem IsReducing.two_le_card_marks {S : SurgerySphere K} (hS : S.IsReducing)
    (hK : ¬IsUnknotInSphere K.1.sphereImage) : 2 ≤ S.marks.card := by
  refine Nat.lt_of_le_of_ne hS.marks_nonempty.card_pos fun h => hK ?_
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h.symm
  have ht := S.seifert.1
  rw [show K.1.sphereImage = tubeCore fun p : SolidTorus => S.tube (p.1, p.2) from
    ht.range_core.symm]
  refine isUnknotInSphere_of_meridianDisc (f := S.tube) (σ := S.newTube) (ψ := S.map)
    ⟨S.tube, ht.isOpenEmbedding, ht.isLocalDiffeomorph.contMDiff,
      fun p => ((ht.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).injective,
      fun _ => rfl⟩
    (fun _ => rfl) S.isOpenEmbedding_map S.image_map (S.gluing.newTube_isOpenEmbedding ())
    (S.gluing.gluing ()) S.homeomorphSphere (z := z) fun p w => ?_
  refine (S.newTube_mem_iff p w).trans ?_
  simp [hz]

end Canon.PropertyR.SurgerySphere

end
