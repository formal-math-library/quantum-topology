import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.UnknotKernel
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Knot.SolidTorusPattern
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling

/-!
# The dual knot is knotted

The boundary torus of a tube about a nontrivial knot injects on fundamental groups into the
complement of the knot. The map of a surgery pair carries it to a torus in the complement of the
dual knot, and an unknot has no such torus.

## Main results

* `Canon.GordonLuecke.SurgeryPair.not_isUnknotInSphere_dual`
-/

noncomputable section

open Set Topology
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

/-- **The dual knot is knotted.** Surgery of slope `1 / n` on a nontrivial knot in the sphere
leaves no unknot as its dual. -/
theorem not_isUnknotInSphere_dual (S : SurgeryPair)
    (h : ¬ IsUnknotInSphere S.knot.1.sphereImage) :
    ¬ IsUnknotInSphere S.dual.1.sphereImage := by
  intro hd
  have hf := S.seifert.elim fun h _ => h.isOpenEmbedding
  have hσ : IsTube (closedUnitTube S.tube) := ⟨S.tube, hf, fun _ => rfl⟩
  let η : C(Circle, SolidTorus) := ⟨SolidTorus.core, by unfold SolidTorus.core; fun_prop⟩
  have hcore : closedUnitTube S.tube '' range η = coreCircle S.tube :=
    (range_comp (closedUnitTube S.tube) η).symm
  have hC : ¬ IsUnknotInSphere (tubeCore (closedUnitTube S.tube)) := by
    rwa [show tubeCore (closedUnitTube S.tube) = coreCircle S.tube from rfl, S.coreCircle_tube]
  have hopen : range η ⊆ SolidTorus.openPart := by
    rintro _ ⟨z, rfl⟩
    simp [η, SolidTorus.openPart, SolidTorus.core]
  have hmem : ∀ x : Torus,
      closedUnitTube S.tube (SolidTorus.boundaryMap x) ∈ (closedUnitTube S.tube '' range η)ᶜ := by
    rintro x ⟨p, hp, e⟩
    exact SolidTorus.boundaryMap_notMem_openPart x (hσ.isEmbedding.injective e ▸ hopen hp)
  let ι : C(Torus, ↥(closedUnitTube S.tube '' range η)ᶜ) :=
    ⟨fun x => ⟨_, hmem x⟩,
      (hσ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _⟩
  obtain ⟨φ, -⟩ := S.isReciprocalGluing.exists_homeomorph_compl
  let e : ↥(closedUnitTube S.tube '' range η)ᶜ ≃ₜ ↥(S.dual.1.sphereImage)ᶜ :=
    (Homeomorph.setCongr (congrArg compl hcore)).trans
      (φ.trans (Homeomorph.setCongr (congrArg compl S.coreCircle_dualTube)))
  refine hd.not_injective_map_torus ((e : C(_, _)).comp ι) (1, 1) ?_
  have hι := injective_map_companionTorus Smoothing.handleStraightens hσ hC
    (isCompact_range η.continuous) hopen
    (not_subset_ball_of_winding one_ne_zero fun z => (zpow_one z).symm) ι
    (fun _ => rfl) (1, 1)
  intro p q hpq
  rw [fundamentalGroup_map_comp_apply, fundamentalGroup_map_comp_apply] at hpq
  exact hι ((fundamentalGroup_map_bijective_of_homeomorph e (ι (1, 1))).1 hpq)

end Canon.GordonLuecke.SurgeryPair

end
