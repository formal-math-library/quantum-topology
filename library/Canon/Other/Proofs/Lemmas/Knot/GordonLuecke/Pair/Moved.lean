import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Move
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width

/-!
# A surgery pair with both knots thin

Either knot of a surgery pair may be exchanged for any smooth knot ambient isotopic to it, as a
diffeomorphism carries the one to the other; so both knots may be taken thin. Both tubes may be
narrowed by the same amount.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.narrow`

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_isThin_moved`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

/-- Both knots of a surgery pair may be made thin by ambient isotopies. -/
theorem exists_isThin_moved (S : SurgeryPair) :
    ∃ S' : SurgeryPair, ThinPosition.IsThin S'.knot ∧ ThinPosition.IsThin S'.dual ∧
      AreAmbientIsotopic S.knot.1.sphereImage S'.knot.1.sphereImage ∧
      AreAmbientIsotopic S.dual.1.sphereImage S'.dual.1.sphereImage ∧
      S'.framing = S.framing := by
  obtain ⟨K, hK, hKt⟩ := ThinPosition.exists_isThin S.knot
  obtain ⟨L, hL, hLt⟩ := ThinPosition.exists_isThin S.dual
  obtain ⟨T, hT⟩ : ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T :=
    Knot.exists_isSeifertFramedTube K
  obtain ⟨T', hT'⟩ : ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) L.1.sphereImage T :=
    Knot.exists_isSeifertFramedTube L
  obtain ⟨D, hD, hDK⟩ := S.seifert.exists_diffeomorph_of_areAmbientIsotopic hT hK
  obtain ⟨D', hD', hDL⟩ := S.dual_seifert.exists_diffeomorph_of_areAmbientIsotopic hT' hL
  exact ⟨(S.moveKnot D K hD hDK).moveDual D' L hD' hDL, hKt, hLt, hK, hL, rfl⟩

/-- The surgery pair with both tubes narrowed to the radius `δ`. -/
def narrow (S : SurgeryPair) {δ : ℝ} (hδ : 0 < δ) : SurgeryPair where
  knot := S.knot
  dual := S.dual
  framing := S.framing
  framing_ne_zero := S.framing_ne_zero
  tube := S.tube ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze δ q.2)
  dualTube := S.dualTube ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze δ q.2)
  seifert := S.seifert.comp_squeeze hδ
  dual_seifert := S.dual_seifert.comp_squeeze hδ
  map := S.map
  contMDiffOn_map := by
    simpa [coreCircle, comp_def, BorromeanTubes.squeeze_zero] using S.contMDiffOn_map
  injOn_map := by simpa [coreCircle, comp_def, BorromeanTubes.squeeze_zero] using S.injOn_map
  image_map := by simpa [coreCircle, comp_def, BorromeanTubes.squeeze_zero] using S.image_map
  orientation_map := by
    simpa [coreCircle, comp_def, BorromeanTubes.squeeze_zero] using S.orientation_map
  map_tube := fun z w hw => by
    have hne : BorromeanTubes.squeeze δ w ≠ 0 := fun h => hw (BorromeanTubes.injective_squeeze hδ.ne'
      (h.trans (BorromeanTubes.squeeze_zero δ).symm))
    have harg : (BorromeanTubes.squeeze δ w).arg = w.arg := by
      simp only [BorromeanTubes.squeeze, Complex.real_smul, OpenPartialHomeomorph.univUnitBall_apply]
      rw [Complex.arg_real_mul _ hδ, Complex.arg_real_mul _ (by positivity)]
    simp only [comp_apply]
    rw [S.map_tube z _ hne, harg]

end Canon.GordonLuecke.SurgeryPair

end
