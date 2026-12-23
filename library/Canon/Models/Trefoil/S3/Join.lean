import Canon.Models.Trefoil.S3.Small
import Canon.Models.Trefoil.S3.Unknot
import Canon.Models.Trefoil.S3.Covering
import Canon.Models.Trefoil.S3.Monodromy
import Canon.Models.Trefoil.S3.Loops

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilComplement.Join

/-- The complement of the trefoil is not homeomorphic to the complement of the great circle. -/
theorem trefoil_compl_not_homeomorph :
    IsEmpty (↥(Set.range TrefoilKnotTube.trefoil)ᶜ ≃ₜ
      ↥(Set.range TrefoilKnotTube.greatCircle)ᶜ) :=
  goal_of_pieces Small.invariance Unknot.unknot_homeomorph Unknot.loopsCommute_circle_prod
    Covering.isCoveringMap_rootCover Loops.range_trefoil Loops.not_loopsCommute_of_covering

/-- There is no homeomorphism from the complement of the trefoil in `S³` to the complement of
the great circle. -/
theorem isEmpty_homeomorph_compl :
    IsEmpty (↥(Set.range TrefoilKnotTube.trefoil)ᶜ ≃ₜ ↥(Set.range TrefoilKnotTube.greatCircle)ᶜ) :=
  trefoil_compl_not_homeomorph

/-- A homeomorphism of `S³` that carries the image of one knot onto the image of another
restricts to a homeomorphism of their complements. -/
theorem nonempty_homeomorph_compl_of_image_eq {f g : Circle → 𝕊³}
    (h : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' Set.range f = Set.range g) :
    Nonempty (↥(Set.range f)ᶜ ≃ₜ ↥(Set.range g)ᶜ) := by
  obtain ⟨h, hh⟩ := h
  exact ⟨(h.image _).trans (Homeomorph.setCongr (by rw [Set.image_compl_eq h.bijective, hh]))⟩

/-- The complement of the trefoil is not homeomorphic to the complement of the great circle. -/
theorem compl_not_homeomorph :
    ¬ Nonempty (↥(Set.range TrefoilKnotTube.trefoil)ᶜ ≃ₜ
      ↥(Set.range TrefoilKnotTube.greatCircle)ᶜ) :=
  not_nonempty_iff.2 isEmpty_homeomorph_compl

/-- No homeomorphism of `S³` carries the image of the trefoil onto the great circle. -/
theorem not_exists_homeomorph :
    ¬ ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' Set.range TrefoilKnotTube.trefoil =
      Set.range TrefoilKnotTube.greatCircle :=
  fun h => compl_not_homeomorph (nonempty_homeomorph_compl_of_image_eq h)

/-- No homeomorphism of `S³` carries the image of the trefoil onto the great circle. -/
theorem trefoil_not_coarseEquivalent_greatCircle :
    ¬ ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' Set.range TrefoilKnotTube.trefoil =
      Set.range TrefoilKnotTube.greatCircle :=
  not_exists_homeomorph

end TrefoilComplement.Join
