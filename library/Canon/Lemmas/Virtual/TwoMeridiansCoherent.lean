/-
Two parallel circles over the longitude of the thickened torus, run in the same direction or in
opposite directions: the two pairs are not stably equivalent as oriented links.
-/
import Canon.Lemmas.Virtual.CoherentPairs
import Canon.Lemmas.Virtual.CoherentTorus
import Canon.Lemmas.Virtual.TwoMeridians

/-!
# Two parallel circles over the longitude, and the same with one circle reversed  The pair `Virtual.Witnesses.twoMeridiansPair` is the thickened torus
with the longitude at level one third and two circles parallel to the meridian at level two
thirds, all run in the direction of `t ↦ e^{it}`; in `Virtual.Witnesses.twoMeridiansPairReversed`
the last circle is run backwards.

* `Virtual.Witnesses.isCoherentlyOverLinked_twoMeridiansPair`: the first pair is coherently
  over-linked;
* `Virtual.Witnesses.not_isCoherentlyOverLinked_twoMeridiansPairReversed`: the second one is
  not;
* `Virtual.Witnesses.not_orientedStablyEquivalent_twoMeridiansPair_reversed`: so the two pairs,
  which have the same surface and the same link as a subset, are not stably equivalent as
  oriented links.
-/

namespace Virtual

namespace Witnesses

open SurfaceLink

/-- Two parallel circles which pass over the longitude of the torus in the same direction: the
pair is coherently over-linked.  The map `1 - 3 s z`, in the coordinates `((z, w), s)`, vanishes
exactly on the longitude, is `1` on the lower boundary torus, and winds once around the origin
along each of the two circles. -/
theorem isCoherentlyOverLinked_twoMeridiansPair : twoMeridiansPair.IsCoherentlyOverLinked :=
  isCoherentlyOverLinked_of_meridians_over_longitude (a := third) (b := twoThirds) rfl rfl
    (0 : Fin 3) twoMeridiansPair_link_zero fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨1, twoMeridiansPair_link_one⟩
      · exact ⟨-1, twoMeridiansPair_link_two⟩

/-- Two parallel circles which pass over the longitude of the torus in opposite directions: the
pair is not coherently over-linked.  A map from the complement of the longitude winds the same
number of times along two parallel circles run in the same direction, so it cannot wind once
along both of these; and a map from the complement of one of the circles has winding zero along
the longitude, which can be lowered to the lower boundary torus. -/
theorem not_isCoherentlyOverLinked_twoMeridiansPairReversed :
    ¬ twoMeridiansPairReversed.IsCoherentlyOverLinked :=
  not_isCoherentlyOverLinked_of_opposite_meridians (a := third) (b := twoThirds)
    (i₀ := (0 : Fin 3)) (j₁ := (1 : Fin 3)) (j₂ := (2 : Fin 3)) third_lt_twoThirds
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
    twoMeridiansPairReversed_link_zero
    (fun j hj t => by
      fin_cases j
      · exact absurd rfl hj
      · exact third_lt_twoThirds
      · exact third_lt_twoThirds)
    twoMeridiansPairReversed_link_one twoMeridiansPairReversed_link_two

/-- Two parallel circles over the longitude of the thickened torus, run in the same direction,
are not stably equivalent, as an oriented link, to the same link with one of the two circles run
backwards. -/
theorem not_orientedStablyEquivalent_twoMeridiansPair_reversed :
    ¬ OrientedStablyEquivalent twoMeridiansPair twoMeridiansPairReversed := fun h =>
  not_isCoherentlyOverLinked_twoMeridiansPairReversed
    (h.isCoherentlyOverLinked_iff.1 isCoherentlyOverLinked_twoMeridiansPair)

end Witnesses

end Virtual
