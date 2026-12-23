import Canon.Lemmas.Knot.GenusOneFibred.Proofs.MonodromyClasses
import Canon.Published3.Surface.TorusTwist

/-!
# Dehn twists of the torus with one hole

## Main results

* `Published3.Links.TorusTwist.twistA_eq`, `Published3.Links.TorusTwist.twistB_eq`: the twists that
  the classification of fibred knots of genus one uses are the official ones.
* `Published3.Links.TorusTwist.trefoilMonodromy_eq`: so is the monodromy of the trefoil.
-/

namespace Published3.Links.TorusTwist

open Knot

/-- The twist `b ↦ b a` is the official Dehn twist about `a`. -/
theorem twistA_eq : GenusOneFibred.twistA = torusTwistA :=
  GenusOneFibred.aut_ext (by decide)

/-- The twist `a ↦ a b⁻¹` is the official Dehn twist about `b`. -/
theorem twistB_eq : GenusOneFibred.twistB = torusTwistB :=
  GenusOneFibred.aut_ext (by decide)

/-- **The monodromy of the trefoil** is the official one. -/
theorem trefoilMonodromy_eq : GenusOneFibred.trefoilMonodromy = trefoilMonodromy := by
  simp [GenusOneFibred.trefoilMonodromy, trefoilMonodromy, twistA_eq, twistB_eq]

end Published3.Links.TorusTwist
