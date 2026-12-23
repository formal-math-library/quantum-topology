/-
The operators of surfaces on instanton homology depend on the classes of their dual maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OperatorLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign

/-!
# The operators of surfaces are additive

On a closed three-manifold with an oriented frame the operators of surfaces are additive in the maps
to the circle dual to the surfaces.  So homotopic maps have one operator.

## Main result

* `Supplements.isAdditive_muOfMap`: the operators are additive.
-/

open InstantonFloer.Admissible FurtherProofs.InstantonKnot

namespace Supplements

/-- **The operators of surfaces are additive**, for all data. -/
theorem isAdditive_muOfMap {A : Marked}
    (hF : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation))
    {a : FloerData A.orientation A.curve} (d : OrientationData a) : IsAdditive d.muOfMap := by
  obtain ⟨_, ho, -, hS⟩ := exists_isOfficial
  obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  obtain ⟨_, _, _, h1, h2⟩ := hS (.ofData d hε hF)
  exact h1.isAdditive_mu h2 (ho _)

end Supplements
