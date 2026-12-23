import Canon.AlgebraicTopology.StableHomotopy.EquivariantSmash
import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Lemmas.StableHomotopy.LoopSuspension

/-!
# The action on the suspension of a naive `G`-spectrum

The group acts on the suspension `X ∧ S¹` of a naive `G`-spectrum `X` through `X`: the action of
a group element on the suspension, as a map of spectra, is the suspension of its action on `X`.
-/

universe u

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- The action of an element of `G` on the suspension of a naive `G`-spectrum is the suspension
of its action on the spectrum. -/
theorem suspension_actMap (X : GSpectrum.{u} G) (g : G) :
    X.suspension.actMap g = SequentialSpectrum.suspensionMap (X.actMap g) :=
  SequentialSpectrum.hom_ext fun n z => by
    induction z using Quot.ind
    rfl

end GSpectrum
