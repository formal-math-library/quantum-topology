import Canon.Lemmas.Port.Knot.FramingClassification
import Canon.Lemmas.Port.Notions.Knot.Diagram.Plane
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Floor.Ring
import Canon.Lemmas.Port.Knot.Reidemeister.Labels
import Canon.Lemmas.Port.Knot.SkeinRealisation.Corner
import Canon.Lemmas.Port.Knot.GenericProjection
import Canon.Lemmas.Port.Knot.KnotFramingNumber

/-!
# Framings with one framing number are deformations of each other

A framing of a knot is determined up to deformation by its framing number: an isotopy puts the
knot in general position, and there every framing is a turned blackboard field, with one more
turn for one more in the framing number.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Port.SpatialFramedLink

/-- The components of any link carry framings with any given framing numbers. -/
theorem exists_framingNumber_eq_apply (L : Link) (n : Fin L.numComponents → ℤ) :
    ∃ (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ i, IsFraming (L.curve i) (v i)),
      ∀ i, (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber i = n i := by
  -- a number common to all components is enough, as each number sees one component only
  have hex : ∀ i, ∃ v, IsFraming (L.curve i) v ∧ HasPushOffLinking (L.curve i) v (n i) := by
    intro i
    obtain ⟨⟨M, v, hv⟩, rfl, hn⟩ := exists_toLink_eq_framingNumber L (n i)
    refine ⟨v i, hv i, ?_⟩
    have h := hasPushOffLinking_framingNumber ⟨_, v, hv⟩ i
    rwa [hn i] at h
  choose v hv hn using hex
  exact ⟨v, hv, fun i => framingNumber_eq_of_hasPushOffLinking _ i (hn i)⟩

end Port.SpatialFramedLink
