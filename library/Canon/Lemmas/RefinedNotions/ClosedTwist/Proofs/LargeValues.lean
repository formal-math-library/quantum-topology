/-
Floer groups vanish where the first Chern class is larger on a surface than its genus allows.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.LimitVanishing
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.CanonicalAbsolute
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.AllLaws
import Canon.MonopoleFloer.HeegaardFloer.Proofs

/-!
# The adjunction inequality for Heegaard Floer groups

The monopole groups vanish where the first Chern class takes a value larger than `2 g - 2` on a
surface of genus `g ≥ 1` (Kronheimer and Mrowka, *Monopoles and three-manifolds*).  By the theorem
of Kutluhan, Lee and Taubes so do the plus groups over the integers, and with them the hat group
over the field with two elements.

## Main results

* `RefinedNotions.ClosedTwist.exists_subsingleton_plus_of_lt_abs`: a diagram whose plus group is zero.
* `RefinedNotions.ClosedTwist.subsingleton_floerLimit_of_lt_abs`: the hat group of a based manifold.
-/

open HeegaardFloer FloerAnalysis StatementNotions RefinedNotions.SignedNaturality
open FloerTheory.CorrectionTermTests (isAdmissibleFor_plus_of_infinity)
open scoped Manifold

namespace RefinedNotions.ClosedTwist

variable {X : BasedThreeManifold} {s : X.SpinClass} {θ : X.carrier → ℂ} {g : ℕ} {k : ℤ}
  (hθ : Surface.IsOfType ↥{y | θ y = 1} g 0 0) (hg : 1 ≤ g)
  (hreg : ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0)
  (hk : MonopoleFloer.HasChernValue X.orientation s θ k) (hlt : 2 * (g : ℤ) - 2 < |k|)
include hθ hg hreg hk hlt

/-- **The adjunction inequality** for the plus group over the integers of one diagram, for a system
with the absolute signs.  The surface is a level of a map to the circle. -/
theorem exists_subsingleton_plus_of_lt_abs :
    ∃ (n : FloerVertex X .hat s) (o : n.diagram.Orientations), 0 < n.diagram.genus ∧
      IsAbsoluteFor s o ∧
        Subsingleton (n.diagram.integralHomology o n.path .plus (n.diagram.spinGenerators s)) := by
  obtain ⟨n, o, hd, hc, ho⟩ := exists_isCanonicalOrientation_isAbsoluteFor X .hat s
  obtain ⟨-, ⟨B, hB⟩, hAB⟩ :=
    MonopoleFloer.exists_linearEquiv_isPlusHomology_isCheckHomology_proved X.carrier X.orientation s
  have := FurtherProofs.MonopoleKnot.allLaws.subsingleton_of_lt_abs X.orientation hθ hg hreg hk
    hlt hB
  obtain ⟨e⟩ := hAB _ _ ⟨n.diagram, o, hc, holdsForGenericPath_integralHomology_equiv (by omega)
    (isAdmissibleFor_plus_of_infinity hc.1) o n.mem_generic⟩ hB
  exact ⟨n, o, hd, ho, e.injective.subsingleton⟩

/-- **The adjunction inequality** for the hat group of a based manifold. -/
theorem subsingleton_floerLimit_of_lt_abs : Subsingleton (FloerLimit X .hat s) :=
  let ⟨n, _, hd, _, h⟩ := exists_subsingleton_plus_of_lt_abs hθ hg hreg hk hlt
  subsingleton_floerLimit_of_plus n hd h

end RefinedNotions.ClosedTwist
