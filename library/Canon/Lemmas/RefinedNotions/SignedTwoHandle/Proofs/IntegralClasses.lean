/-
The elements up to sign of Floer homology over the integers as one theory of classes.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.OfficialReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SurfaceParts
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.MoveLoops

/-!
# The theory of classes over the integers

The Floer groups over the integers are read in the groups of pairs of handlebodies with signs, and
simple exchanges of circles have natural morphisms there.  So the elements up to sign of the Floer
homology of all based manifolds are the classes of one theory.

## Main definition

* `RefinedNotions.SignedNaturality.integralClasses`: the theory of classes.

## Main results

* `RefinedNotions.SignedNaturality.hasStructures_integralClasses`: pairs of handlebodies without
  classes have no values.
* `RefinedNotions.SignedNaturality.goesTo_integralClasses`: the image of an element under a two-handle
  turned around.
-/

noncomputable section

open Set FloerAnalysis FurtherTheory.FloerNaturality StatementNotions StatementNotions.SignedFloerLimit
open FarFloer.ContactIndependence
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold Polynomial ENNReal

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The Floer groups over the integers** as groups of pairs of handlebodies with signs. -/
abbrev integralReading {X : BasedThreeManifold} (s : X.SpinClass) :
    PlainReading s signedNecks.pairModel :=
  (signedGroups s).plainReading signedNecks

/-- Moves carry the readings of an element along. -/
theorem isNatural_integralReading {X : BasedThreeManifold} (s : X.SpinClass) :
    (integralReading s).IsNatural :=
  (signedStabilisations s).isNatural (signedNecks.towersAgree fun m κ _ _ _ _ _ _ _ r =>
    have := finite_basis_circleComplex (classMap κ) m r
    ClassComplex.residuallyFinite_aut _) hasAbsoluteClass

/-- **The theory of classes over the integers**: the elements of Floer homology up to sign, with the
morphisms of simple exchanges. -/
def integralClasses : ClassTheory :=
  signedClasses (fun s => integralReading s) (fun s => isNatural_integralReading s)
    (surjective_of_isAbsoluteFor hasAbsoluteClass)
    (simpleHoms hasPureExchanges_signedSurfaces signedNecks) fun h =>
      h.chern.isPureExchange.lower_eq

/-- **Pairs of handlebodies without classes** have no values. -/
theorem hasStructures_integralClasses : integralClasses.HasStructures :=
  fun _ _ _ _ _ _ hn hd hl hu => (exists_isDiagramPair_or_isZero isDetectedByParts_signedSurfaces
    signedNecks (fun t => signedGroups t) hn hd hl hu).imp_right fun h => ⟨h.eq_of_tgt⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path} {E : DualTube X X₀ T}
  {W : BasedSide X} {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
  {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
    n.diagram.integralHomology o n.path .hat univ}

/-- **The image of an element** under a two-handle turned around, when it lies in one structure: the
element goes to it at the side of the two-handle. -/
theorem goesTo_integralClasses
    (hE : ∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = c (E.toBase y, 1))
    (hW : n.side = turnedSide W) (hm : IsIntegralTwoHandleMap σ o₀ o m) (h₀ : IsAbsoluteFor k o₀)
    (ho : ∀ t, HasTriangle σ k t → IsAbsoluteFor t o) {x₀ : integralGroup n₀ o₀} {a}
    (ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a) {x : integralGroup n o}
    (hx : IsOpenBookClass.IsInSummand n o x (m a)) :
    integralClasses.GoesTo E W (SignedFloerLimit.of n₀ o₀ x₀) (SignedFloerLimit.of n o x) :=
  goesTo_of_isInSummand (hof := surjective_of_isAbsoluteFor hasAbsoluteClass)
    (hR := fun h => h.chern.isPureExchange.lower_eq) hE hasStructures_integralClasses
      (isReadByExchanges signedNecks hm h₀ ho) hW ha hx

end RefinedNotions.SignedNaturality


