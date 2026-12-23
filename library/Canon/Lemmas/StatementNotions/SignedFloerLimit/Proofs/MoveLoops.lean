/-
Loops of moves between Heegaard pairs act on the Floer groups over the integers by signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairTowers
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Automorphisms
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.CanonicalAbsolute
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SignedStabilisations
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StabilisedGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StepLabels
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.AbsoluteClass

/-!
# Loops of moves

When no diagram of a manifold has genus zero, the moves keep the systems of orientations with the
absolute signs, and the canonical systems have them.  For such systems the Floer groups over the
integers are read as groups of pairs of handlebodies, where loops of moves act by signs.

## Main results

* `StatementNotions.SignedFloerLimit.hasAbsoluteClass`: the statement.
-/

open FloerAnalysis RefinedNotions.SignedNaturality
open scoped ENNReal Polynomial

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Loops of moves act by signs** on the groups of systems with the absolute signs.  Moves keep
these systems, and the canonical ones are among them. -/
theorem hasAbsoluteClass (hg : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) :
    HasAbsoluteClass s := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let B := signedNecks
  let G := signedStabilisations s
  have hB : B.pairModel.toBendTheory.TowersAgree := B.towersAgree fun m κ => fun r =>
    have := finite_basis_circleComplex (classMap κ) m r
    ClassComplex.residuallyFinite_aut _
  have hstep {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
      (h0 : Nontrivial (integralGroup n o)) (h : IsSignedStepMap n n' o o' e) :
      IsAbsoluteFor s o ↔ IsAbsoluteFor s o' :=
    isAbsoluteFor_iff_of_isSignedStepMap hg h h0
  exact {
    loop := exists_isGroupoid hB (fun _ => G.groupReading) fun _ _ _ _ _ _ h0 h => hstep h0 h
    step := hstep
    canonical := fun h => isAbsoluteFor_of_isCanonicalOrientation (hg _) h }

end StatementNotions.SignedFloerLimit
