/-
Moves between vertices keep the systems of orientations with the absolute signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.Stabilisations
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TriangleLabels
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.UnchangedLabels

/-!
# Moves and the absolute signs

Each move between vertices of positive genus with a nontrivial group leads from systems of
orientations with the absolute signs to such systems, and from others to others.

## Main result

* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_isSignedStepMap`: all moves.
-/

open Set FloerAnalysis StatementNotions
open scoped Polynomial ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hg : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
include hg

/-- **Changes of the analytic choices** keep the systems with the absolute signs. -/
theorem isAbsoluteFor_iff_of_isSignedPerturbation (h : IsSignedPerturbation o o' e) :
    IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  induction h with
  | count => rfl
  | unchanged small ho =>
    obtain ⟨Φ, hΦ, hi⟩ := ho.exists_isTransportedImage
    exact isAbsoluteFor_iff_of_isTransportedImage (hg _)
      (small.isImageDiagram (right_mem_Icc.2 zero_le_one)) hΦ hi
  | trans _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Moves between nontrivial groups** keep the systems with the absolute signs. -/
theorem isAbsoluteFor_iff_of_isSignedStepMap (h : IsSignedStepMap n n' o o' e)
    (h0 : Nontrivial (integralGroup n o)) : IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  induction h with
  | signs ε hε => exact isAbsoluteFor_iff_of_differBySigns hε
  | diffeomorphism d hd h hh Φ hΦ ho =>
    exact isAbsoluteFor_iff_of_isImageOrientation (hg _) hd hh hΦ ho
  | perturbation e he => exact isAbsoluteFor_iff_of_isSignedPerturbation hg he
  | upper σ e he => exact isAbsoluteFor_iff_of_isSignedUpperMap (hg _) h0 he
  | lower σ e he => exact isAbsoluteFor_iff_of_isSignedLowerMap (hg _) h0 he
  | stabilisation K hs hK ε J' stretched long m hm =>
    exact isAbsoluteFor_iff_of_isSignedStabilisationMap (hg _) hm
  | symm e _ ih => exact (ih e.toEquiv.nontrivial).symm

end RefinedNotions.SignedNaturality

end
