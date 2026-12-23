/-
The groups over the integers for systems with the absolute signs have all elements up to sign.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.CanonicalVertex
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.AbsoluteClass

/-!
# Systems with the absolute signs and the canonical class

Every structure has a diagram with a canonical system of orientations, and moves lead to it from all
others.  So let the canonical systems have the absolute signs, and let moves keep these.  Then each
system with the absolute signs whose group is not trivial is in the canonical class, and each group
of a system with the absolute signs has all elements up to sign of the Floer homology.

## Main results

* `StatementNotions.SignedFloerLimit.isInCanonicalClass_of_isAbsoluteFor`: the canonical class.
* `StatementNotions.SignedFloerLimit.surjective_of_isAbsoluteFor`: one group has all elements.
-/

open FloerAnalysis FurtherProofs.ContactClass RefinedNotions.SignedNaturality

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- Every vertex has a system in the canonical class. -/
theorem exists_isInCanonicalClass (n : FloerVertex X .hat s) :
    ∃ o : n.diagram.Orientations, IsInCanonicalClass n o := by
  obtain ⟨n₀, o₀, h₀⟩ := RefinedNotions.exists_isCanonicalOrientation X .hat s
  obtain ⟨o, e, he⟩ := exists_isMoveComposite n₀ n o₀
  exact ⟨o, he.isInCanonicalClass (isInCanonicalClass h₀)⟩

variable {n : FloerVertex X .hat s} {o : n.diagram.Orientations}
  (H : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) → HasAbsoluteClass s)
include H

/-- **Systems with the absolute signs** are in the canonical class, or their group is trivial. -/
theorem isInCanonicalClass_of_isAbsoluteFor (h : IsAbsoluteFor s o)
    (h0 : Nontrivial (integralGroup n o)) : IsInCanonicalClass n o := by
  obtain ⟨n₁, o₁, h₁⟩ := RefinedNotions.exists_isCanonicalOrientation X .hat s
  obtain ⟨e, he⟩ := exists_isMoveComposite_of_isAbsoluteFor H (fun _ => h)
    (fun hpos => (H hpos).canonical h₁) h0
  exact he.symm.isInCanonicalClass (isInCanonicalClass h₁)

/-- **The group of one system with the absolute signs** has all elements of the limit. -/
theorem surjective_of_isAbsoluteFor (h : IsAbsoluteFor s o) : Function.Surjective (of n o) := by
  by_cases h0 : Nontrivial (integralGroup n o)
  · exact surjective_of_hasAbsoluteClass H (isInCanonicalClass_of_isAbsoluteFor H h h0)
  rintro ⟨⟨n', o'⟩, x⟩
  refine ⟨0, Quot.sound (.inr ⟨fun _ => rfl, fun h' => by_contra fun hx => h0 ?_⟩)⟩
  have h1 : Nontrivial (integralGroup n' o') := ⟨x, 0, hx⟩
  obtain ⟨e, -⟩ := exists_isMoveComposite_of_isAbsoluteFor H
    (fun hpos => (H hpos).isAbsoluteFor h' h1) (fun _ => h) h1
  exact e.symm.toEquiv.nontrivial

end StatementNotions.SignedFloerLimit
