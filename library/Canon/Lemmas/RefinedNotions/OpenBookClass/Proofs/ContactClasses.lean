/-
Contact classes over the integers for systems of orientations with the absolute signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.DifferenceOne

/-!
# Classes of generators for systems with the absolute signs

Two systems of orientations of a diagram with the absolute signs on a structure differ there by
signs of the generators.  So a generator has one class for both, up to sign.

## Main results

* `RefinedNotions.OpenBookClass.of_eq_of_differBySigns`: systems that differ by signs.
* `RefinedNotions.OpenBookClass.isAbsoluteFor_of_hasSignRatio`: systems with equal signs.
-/

open HeegaardFloer FloerAnalysis StatementNotions RefinedNotions.SignedNaturality Set
open FurtherProofs.ContactClass hiding integralGroup

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **The classes of a generator** for systems that differ by signs are one element up to sign. -/
theorem of_eq_of_differBySigns {n : FloerVertex X .hat s} {o o' : n.diagram.Orientations}
    {ε : n.diagram.Generator → ℤˣ} (h : DifferBySigns o o' (n.diagram.spinGenerators s) ε)
    {x : n.diagram.spinGenerators s} {a : integralGroup n o} {a' : integralGroup n o'}
    (ha : IsGeneratorClass x a) (ha' : IsGeneratorClass x a') :
    SignedFloerLimit.of n o a = SignedFloerLimit.of n o' a' := by
  have := AnalyticBridge.finite_generator n.diagram
  obtain ⟨e, he, hr⟩ := exists_equiv_of_signedBijection (c := orientedCount o n.path)
    (c' := orientedCount o' n.path) (e := Equiv.refl (n.diagram.spinGenerators s))
    (r := fun x y => x.1.1 = y.1.1) (ε := fun x => ε x.1) (fun x y =>
      ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => h ▸ rfl⟩)
    (orientedCount_of_differBySigns h)
  have h1 : SignedFloerLimit.of n o' (e a) = SignedFloerLimit.of n o a :=
    SignedFloerLimit.of_apply (.signs ε h e he)
  have hT := hr (T := fun _ : Unit => {x}) (T' := fun _ => {x}) monotone_const fun _ _ => .rfl
  rcases hT.eq_or_eq_neg (i := ()) (spans_hatChain (HasClass.cycle ha))
    (spans_hatChain (HasClass.cycle ha')) ha ha' with h2 | h2
  · exact h1.symm.trans (congrArg _ h2)
  · exact h1.symm.trans ((congrArg _ h2).trans (signedFloerLimit_of_neg o' a'))

/-- Systems with the signs of an absolute one on a structure are absolute. -/
theorem isAbsoluteFor_of_hasSignRatio {D : AnalyticDiagram X.orientation} {o₁ o : D.Orientations}
    (h : IsAbsoluteFor s o₁) (hr : ∀ ⦃x y : D.Generator⦄ (ψ : WhitneyClass
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
        y ∈ D.spinGenerators s → Orientation.HasSignRatio o₁ o ψ 1) : IsAbsoluteFor s o :=
  (isAbsoluteFor_iff_of_differBySigns (ε := 1) fun x hx y hy φ J r β hJ hr' hβ =>
    (hr φ hy J r hJ hr' β hβ).trans (by simp)).1 h

end RefinedNotions.OpenBookClass
