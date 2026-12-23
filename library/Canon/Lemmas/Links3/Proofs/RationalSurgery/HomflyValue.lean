import Canon.Lemmas.LinkPoly.HomflyMap
import Canon.Lemmas.LinkPoly.HomflyPolynomialLaws
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# The HOMFLY-PT value of the surgery formula

The surgery formula for rational surgeries computes a value of an oriented link diagram in any
commutative ring, from a unit `a` and elements `z`, `δ`, by switching crossings until the diagram is
descending. At the two variables `a`, `z` of the ring of Laurent polynomials and
`δ = (a - a⁻¹) * z⁻¹` it is the official HOMFLY-PT polynomial, and a map of rings takes this
polynomial to the value at the images of `a`, `z` and `δ`.

## Main results

* `Published3.Links.RationalSurgery.homflyValue_eq_homflyPT`
* `Published3.Links.RationalSurgery.map_homflyPT`
-/

open Diagram LaurentPolynomial FurtherProofs.RationalSurgery.LinkPoly.Descent

namespace Published3.Links.RationalSurgery

variable {R : Type*} [CommRing R]

/-- The value computed with given times, from given values of the smoothed diagrams. -/
theorem descentValue_eq (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R)
    (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) :
    descentValue a z δ Q X t = LinkPoly.Descent.descentValue a z δ Q X t := by
  induction hn : (badSet X t).card using Nat.strong_induction_on generalizing X t with
  | _ n ih =>
    rcases (badSet X t).eq_empty_or_nonempty with h | h
    · exact (descentValue_of_empty _ _ _ _ X t h).trans
        (LinkPoly.Descent.descentValue_of_empty _ _ _ _ X t h).symm
    · have hc : IsBad X t ((badSet X t).min' h) := mem_badSet.1 (Finset.min'_mem _ h)
      rw [descentValue_of_nonempty _ _ _ _ X t h,
        ih _ ((card_badSet_switched hc).trans_eq hn) (switched X ((badSet X t).min' h)) t rfl]
      exact (LinkPoly.Descent.descentValue_of_nonempty _ _ _ _ X t h).symm

/-- The chosen times are the same. -/
theorem chosenMarking_eq (X : Σ D : PD, D.Orientation) :
    chosenMarking X = LinkPoly.Descent.chosenMarking X :=
  congrArg Classical.epsilon (funext fun _ => propext
    ⟨fun h => ⟨h.injective, h.step, h.separated⟩, fun h => ⟨h.injective, h.step, h.separated⟩⟩)

/-- The value of a diagram is the one that is computed in the proofs about the HOMFLY-PT
polynomial. -/
theorem homflyValue_eq (a : Rˣ) (z δ : R) (X : Σ D : PD, D.Orientation) :
    homflyValue a z δ X = LinkPoly.Descent.homflyValue a z δ X := by
  have key : ∀ n X, homflyLevel a z δ n X = LinkPoly.Descent.homflyLevel a z δ n X := by
    intro n
    induction n with
    | zero => exact fun X => rfl
    | succ n ih =>
      intro X
      change descentValue a z δ (homflyLevel a z δ n) X (chosenMarking X) = _
      rw [descentValue_eq, funext ih, chosenMarking_eq]
      rfl
  exact key _ X

/-- **The official polynomial.** At the two variables and `δ = (a - a⁻¹) * z⁻¹` the value of a link
diagram is its HOMFLY-PT polynomial. -/
theorem homflyValue_eq_homflyPT {a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) :
    homflyValue a (T 1) (C (T 1 - T (-1)) * T (-1)) ⟨D, o⟩ = LinkPoly.homflyPT D o := by
  rw [homflyValue_eq, LinkPoly.homflyPT, LinkPoly.skeinTemplateSum,
    LinkPoly.skeinTemplateLeaves_eq_leaves]
  exact (LinkPoly.Template.sum_leaves_eq_homflyValue ha D o hD []).symm

/-- **Values in a ring.** A map of rings takes the HOMFLY-PT polynomial of a link diagram to the
value of the diagram at the images of the parameters. -/
theorem map_homflyPT (f : LaurentPolynomial (LaurentPolynomial ℤ) →+* R)
    {a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) :
    f (LinkPoly.homflyPT D o) = homflyValue (Units.map (f : _ →* R) a) (f (T 1))
      (f (C (T 1 - T (-1)) * T (-1))) ⟨D, o⟩ := by
  rw [← homflyValue_eq_homflyPT ha D o hD, homflyValue_eq, homflyValue_eq,
    LinkPoly.Descent.homflyValue_map]

end Published3.Links.RationalSurgery
