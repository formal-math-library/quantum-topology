import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Kernel
import Canon.Lemmas.Links3.Proofs.Nichols.SkewDerivation
import Canon.Published3.Nichols.Algebra

/-!
# The Nichols algebra of a diagonal braiding as a quotient

A proof in the library has its own skew derivations of the free algebra, for any matrix of scalars,
and divides by the elements whose iterated derivatives have no constant term.  For the matrix of a
braiding of diagonal type, whose entries are not zero, this is the Nichols algebra.

## Main results

In the namespace `Published3.Links.NullQuotient`:

* `rightDWord_eq`: the skew derivations along words.
* `isNull_iff`: the ideal.
* `nicholsEquiv`, `nicholsEquiv_mk`: the quotient, with the projection from the free algebra.
-/

noncomputable section

namespace Published3.Links.NullQuotient

open GarsideBaxter.FiniteGeneration.Pointed Nichols

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ)

/-- **The skew derivation along a word.** -/
theorem rightDWord_eq (w : List I) (a : FreeAlgebra k I) :
    rightDWord (fun i j => (q i j : k)) w a = wordDerivation q w a := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [rightDWord_cons, SkewDerivation.rightD_eq, ih, wordDerivation_cons]

/-- **The ideal of the Nichols algebra.** -/
theorem isNull_iff (a : FreeAlgebra k I) :
    IsNull (fun i j => (q i j : k)) a ↔ a ∈ nicholsIdeal q :=
  forall_congr' fun w => by rw [rightDWord_eq]

/-- **The Nichols algebra** is the quotient of the free algebra in the proof. -/
def nicholsEquiv : NicholsAlgebra q ≃ₐ[k] NullQuotient fun i j => (q i j : k) :=
  AlgEquiv.ofBijective (Ideal.Quotient.liftₐ (nicholsIdeal q) (nullMk _) fun a ha =>
      nullMk_eq_zero_iff.2 ((isNull_iff q a).2 ha))
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun a ha =>
        (isNull_iff q a).1 (nullMk_eq_zero_iff.1 ha),
      Ideal.Quotient.lift_surjective_of_surjective _ _ (nullMk_surjective _)⟩

/-- **The projection** from the free algebra to the Nichols algebra is the one of the proof. -/
theorem nicholsEquiv_mk (a : FreeAlgebra k I) :
    nicholsEquiv q (Ideal.Quotient.mkₐ k (nicholsIdeal q) a) = nullMk _ a :=
  rfl

end Published3.Links.NullQuotient
