import Canon.Lemmas.ComplementaryLemmas.SimpleBObject.OfElement
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the `B`-object of an element

Corollary 3.4 of Kottwitz, Points on some Shimura varieties over finite fields: for a central simple
algebra `B`, the elements up to conjugacy correspond to the simple `B`-objects up to isomorphism.
-/

open CategoryTheory

universe u

namespace CategoryTheory.SemisimpleAutPair

section Central

variable {L K B : Type u} [Field L] [Field K] [Algebra L K] [Ring B] [Algebra L B] [IsSimpleRing B]
  [Algebra.IsCentral L B] [FiniteDimensional L B]

/-- Every element has a `B`-object. -/
theorem exists_isBObjectOfElement (a : Kˣ) (ha : IsIntegral L (a : K)) :
    ∃ X : BObject L B, IsBObjectOfElement a ha X :=
  ComplementaryLemmas.SimpleBObject.exists_simple_isotypic a ha

/-- The `B`-objects of two elements are isomorphic exactly if the elements are conjugate. -/
theorem IsBObjectOfElement.nonempty_iso_iff {a b : Kˣ} {ha : IsIntegral L (a : K)}
    {hb : IsIntegral L (b : K)} {X Y : BObject L B} (hX : IsBObjectOfElement a ha X)
    (hY : IsBObjectOfElement b hb Y) :
    Nonempty (X ≅ Y) ↔ minpoly L (a : K) = minpoly L (b : K) :=
  haveI := hX.1
  haveI := hY.1
  ComplementaryLemmas.SimpleBObject.nonempty_iso_iff X Y a b ha hb hX.2 hY.2

/-- Every simple `B`-object is the object of an element of an algebraic closure. -/
theorem exists_isBObjectOfElement_of_simple [IsAlgClosed K] (X : BObject L B) [hX : Simple X] :
    ∃ (a : Kˣ) (ha : IsIntegral L (a : K)), IsBObjectOfElement a ha X :=
  let ⟨a, ha, h⟩ := ComplementaryLemmas.SimpleBObject.exists_isotypic_of_simple (K := K) X
  ⟨a, ha, hX, h⟩

/-- The chosen objects `X_a` and `X_b` are isomorphic exactly if `a` and `b` are conjugate. -/
theorem nonempty_bObjectOfElement_iso_iff (a b : Kˣ) (ha : IsIntegral L (a : K))
    (hb : IsIntegral L (b : K)) :
    Nonempty (bObjectOfElement (B := B) a ha (exists_isBObjectOfElement a ha) ≅
      bObjectOfElement b hb (exists_isBObjectOfElement b hb)) ↔
      minpoly L (a : K) = minpoly L (b : K) :=
  (exists_isBObjectOfElement a ha).choose_spec.nonempty_iso_iff
    (exists_isBObjectOfElement b hb).choose_spec

end Central

/-- Why `B` has to be central: over `ℝ`, the algebra `ℂ` has two simple objects of the type of `i`
that are not isomorphic, namely `ℂ` with the multiplication by `i` and by `-i`. -/
theorem exists_isEmpty_iso_complex (a : ℂˣ) (h : (a : ℂ) = Complex.I) :
    ∃ X Y : BObject ℝ ℂ, Simple X ∧ Simple Y ∧
      IsIsotypicObjectOfType ((BObject.forget ℝ ℂ _).obj X)
        (ofElement a (Algebra.IsIntegral.isIntegral (a : ℂ))) ∧
      IsIsotypicObjectOfType ((BObject.forget ℝ ℂ _).obj Y)
        (ofElement a (Algebra.IsIntegral.isIntegral (a : ℂ))) ∧ IsEmpty (X ≅ Y) := by
  refine ComplementaryLemmas.SimpleBObject.exists_isEmpty_iso a (-a) _ (fun h' => ?_) ?_
  · have h1 : Complex.I = -Complex.I := by rw [← h]; exact congrArg Units.val h'
    exact Complex.I_ne_zero (self_eq_neg.1 h1)
  · have h1 : Complex.conjAe (a : ℂ) = ((-a : ℂˣ) : ℂ) := by
      rw [Units.val_neg, h]
      exact Complex.conj_I
    rw [← h1, minpoly.algEquiv_eq]

end CategoryTheory.SemisimpleAutPair
