/-
The positive canonical basis from the mixed Hodge–Riemann property.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.WordDecomposition
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Lefschetz
import Canon.Lemmas.QuantumGroup.Positivity.Objects.PositiveBasis

/-!
# Positivity from the mixed Hodge–Riemann property

The ring of a configuration without fixed points is zero, so it has the mixed Hodge–Riemann
property trivially.  Hence the property for the configurations of words that have a fixed point
gives a positive canonical basis for every symmetric datum.

* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_isEmpty`: no fixed points.
* `QuantumGroup.PositivityRoute.exists_positive_basis_of_isMixedHR`: the positive basis.
-/

open scoped RatFunc

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- A configuration without fixed points has the mixed Hodge–Riemann property. -/
theorem IsValidWith.isMixedHR_of_isEmpty (h : c.IsValidWith arr) [IsEmpty (c.Point arr)]
    (K : Set (c.CohomologyRing arr)) (C : c.CohomologyRing arr) (e : ℕ) :
    IsMixedHR h.lefschetz K C e := by
  have := h.lefschetz.finite
  have : Subsingleton (c.CohomologyRing arr) :=
    Module.finrank_zero_iff.1 (h.finrank_cohomologyRing.trans Fintype.card_eq_zero)
  refine fun i j _ l _ x _ => ⟨fun _ => Subsingleton.elim _ _, fun l₀ _ _ =>
    ⟨?_, fun _ => Subsingleton.elim _ _⟩⟩
  rw [Subsingleton.elim (C * (∏ t, l t) * x * x) 0, map_zero, mul_zero]

end HodgeRiemann.Configuration

namespace QuantumGroup.PositivityRoute

open HodgeRiemann

/-- The mixed Hodge–Riemann property of the configurations of words with a fixed point gives a
positive canonical basis for every symmetric datum. -/
theorem exists_positive_basis_of_isMixedHR
    (hHR : ∀ (n : ℕ) (C' : CartanDatum (Fin n)) (ν : Fin n → ℕ) (N : ℕ) (w : Word ν),
      Nonempty ((Stage.tower ν N).config.Point (wordArrows C' w N)) →
        IsMixedHR (wordLefschetz C' w N)
          ((Stage.tower ν N).config.ampleCone (wordArrows C' w N)) 1 (wordLefschetz C' w N).dim)
    {I : Type*} [Finite I] (C : CartanDatum I) (hC : ∀ i, C.pairing i i = 2) :
    ∃ B : Set (LusztigAlgebraB C), LusztigAlgebraB.IsCanonicalBasisUpToSign C B ∧
      ((1 : LusztigAlgebraB C) ∈ B ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ B) ∧
      (∀ b ∈ B, ∀ b' ∈ B, ∃ c : B →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : B →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ B, ∃ d : B × B →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : B × B →₀ RatFunc ℚ, LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) :=
  exists_positive_basis_of_hasCentredDecomposition C hC fun n C' _ ν =>
    hasCentredDecomposition_of_isMixedHR C' ν fun N w => by
      rcases isEmpty_or_nonempty ((Stage.tower ν N).config.Point (wordArrows C' w N)) with h | h
      · exact (isValidWith_word C' w).isMixedHR_of_isEmpty _ _ _
      · exact hHR n C' ν N w h

end QuantumGroup.PositivityRoute
