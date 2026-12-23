import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence
import Mathlib.Logic.Equiv.List

/-!
# The two notions of signed sequence agree

A signed sequence is a list of simple indices with signs. `QuantumGroup.SignedSequence` writes the
signs as units of `ℤ`, `Canon.SignedSequence` as the constructors `pos` and `neg`. The two types
correspond letter by letter, and the correspondence respects concatenation, the expansion of divided
powers and the weight.

## Main statements

* `SharedLemmasB.signedSequenceEquiv`: the correspondence, letter by letter by
  `SharedLemmasB.signedSequenceEquiv_nil`, `SharedLemmasB.signedSequenceEquiv_one_cons` and
  `SharedLemmasB.signedSequenceEquiv_neg_one_cons`.
* `SharedLemmasB.signedSequenceEquiv_append`: it respects concatenation.
* `SharedLemmasB.signedSequenceEquiv_expand`: it respects the expansion of divided powers.
* `SharedLemmasB.seqWeight_signedSequenceEquiv`: it respects the weight.
-/

noncomputable section

namespace SharedLemmasB

open QuantumGroup

variable {I : Type*}

/-- The correspondence of the two kinds of signed sequence: the letter `(1, i)` is `pos i` and the
letter `(-1, i)` is `neg i`. -/
def signedSequenceEquiv : QuantumGroup.SignedSequence I ≃ Canon.SignedSequence I :=
  Equiv.listEquivOfEquiv signedLetter

/-- The empty sequences correspond. -/
@[simp]
theorem signedSequenceEquiv_nil : signedSequenceEquiv ([] : QuantumGroup.SignedSequence I) = [] :=
  rfl

/-- The correspondence on a sequence with a first letter `E_i`. -/
@[simp]
theorem signedSequenceEquiv_one_cons (i : I) (w : QuantumGroup.SignedSequence I) :
    signedSequenceEquiv ((1, i) :: w) = .pos i :: signedSequenceEquiv w :=
  rfl

/-- The correspondence on a sequence with a first letter `F_i`. -/
@[simp]
theorem signedSequenceEquiv_neg_one_cons (i : I) (w : QuantumGroup.SignedSequence I) :
    signedSequenceEquiv ((-1, i) :: w) = .neg i :: signedSequenceEquiv w :=
  rfl

/-- The correspondence respects concatenation. -/
theorem signedSequenceEquiv_append (v w : QuantumGroup.SignedSequence I) :
    signedSequenceEquiv (v ++ w) = signedSequenceEquiv v ++ signedSequenceEquiv w :=
  List.map_append ..

/-- The correspondence respects the expansion of divided powers: each letter is repeated as often
as its exponent says. -/
theorem signedSequenceEquiv_expand (s : DividedPowerSignedSequence I) :
    signedSequenceEquiv s.expand =
      Canon.expandDivided (s.map fun p => (signedLetter (p.1, p.2.1), (p.2.2 : ℕ))) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have h : (DividedPowerSignedSequence.expand (p :: s) : QuantumGroup.SignedSequence I) =
        List.replicate p.2.2 (p.1, p.2.1) ++ DividedPowerSignedSequence.expand s := rfl
    rw [h, signedSequenceEquiv_append, ih, List.map_cons, Canon.expandDivided_cons]
    exact congrArg (· ++ _) List.map_replicate

/-- The correspondence respects the weight: the multiplicities `∑ ±i` of a sequence, paired with the
simple roots, give the sum of its signed simple roots. -/
theorem seqWeight_signedSequenceEquiv {X : Type*} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (w : QuantumGroup.SignedSequence I) :
    (C.rootDatum α h hα).seqWeight (signedSequenceEquiv w) =
      w.supportSum.sum fun i n => n • α i := by
  refine (C.seqWeight_map_signedLetter α h hα w).trans ?_
  induction w with
  | nil => simp [QuantumGroup.SignedSequence.supportSum]
  | cons s w ih =>
    have h : QuantumGroup.SignedSequence.supportSum (s :: w) =
        Finsupp.single s.2 ((s.1 : ℤˣ) : ℤ) + QuantumGroup.SignedSequence.supportSum w := rfl
    rw [List.map_cons, List.sum_cons, ih, h, Finsupp.sum_add_index' (fun i => zero_smul ℤ (α i))
      fun i m n => add_smul m n (α i), Finsupp.sum_single_index (zero_smul ℤ (α s.2))]

end SharedLemmasB
