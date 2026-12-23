import Canon.Lemmas.Soergel.Singular.Restriction
import Canon.Lemmas.Soergel.Singular.Homogeneous
import Canon.Lemmas.Soergel.Singular.SignedCrossing

/-!
# A crossing of two strands with one of them split

For three blocks of variables there are the complexes of a crossing of the first two and of the
last two blocks.  The two composites, in which one strand crosses the two others one after the
other, restrict on the left to the blocks in which these two are one; they are to be compared
with the single crossing tensored with the polynomials of the three blocks at the end.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `Soergel.Singular.Split.sourceHi`, `Soergel.Singular.Split.targetHi`: the second strand is
  split into `x` and `y`.
* `Soergel.Singular.Split.sourceLo`, `Soergel.Singular.Split.targetLo`: the first strand is.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Split

open GradedBimoduleComplex

/-- The degrees of the variables of three blocks. -/
abbrev tripleWeight (a b c : ℕ) : (Fin a ⊕ Fin b) ⊕ Fin c → ℤ :=
  Sum.elim (pairWeight a b) fun r => 2 * ((c : ℤ) - r)

variable (k : Type) [CommRing k]

/-- The crossing of the first two of three blocks. -/
def crossingFst (e : Bool) (a b c : ℕ) :
    GradedBimoduleComplex k (tripleWeight a b c) (tripleWeight b a c) :=
  (signedCrossing k a b e).extendScalars fun r : Fin c => 2 * ((c : ℤ) - r)

/-- The first block goes to the end. -/
def rotate {α β γ : Type} : (α ⊕ β) ⊕ γ → (β ⊕ γ) ⊕ α :=
  Sum.elim (Sum.elim .inr fun r => .inl (.inl r)) fun r => .inl (.inr r)

theorem weight_rotate (a b c : ℕ) (x : (Fin a ⊕ Fin b) ⊕ Fin c) :
    Sum.elim (pairWeight b c) (fun r : Fin a => 2 * ((a : ℤ) - r)) (rotate x) =
      tripleWeight a b c x := by
  rcases x with (r | r) | r <;> rfl

/-- The crossing of the last two of three blocks. -/
def crossingSnd (e : Bool) (a b c : ℕ) :
    GradedBimoduleComplex k (tripleWeight a b c) (tripleWeight a c b) :=
  ((signedCrossing k b c e).extendScalars fun r : Fin a => 2 * ((a : ℤ) - r)).comap rotate rotate
    (weight_rotate a b c) (weight_rotate a c b)

/-- The polynomial of a block with its variables as coefficients. -/
def genericPoly {τ : Type} {n : ℕ} (v : Fin n → τ) : (MvPolynomial τ k)[X] :=
  monicOf fun r => MvPolynomial.X (v r)

/-- The first two of three blocks as one. -/
def mergeFst (x y c : ℕ) : Fin (x + y) ⊕ Fin c → MvPolynomial ((Fin x ⊕ Fin y) ⊕ Fin c) k :=
  Sum.elim
    (fun r => (genericPoly k (fun s : Fin x => (.inl (.inl s) : (Fin x ⊕ Fin y) ⊕ Fin c)) *
      genericPoly k fun s : Fin y => (.inl (.inr s) : (Fin x ⊕ Fin y) ⊕ Fin c)).coeff r)
    fun r => MvPolynomial.X (.inr r)

/-- The last two of three blocks as one. -/
def mergeSnd (a x y : ℕ) : Fin a ⊕ Fin (x + y) → MvPolynomial ((Fin a ⊕ Fin x) ⊕ Fin y) k :=
  Sum.elim (fun r => MvPolynomial.X (.inl (.inl r)))
    fun r => (genericPoly k (fun s : Fin x => (.inl (.inr s) : (Fin a ⊕ Fin x) ⊕ Fin y)) *
      genericPoly k fun s : Fin y => (.inr s : (Fin a ⊕ Fin x) ⊕ Fin y)).coeff r

variable {k}

theorem isHomogeneousPoly_genericPoly {τ : Type} {w : τ → ℤ} {n : ℕ} (v : Fin n → τ)
    (hv : ∀ r, w (v r) = 2 * ((n : ℤ) - r)) :
    IsHomogeneousPoly (MvPolynomial.weightedHomogeneousSubmodule k w) (2 * n)
      (genericPoly k v) := by
  have : SetLike.GradedMonoid (MvPolynomial.weightedHomogeneousSubmodule k w) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  refine isHomogeneousPoly_monicOf k fun r => ?_
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule, ← hv r]
  exact MvPolynomial.isWeightedHomogeneous_X k w (v r)

theorem coeff_genericPoly_mul_mem {τ : Type} {w : τ → ℤ} {x y : ℕ} {u : Fin x → τ}
    {v : Fin y → τ} (hu : ∀ r, w (u r) = 2 * ((x : ℤ) - r))
    (hv : ∀ r, w (v r) = 2 * ((y : ℤ) - r)) (r : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w ((genericPoly k u * genericPoly k v).coeff r)
      (2 * (((x + y : ℕ) : ℤ) - r)) := by
  have : SetLike.GradedMonoid (MvPolynomial.weightedHomogeneousSubmodule k w) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
  refine mem_of_eq
    (((isHomogeneousPoly_genericPoly u hu).mul (isHomogeneousPoly_genericPoly v hv)) r) ?_
  push_cast
  ring

theorem mergeFst_family (x y c : ℕ) :
    IsHomogeneousFamily (tripleWeight x y c) (pairWeight (x + y) c) (mergeFst k x y c) := by
  rintro (r | r)
  · simp only [mergeFst, pairWeight, Sum.elim_inl]
    refine coeff_genericPoly_mul_mem ?_ ?_ (r : ℕ) <;> intro s <;> rfl
  · exact MvPolynomial.isWeightedHomogeneous_X k (tripleWeight x y c) (.inr r)

theorem mergeSnd_family (a x y : ℕ) :
    IsHomogeneousFamily (tripleWeight a x y) (pairWeight a (x + y)) (mergeSnd k a x y) := by
  rintro (r | r)
  · exact MvPolynomial.isWeightedHomogeneous_X k (tripleWeight a x y) (.inl (.inl r))
  · simp only [mergeSnd, pairWeight, Sum.elim_inr]
    refine coeff_genericPoly_mul_mem ?_ ?_ (r : ℕ) <;> intro s <;> rfl

variable (k)

/-- A strand of colour `a` crosses strands of colours `x` and `y` in turn; these two are one
block on the left. -/
def sourceHi (e : Bool) (a x y : ℕ) :
    GradedBimoduleComplex k (pairWeight a (x + y)) (tripleWeight x y a) :=
  ((crossingFst k e a x y).tensor (crossingSnd k e x a y)).restrictLeft (mergeSnd k a x y)
    (mergeSnd_family a x y)

/-- The crossing of colours `a` and `x + y`, extended to the three blocks at the end. -/
def targetHi (e : Bool) (a x y : ℕ) :
    GradedBimoduleComplex k (pairWeight a (x + y)) (tripleWeight x y a) :=
  (signedCrossing k a (x + y) e).tensor
    ((regularGraded k (tripleWeight x y a)).restrictLeft (mergeFst k x y a)
      (mergeFst_family x y a))

/-- Strands of colours `y` and `x` in turn cross a strand of colour `b`; these two are one block
on the left. -/
def sourceLo (e : Bool) (x y b : ℕ) :
    GradedBimoduleComplex k (pairWeight (x + y) b) (tripleWeight b x y) :=
  ((crossingSnd k e x y b).tensor (crossingFst k e x b y)).restrictLeft (mergeFst k x y b)
    (mergeFst_family x y b)

/-- The crossing of colours `x + y` and `b`, extended to the three blocks at the end. -/
def targetLo (e : Bool) (x y b : ℕ) :
    GradedBimoduleComplex k (pairWeight (x + y) b) (tripleWeight b x y) :=
  (signedCrossing k (x + y) b e).tensor
    ((regularGraded k (tripleWeight b x y)).restrictLeft (mergeSnd k b x y)
      (mergeSnd_family b x y))

end Soergel.Singular.Split
