import Canon.Lemmas.Soergel.Singular.BlockAction
import Canon.Lemmas.Soergel.Singular.Base.Rings
import Canon.Soergel.Singular.Crossing

/-!
# The variables of a crossing of colours `c + 1` and one cut into two

At the start the strand of colour `c + 1` is cut in one of colour one and one of colour `c`, at
the end the slots have the colours one, one and `c`.  The variables of the crossing of colours
`c + 1` and one are polynomials in these, and at the start they take values in `Q[β]`, for the
ring `Q` of the end and the root `β` of the strand of colour one at the start.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `Soergel.Singular.Base.startVar`, `Soergel.Singular.Base.endVar`: the two substitutions.
* `Soergel.Singular.Base.outerValue`: the values at the start.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Base

/-- The degrees of the coefficients of the polynomial of a strand of colour `c`. -/
abbrev restWeight (c : ℕ) : Fin c → ℤ := fun r => 2 * ((c : ℤ) - r)

/-- The variables at the start: the strand of colour `c`, the crossing strand, the single root. -/
abbrev StartVar (c : ℕ) : Type := (Fin c ⊕ Fin 1) ⊕ Fin 1

/-- The variables at the end: two single roots and the strand of colour `c`. -/
abbrev EndVar (c : ℕ) : Type := (Fin 1 ⊕ Fin 1) ⊕ Fin c

/-- The degrees of the variables at the start. -/
abbrev startWeight (c : ℕ) : StartVar c → ℤ := Sum.elim (pairWeight c 1) (restWeight 1)

/-- The degrees of the variables at the end. -/
abbrev endWeight (c : ℕ) : EndVar c → ℤ := Sum.elim (pairWeight 1 1) (restWeight c)

variable (k : Type) [CommRing k] (c : ℕ)

/-- The polynomials in the variables at the end. -/
abbrev EndRing : Type := MvPolynomial (EndVar c) k

/-- The polynomials in `α` over those in `β` over the polynomials at the end. -/
abbrev Plane : Type := (EndRing k c)[X][X]

/-- The first root at the end. -/
def firstRoot : EndRing k c := -MvPolynomial.X (.inl (.inl 0))

/-- The second root at the end. -/
def secondRoot : EndRing k c := -MvPolynomial.X (.inl (.inr 0))

/-- The polynomial of the strand of colour `c` at the end. -/
def restPoly : (EndRing k c)[X] := monicOf fun r => MvPolynomial.X (.inr r)

theorem hasTop_restPoly : HasTop c (restPoly k c) := hasTop_monicOf _

theorem coeff_restPoly (r : Fin c) : (restPoly k c).coeff r = MvPolynomial.X (.inr r) :=
  coeff_monicOf_fin _ r

/-- The root `γ + δ - α` between the two crossings. -/
def betweenRoot : Plane k c := C (C (firstRoot k c + secondRoot k c)) - X

/-- The variables of the crossing of colours `c + 1` and one at the start. -/
def startVar : Fin (c + 1) ⊕ Fin 1 → MvPolynomial (StartVar c) k :=
  Sum.elim
    (fun r => ((X + C (MvPolynomial.X (.inr 0) : MvPolynomial (StartVar c) k)) *
      monicOf fun j : Fin c =>
        (MvPolynomial.X (.inl (.inl j)) : MvPolynomial (StartVar c) k)).coeff r)
    fun r => MvPolynomial.X (.inl (.inr r))

/-- The polynomial of the two last slots at the end. -/
def mergedPoly : (EndRing k c)[X] := (X - C (secondRoot k c)) * restPoly k c

theorem hasTop_mergedPoly : HasTop (c + 1) (mergedPoly k c) :=
  add_comm 1 c ▸ (hasTop_X_sub_C _).mul (hasTop_restPoly k c)

/-- The variables of the crossing of colours `c + 1` and one at the end. -/
def endVar : Fin 1 ⊕ Fin (c + 1) → EndRing k c :=
  Sum.elim (fun r => MvPolynomial.X (.inl (.inl r))) fun r => (mergedPoly k c).coeff r

/-- The polynomial of the strand of colour `c + 1` at the start, in terms of `β` and the end. -/
def outerPoly : (EndRing k c)[X][X] :=
  ((X - C (C (firstRoot k c))) * (mergedPoly k c).map C) /ₘ (X - C X)

/-- The values of the variables at the start of the crossing of colours `c + 1` and one. -/
def outerValue : Fin (c + 1) ⊕ Fin 1 → (EndRing k c)[X] :=
  Sum.elim (fun r => (outerPoly k c).coeff r) fun _ => -X

theorem endVar_family :
    ∀ y, MvPolynomial.IsWeightedHomogeneous (endWeight c) (endVar k c y)
      (pairWeight 1 (c + 1) y) := by
  rintro (r | r)
  · exact MvPolynomial.isWeightedHomogeneous_X k _ _
  · have : SetLike.GradedMonoid
        (MvPolynomial.weightedHomogeneousSubmodule k (endWeight c)) :=
      MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
    have h1 : IsHomogeneousPoly (MvPolynomial.weightedHomogeneousSubmodule k (endWeight c)) 2
        (X - C (secondRoot k c)) :=
      IsHomogeneousPoly.X_sub_C (neg_mem (MvPolynomial.isWeightedHomogeneous_X k _ _))
    have h2 := h1.mul (isHomogeneousPoly_monicOf k (c := fun j : Fin c =>
      (MvPolynomial.X (.inr j) : EndRing k c)) fun j =>
        MvPolynomial.isWeightedHomogeneous_X k (endWeight c) _)
    exact mem_of_eq (h2 r) (by simp [pairWeight]; ring)

theorem startVar_family :
    ∀ y, MvPolynomial.IsWeightedHomogeneous (startWeight c) (startVar k c y)
      (pairWeight (c + 1) 1 y) := by
  rintro (r | r)
  · have : SetLike.GradedMonoid
        (MvPolynomial.weightedHomogeneousSubmodule k (startWeight c)) :=
      MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
    have h1 : IsHomogeneousPoly (MvPolynomial.weightedHomogeneousSubmodule k (startWeight c)) 2
        (monicOf fun _ : Fin 1 => (MvPolynomial.X (.inr 0) : MvPolynomial (StartVar c) k)) :=
      isHomogeneousPoly_monicOf (n := 1) k fun j =>
        mem_of_eq (MvPolynomial.isWeightedHomogeneous_X k (startWeight c) _)
          (by rw [Subsingleton.elim j 0]; rfl)
    rw [show monicOf (fun _ : Fin 1 => (MvPolynomial.X (.inr 0) : MvPolynomial (StartVar c) k)) =
      X + C (MvPolynomial.X (.inr 0)) by simp [monicOf]] at h1
    have h2 := h1.mul (isHomogeneousPoly_monicOf k (c := fun j : Fin c =>
      (MvPolynomial.X (.inl (.inl j)) : MvPolynomial (StartVar c) k)) fun j =>
        MvPolynomial.isWeightedHomogeneous_X k (startWeight c) _)
    exact mem_of_eq (h2 r) (by simp [pairWeight]; ring)
  · exact MvPolynomial.isWeightedHomogeneous_X k _ _

/-- Evaluation of a polynomial at the end at `β`, under a homomorphism out of `Q[β]`. -/
theorem eval_map_C {U : Type*} [CommRing U] (φ : (EndRing k c)[X] →+* U) (F : (EndRing k c)[X]) :
    (F.map (φ.comp C)).eval (φ X) = φ F := by
  rw [eval_map, ← hom_eval₂, eval₂_C_X]

end Soergel.Singular.Base
