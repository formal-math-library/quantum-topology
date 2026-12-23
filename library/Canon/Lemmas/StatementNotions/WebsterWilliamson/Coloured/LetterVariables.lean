import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CrossingHom

/-!
# The outer edges of the web of a letter

The variables of the colours before and after a letter act on the bimodule of the crossing. In the
ring of the web of the letter, they are the classes of the outer edges.

## Main definitions

* `WebsterWilliamson.LetterRing.leftVar`, `WebsterWilliamson.LetterRing.rightVar`: the variables.

## Main results

* `WebsterWilliamson.IsLetterWeb.Agree.apply_left`,
  `WebsterWilliamson.IsLetterWeb.Agree.apply_right`.
-/

open Polynomial Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {n N : ℕ} (k : Type) [CommRing k] (μ : Fin n → ℕ) (j : Fin (n - 1)) (i : ℕ)

namespace LetterRing

/-- A variable of the colours before the letter. -/
def leftVar (y : ColourVar μ) : LetterRing k μ j i :=
  Sum.elim (fun x ↦ square k μ j i (leftValue k _ _ i x))
    (fun x ↦ other k μ j i (MvPolynomial.X x)) (leftStrandVar μ j y)

variable {k μ j i} in
theorem leftVar_other (y : OtherVar μ j) :
    leftVar k μ j i y.1 = other k μ j i (MvPolynomial.X y) := by
  rw [leftVar, leftStrandVar, dif_neg y.2.1, dif_neg y.2.2, Sum.elim_inr]

/-- A variable of the colours after the letter. -/
def rightVar (y : ColourVar (μ ∘ adjSwap n j)) : LetterRing k μ j i :=
  Sum.elim (fun x ↦ square k μ j i (rightValue k _ _ i x))
    (fun x ↦ other k μ j i (MvPolynomial.X x)) (rightStrandVar μ j y)

/-- The monic polynomial of a slot before the letter. -/
def leftPoly (s : Fin n) : (LetterRing k μ j i)[X] :=
  if s = lo n j then squarePoly k μ j i .common * squarePoly k μ j i .leftFirst
  else if s = hi n j then squarePoly k μ j i .leftSecond else otherPoly k μ j i s

theorem coeff_leftPoly (y : ColourVar μ) :
    (leftPoly k μ j i y.1).coeff y.2 = leftVar k μ j i y := by
  rw [leftVar, leftStrandVar, leftPoly]
  split_ifs with h h'
  · rw [squarePoly, squarePoly, ← Polynomial.map_mul, coeff_map]
    rfl
  · rw [squarePoly, coeff_map]
    rfl
  · rw [otherPoly, coeff_monicOf_fin, dif_pos ⟨h, h'⟩]
    rfl

/-- The monic polynomial of a slot after the letter. -/
def rightPoly (s : Fin n) : (LetterRing k μ j i)[X] :=
  if s = lo n j then squarePoly k μ j i .common * squarePoly k μ j i .rightFirst
  else if s = hi n j then squarePoly k μ j i .rightSecond else otherPoly k μ j i s

theorem coeff_rightPoly (y : ColourVar (μ ∘ adjSwap n j)) :
    (rightPoly k μ j i y.1).coeff y.2 = rightVar k μ j i y := by
  rw [rightVar, rightStrandVar, rightPoly]
  split_ifs with h h'
  · rw [squarePoly, squarePoly, ← Polynomial.map_mul, coeff_map]
    rfl
  · rw [squarePoly, coeff_map]
    rfl
  · have hy : (μ ∘ adjSwap n j) y.1 = μ y.1 := congrArg μ (adjSwap_apply_of_ne j h h')
    refine (coeff_monicOf_fin _ (Fin.cast hy y.2)).trans ?_
    rw [dif_pos ⟨h, h'⟩]
    rfl

end LetterRing

namespace IsLetterWeb.Agree

variable {k μ j i} {K : Fin 3 → Set ℕ} {hN : ∑ a, μ a = N}
  {hN' : ∑ a, (μ ∘ adjSwap n j) a = N} {hν : ∑ a, levelColours μ j i a = N} {B : Type*}
  [CommRing B] [Algebra k B] {φ : (openWeb (N := N) K).ring k →ₐ[k] B}
  {ψ : LetterRing k μ j i →ₐ[k] B} (hK : IsLetterWeb μ j i K) (h : Agree K hN hN' hν φ ψ)

include hK h

/-- The variables before the letter are the classes of the first edge. -/
theorem apply_left (y : ColourVar μ)
    (hy : cableVar k μ hN y ∈ blockInvariants k ((openWeb K).edge (0 : Fin 4))) :
    φ ((openWeb K).edgeClass k (0 : Fin 4) ⟨_, hy⟩) = ψ (LetterRing.leftVar k μ j i y) := by
  have hp := (openWeb K).edgeClass_left_eq_right (R := k) (0 : Fin 3)
    (blockInvariants_mono (fun _ _ h ↦ openWeb.edge_zero_eq_iff.2 h) hy)
  refine (congrArg φ hp).trans (((h.left.before (lo_ne_hi n j) hK.slot_eq_or y.1).apply_coeff
    (r := y.2) _).trans ?_)
  rw [← LetterRing.coeff_leftPoly, LetterRing.leftPoly]
  refine .trans ?_ (coeff_map ψ.toRingHom _)
  split_ifs
  exacts [by rw [Polynomial.map_mul], rfl, rfl]

/-- The variables after the letter are the classes of the last edge. -/
theorem apply_right (y : ColourVar (μ ∘ adjSwap n j))
    (hy : cableVar k _ hN' y ∈ blockInvariants k ((openWeb K).edge (3 : Fin 4))) :
    φ ((openWeb K).edgeClass k (3 : Fin 4) ⟨_, hy⟩) = ψ (LetterRing.rightVar k μ j i y) := by
  have hp := (openWeb K).edgeClass_left_eq_right (R := k) (2 : Fin 3)
    (blockInvariants_mono (fun _ _ h ↦ openWeb.edge_last_eq_iff.2 h) hy)
  refine (congrArg φ hp).symm.trans (((h.right.before (lo_ne_hi n j) hK.slot_eq_or' y.1).apply_coeff
    (r := y.2) _).trans ?_)
  rw [← LetterRing.coeff_rightPoly, LetterRing.rightPoly]
  refine .trans ?_ (coeff_map ψ.toRingHom _)
  split_ifs
  exacts [by rw [Polynomial.map_mul], rfl, rfl]

end IsLetterWeb.Agree

end WebsterWilliamson
