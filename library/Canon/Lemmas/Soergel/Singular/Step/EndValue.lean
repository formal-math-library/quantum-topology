import Canon.Lemmas.Soergel.Singular.Step.Rings
import Canon.Lemmas.Soergel.Singular.Split.Local

/-!
# The variables at the end of the two crossings

The polynomials of the blocks of sizes `c`, one and `a` at the end act on the rings of the step
through the values of the variables of `R^{a, c+1}` and `R^{c, 1, a}`.  The variable of the block of
size one is the coefficient of `T ^ 0` of `T - γ`, so it acts as `-γ`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.map_genericPoly_one`: the polynomial of the block of size one is `T - γ`.
* `Soergel.Singular.aeval_mergeFst_inl`: the merged block is the product of the two polynomials.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable {k : Type} [CommRing k] {a c : ℕ} {U : Type*} [CommRing U] [Algebra k U]

/-- The values of the variables at the end. -/
def tripleValue (v : StepVar a c → U) : (Fin c ⊕ Fin 1) ⊕ Fin a → U :=
  Sum.elim (Sum.elim (fun r => v (.inr (.inl r))) fun _ => -v (.inr (.inr (.inr ()))))
    fun r => v (.inr (.inr (.inl r)))

omit [Algebra k U] in
@[simp] theorem tripleValue_first (v : StepVar a c → U) (r : Fin c) :
    tripleValue v (.inl (.inl r)) = v (.inr (.inl r)) := rfl

omit [Algebra k U] in
@[simp] theorem tripleValue_single (v : StepVar a c → U) (r : Fin 1) :
    tripleValue v (.inl (.inr r)) = -v (.inr (.inr (.inr ()))) := rfl

omit [Algebra k U] in
@[simp] theorem tripleValue_last (v : StepVar a c → U) (r : Fin a) :
    tripleValue v (.inr r) = v (.inr (.inr (.inl r))) := rfl

omit [Algebra k U] in
/-- A ring map of the values gives the values of the images. -/
theorem map_tripleValue {V : Type*} [CommRing V] (φ : U →+* V) (v : StepVar a c → U)
    (y : (Fin c ⊕ Fin 1) ⊕ Fin a) : φ (tripleValue v y) = tripleValue (fun x => φ (v x)) y := by
  rcases y with (r | r) | r <;> simp

/-- The polynomial of a block in the values is the monic polynomial of the values. -/
theorem map_genericPoly {τ : Type} {n : ℕ} (g : τ → U) (u : Fin n → τ) :
    (Split.genericPoly k u).map (MvPolynomial.aeval g).toRingHom = monicOf fun r => g (u r) := by
  simp [Split.genericPoly, map_monicOf]

omit [Algebra k U] in
/-- A monic polynomial of degree one. -/
theorem monicOf_single (v : Fin 1 → U) : monicOf v = X + Polynomial.C (v 0) := by
  simp [monicOf]

/-- The polynomial of the block of size one is `T - γ`. -/
theorem map_genericPoly_one (v : StepVar a c → U) :
    (Split.genericPoly k fun s : Fin 1 => (.inl (.inr s) : (Fin c ⊕ Fin 1) ⊕ Fin a)).map
        (MvPolynomial.aeval (tripleValue v)).toRingHom =
      X - Polynomial.C (v (.inr (.inr (.inr ())))) := by
  rw [map_genericPoly, monicOf_single, tripleValue_single, map_neg, sub_eq_add_neg]

/-- **The merged block is the product of the polynomial of size `c` and `T - γ`.** -/
theorem aeval_mergeFst_inl (v : StepVar a c → U) (r : Fin (c + 1)) :
    MvPolynomial.aeval (tripleValue v) (Split.mergeFst k c 1 a (.inl r)) =
      ((monicOf fun s : Fin c => v (.inr (.inl s))) *
        (X - Polynomial.C (v (.inr (.inr (.inr ())))))).coeff r := by
  rw [← map_genericPoly_one (k := k) v,
    show (monicOf fun s : Fin c => v (.inr (.inl s))) =
      (Split.genericPoly k fun s : Fin c => (.inl (.inl s) : (Fin c ⊕ Fin 1) ⊕ Fin a)).map
        (MvPolynomial.aeval (tripleValue v)).toRingHom by
      rw [map_genericPoly]; rfl,
    ← Polynomial.map_mul, coeff_map]
  rfl

/-- The last block is not merged. -/
theorem aeval_mergeFst_inr (v : StepVar a c → U) (r : Fin a) :
    MvPolynomial.aeval (tripleValue v) (Split.mergeFst k c 1 a (.inr r)) =
      v (.inr (.inr (.inl r))) :=
  MvPolynomial.aeval_X _ _

end Soergel.Singular
