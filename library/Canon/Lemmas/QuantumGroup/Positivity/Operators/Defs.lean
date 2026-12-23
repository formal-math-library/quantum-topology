/-
Operators on polynomials attached to a symmetric Cartan datum and an orientation.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Canon.QuantumGroup.CartanDatum

/-!
# Operators on polynomials from staircases

For a symmetric Cartan datum on a linearly ordered type, oriented by the order, and a weight
`ν`, a word of weight `ν` gives a staircase of entries and the module
`Pol[h] ⧸ (h ∏ (h + x'_s - x_r))` over symmetric polynomials in `h`.  The operators are the
reductions at `h = 0` of the linear maps between these modules.

* `QuantumGroup.PositivityRoute.Word`: the words of weight `ν`.
* `QuantumGroup.PositivityRoute.stair`: the staircase of a word.
* `QuantumGroup.PositivityRoute.relation`: the polynomial of its line layer.
* `QuantumGroup.PositivityRoute.operators`: the operators between two words.
-/

open MvPolynomial

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) (ν : I → ℕ)

/-- The variables: one for each vertex and level. -/
abbrev Var : Type := Σ i : I, Fin (ν i)

/-- The polynomial ring in the variables of weight `ν`. -/
abbrev Pol : Type := MvPolynomial (Var ν) ℝ

/-- A word of weight `ν`. -/
abbrev Word : Type := {w : List I // ∀ i, w.count i = ν i}

/-- The number of arrows from `i` to `k`: the arrows point upwards in the order. -/
def arrows (i k : I) : ℕ := if i < k then (-C.pairing i k).toNat else 0

/-- The number of letters `k` before the `r`-th letter `i` of a word, counting from `0`. -/
def stair (w : List I) (i k : I) (r : ℕ) : ℕ :=
  (w.take ((w.zipIdx.filter (fun p => p.1 == i)).map Prod.snd)[r]!).count k

/-- The linear forms `x'_s - x_r` of the entries of the staircase of a word, with multiplicity
the number of arrows. -/
noncomputable def entryProduct (w : Word ν) (t : Polynomial (Pol ν)) : Polynomial (Pol ν) :=
  ∏ i : I, ∏ k : I, (∏ r : Fin (ν i), ∏ s : Fin (ν k),
    if (s : ℕ) < stair w.1 i k r then
      t + Polynomial.C (MvPolynomial.X ⟨k, s⟩ - MvPolynomial.X ⟨i, r⟩)
    else 1) ^ arrows C i k

/-- The relation of the line layer of a word: `h ∏ (h + x'_s - x_r)`. -/
noncomputable def relation (w : Word ν) : Polynomial (Pol ν) :=
  Polynomial.X * entryProduct C ν w Polynomial.X

/-- The polynomials that are symmetric in the levels of every vertex. -/
noncomputable def symmetricPart : Subalgebra ℝ (Pol ν) where
  carrier := {f | ∀ σ : ∀ i, Equiv.Perm (Fin (ν i)),
    MvPolynomial.rename (fun v : Var ν => (⟨v.1, σ v.1 v.2⟩ : Var ν)) f = f}
  mul_mem' hf hg σ := by rw [map_mul, hf σ, hg σ]
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  algebraMap_mem' r σ := by simp

/-- The module of the line layer of a word. -/
abbrev Module' (w : Word ν) : Type :=
  Polynomial (Pol ν) ⧸ Ideal.span {relation C ν w}

/-- The operators from the word `w` to the word `w'`: maps of polynomials induced at `h = 0` by
maps of the modules of the line layers that are linear over symmetric polynomials in `h`. -/
noncomputable def operators (w w' : Word ν) : Submodule ℝ (Pol ν →ₗ[ℝ] Pol ν) where
  carrier := {f | ∃ F : Module' C ν w →ₗ[ℝ] Module' C ν w',
    (∀ m, F (Ideal.Quotient.mk _ Polynomial.X * m) = Ideal.Quotient.mk _ Polynomial.X * F m) ∧
    (∀ s ∈ symmetricPart ν, ∀ m, F (Ideal.Quotient.mk _ (Polynomial.C s) * m) =
      Ideal.Quotient.mk _ (Polynomial.C s) * F m) ∧
    ∀ g : Polynomial (Pol ν), ∃ g' : Polynomial (Pol ν),
      F (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ g' ∧ g'.coeff 0 = f (g.coeff 0)}
  add_mem' := by
    rintro f f' ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩
    refine ⟨F + F', fun m => by simp [h1, h1', mul_add],
      fun s hs m => by simp [h2 s hs, h2' s hs, mul_add], fun g => ?_⟩
    obtain ⟨a, ha, ha0⟩ := h3 g
    obtain ⟨b, hb, hb0⟩ := h3' g
    exact ⟨a + b, by simp [ha, hb], by simp [ha0, hb0]⟩
  zero_mem' := ⟨0,
    fun _ => by simp only [LinearMap.zero_apply]; exact (mul_zero (M₀ := Module' C ν w') _).symm,
    fun _ _ _ => by
      simp only [LinearMap.zero_apply]; exact (mul_zero (M₀ := Module' C ν w') _).symm,
    fun _ => ⟨0, by rw [LinearMap.zero_apply, map_zero], by simp⟩⟩
  smul_mem' := by
    rintro a f ⟨F, h1, h2, h3⟩
    refine ⟨a • F, fun m => (congrArg (a • ·) (h1 m)).trans (mul_smul_comm _ _ _).symm,
      fun s hs m => (congrArg (a • ·) (h2 s hs m)).trans (mul_smul_comm _ _ _).symm, fun g => ?_⟩
    obtain ⟨b, hb, hb0⟩ := h3 g
    refine ⟨a • b, ?_, by simp [hb0]⟩
    simp only [LinearMap.smul_apply, hb]
    rfl

/-- The degree of an operator of polynomial degree `m` from `w` to `w'` in the variable `q`. -/
noncomputable def operatorDegree (w w' : Word ν) (m : ℤ) : ℤ :=
  2 * m - ((entryProduct C ν w' Polynomial.X).natDegree : ℤ) +
    ((entryProduct C ν w Polynomial.X).natDegree : ℤ)

end PositivityRoute

end QuantumGroup
