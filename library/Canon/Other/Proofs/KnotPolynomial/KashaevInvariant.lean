import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Kashaev's invariant through his R-matrix

Kashaev's invariant of colour `N` of a closed braid: the braid acts on `(ℂᴺ)^⊗n` by Kashaev's
R-matrix, all strands but the first are closed up by the shift matrix `μ`, and the invariant is
the scalar that is left on the first strand, corrected for the exponent sum.

## Main definitions

* `Canon.Kashaev.rMatrix`: Kashaev's R-matrix.
* `Canon.Kashaev.muMatrix`: the matrix that closes a strand.
* `Canon.Kashaev.openTrace`: a braid closed up except for its first strand.
* `Canon.BraidWord.kashaevInvariant`: the invariant.
-/

noncomputable section

open Finset Matrix

namespace Canon

namespace Kashaev

/-- The root of unity `s = exp (π i / N)`, whose square is `q = exp (2π i / N)`. -/
def root (N : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / N)

/-- The representative of an integer modulo `N` among `0, …, N - 1`. -/
def residue (N : ℕ) (x : ℤ) : ℕ := (x % N).toNat

/-- Kashaev's R-matrix on `ℂᴺ ⊗ ℂᴺ`: with `q = exp (2π i / N)`, `[x]` the residue of `x` modulo
`N` and `(x)ₖ = (1 - x) ⋯ (1 - xᵏ)`, the entry in row `(c, d)` and column `(a, b)` is
`N q^(1+c-b+(a-d)(c-b)) / ((q)_[b-a-1] (q⁻¹)_[a-c] (q)_[c-d] (q⁻¹)_[d-b])` when
`[b-a-1] + [c-d] < N` and `[a-c] + [d-b] < N`, and `0` otherwise.

-/
def rMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  of fun out inp =>
    let a : ℤ := inp.1.val
    let b : ℤ := inp.2.val
    let c : ℤ := out.1.val
    let d : ℤ := out.2.val
    let q : ℂ := root N ^ 2
    if residue N (b - a - 1) + residue N (c - d) < N ∧
        residue N (a - c) + residue N (d - b) < N then
      (N : ℂ) * q ^ (1 + c - b + (a - d) * (c - b)) /
        (qPochhammer q (residue N (b - a - 1)) * qPochhammer q⁻¹ (residue N (a - c)) *
          qPochhammer q (residue N (c - d)) * qPochhammer q⁻¹ (residue N (d - b)))
    else 0

/-- The matrix `μ` that closes a strand: `-s` times the cyclic shift, with entry `-s` in row `i`
and column `j` when `i` is `j + 1` modulo `N`, `s = exp (π i / N)`.
-/
def muMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % N then -root N else 0

/-- A braid word acts on the labellings of its positions by the R-matrix at each positive letter
and its inverse at each negative one, composed in the order of the word. -/
def braidMatrix (N : ℕ) {n : ℕ} (w : BraidWord (n + 1)) :
    Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) ℂ :=
  (w.map fun x => QHolonomicity.WeightModule.localMatrix
    (if x.2 then rMatrix N else (rMatrix N)⁻¹) x.1).prod

/-- A braid word closed up except for its first strand: the partial trace over the other
positions of its matrix composed with `μ` on each of them. -/
def openTrace (N : ℕ) {n : ℕ} (w : BraidWord (n + 1)) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j => ∑ h : Fin n → Fin N, ∑ k : Fin n → Fin N,
    braidMatrix N w (Fin.cons i h) (Fin.cons j k) * ∏ p, muMatrix N (k p) (h p)

end Kashaev

/-- Kashaev's invariant `⟨L⟩_N` of the link `L` that closes a braid word: the scalar by which the
word, closed up except for its first strand, acts on that strand, times `(-s)^(-e)`, where `e` is
the exponent sum and `s = exp (π i / N)`.

-/
def BraidWord.kashaevInvariant {n : ℕ} (w : BraidWord (n + 1)) (N : ℕ) : ℂ :=
  if h : 0 < N then
    (-Kashaev.root N) ^ (-(BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd) *
      Kashaev.openTrace (n := n) N w ⟨0, h⟩ ⟨0, h⟩
  else 0

end Canon

end
