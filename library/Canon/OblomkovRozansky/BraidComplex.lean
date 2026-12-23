/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Braid.Basic
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordClass
import Canon.OblomkovRozansky.BraidComplex.Word
import Canon.OblomkovRozansky.ClosureFunctor
import Canon.OblomkovRozansky.FreeHilbertBundle
import Canon.OblomkovRozansky.FreeHilbertCohomology
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The complex of a braid on the free flag Hilbert scheme

The complex of a braid is the closure of the product of the letters of any of its words; the words
of one braid give isomorphic complexes.  The hypercohomology of its products with the exterior
powers of the dual tautological bundle is the homology of the braid.

## Main definitions

* `OblomkovRozansky.braidComplex β`: the complex `S_β` of a braid.
* `OblomkovRozansky.braidHypercohomology β k q t ε`: a graded piece of `ℍ^k(β)`.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- Every braid is the braid of a word. -/
theorem exists_braidWord (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β := by
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ β
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  exact ⟨w, rfl⟩

/-- The complex `S_β` of a braid on the free flag Hilbert scheme: the image under the functor
`closureFunctor n` of the factorization `C_β`, the product of the letters `C_±^(i)` of a word of the
braid.  As on p.18 it is the pullback `j_e^*` of the reduced factorization of `β`, for every word
(`OblomkovRozansky.nonempty_braidComplex_sheafFunctor`); all words of a braid give the same complex
in the derived category, up to isomorphism (`OblomkovRozansky.nonempty_braidComplex_mk`).  Up to the
action of `T_sc` it is `FurtherTheory.braidSheafComplex`.

On two strands the complex of the trivial braid is the Koszul complex of the commutator of `X` and
`Y`, that of `σ` is the one of the difference of the eigenvalues of `X`, and that of `σ⁻¹` is the
product of the latter with the determinant of the dual `ℬ` of the tautological bundle.  These are
the values for the torus knots on p.8, where `ℬ` is the bundle with fibre `V`.

See more: oblomkov-rozansky-knot-homology-sheaves p.18
See more: oblomkov-rozansky-knot-homology-sheaves p.7
See more: oblomkov-rozansky-knot-homology-sheaves p.9
See more: oblomkov-rozansky-knot-homology-sheaves p.68; the product of the letters
Convention: a chosen word gives `S_β`: all give isomorphic complexes (proved).  `σ_i^{±1}` is `C_±^(i)` of pp.67-68, as on pp.18-21; p.78 exchanges these signs.  `T_sc` acts as on p.78, with `(qt)⁻¹` for each crossing, not as on p.20.  `closureFunctor n` is `j_e^*` on `𝒳_2`. -/
def braidComplex (β : BraidGroup n) : PeriodicComplex n :=
  (Localization.Construction.objEquiv (stableQuasiIsos n)).symm
    ((closureFunctor n).obj ((Quotient.functor _).obj
      (wordFactorization (exists_braidWord β).choose)))

/-- The piece of degree `q^q t^t` and parity `ε` of the homology `ℍ^k(β)` of a braid: the
hypercohomology on the free flag Hilbert scheme of the product of `S_β` with the `k`-th exterior
power of `ℬ`, the dual of the tautological bundle with fibre `V`.

A positive kink keeps `k` and a negative one raises it by one, as p.18 has it.  For the bundle with
fibre `V` itself, which the proof there names, and the complex times `det ℬ` it is the other way
round.

See more: oblomkov-rozansky-knot-homology-sheaves p.18
See more: oblomkov-rozansky-knot-homology-sheaves p.7
Convention: `ℬ` is dual to the bundle with fibre `V`, as on p.6; the proof on p.18 calls that bundle itself `ℬ`, but its (eq: Markov) holds for the dual (proved, up to the degrees).  `T_sc` acts on `S_β` as on p.78, not as on p.20.  Zero for `k > n`; not shifted by the writhe. -/
def braidHypercohomology (β : BraidGroup n) (k : ℕ) (q t : ℤ) (ε : ZMod 2) : ModuleCat ℂ :=
  ModuleCat.of ℂ (((braidComplex β).tensorExteriorDual k).Hypercohomology q t ε)

end OblomkovRozansky
