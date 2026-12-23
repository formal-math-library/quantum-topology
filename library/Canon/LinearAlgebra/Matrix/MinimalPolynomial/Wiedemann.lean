import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.PrincipalIdealDomain

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- See more: Stein, *Modular Forms, a Computational Approach*, Remark 7.12.
Catalogue: nt-def-rational-canonical-form. -/
def companion (p : R[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) R :=
  fun i j => if j.val + 1 = p.natDegree then -p.coeff i else if i.val = j.val + 1 then 1 else 0

/-- For `p = X - a` it is the lower `e × e` Jordan block with eigenvalue `a`.

See more: Stein, *Modular Forms, a Computational Approach*, Remark 7.12.
Catalogue: nt-def-rational-canonical-form. -/
def rationalJordanBlock (p : R[X]) (e : ℕ) :
    Matrix (Fin e × Fin p.natDegree) (Fin e × Fin p.natDegree) R :=
  fun x y => if x.1 = y.1 then p.companion x.2 y.2
    else if x.1.val = y.1.val + 1 ∧ x.2.val = 0 ∧ y.2.val + 1 = p.natDegree then 1 else 0

end Polynomial

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- See more: Stein, *Modular Forms, a Computational Approach*, Remark 7.12.
Catalogue: nt-def-rational-canonical-form. -/
def HasFrobeniusForm (T : Matrix n n K) {r : ℕ} (f : Fin r → K[X]) : Prop :=
  (∀ i, (f i).Monic ∧ 0 < (f i).natDegree) ∧ (∀ i j, i ≤ j → f i ∣ f j) ∧
    ∃ σ : n ≃ Σ i, Fin (f i).natDegree,
      IsConj T ((blockDiagonal' fun i => (f i).companion).submatrix σ σ)

/-- See more: Stein, *Modular Forms, a Computational Approach*, Remark 7.12.
Catalogue: nt-def-rational-canonical-form. -/
def HasRationalJordanForm (T : Matrix n n K) {r : ℕ} (p : Fin r → K[X]) (e : Fin r → ℕ) : Prop :=
  (∀ i, (p i).Monic ∧ Irreducible (p i) ∧ 0 < e i) ∧
    ∃ σ : n ≃ Σ i, Fin (e i) × Fin (p i).natDegree,
      IsConj T ((blockDiagonal' fun i => (p i).rationalJordanBlock (e i)).submatrix σ σ)

end Matrix

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Krylov subspace.** The submodule spanned by the iterates `v, f v, f² v, …` of `v` under
the endomorphism `f`; for a matrix `A` acting on column vectors take `f = Matrix.toLin' A`.

See more: Stein, *Modular Forms, a Computational Approach*, Remark 7.13.
Catalogue: nt-def-krylov-subspace. -/
def krylovSubspace (f : Module.End R M) (v : M) : Submodule R M :=
  Submodule.span R (Set.range fun k : ℕ => (f ^ k) v)

end Module.End

namespace LinearRecurrence

variable (R K : Type*) [CommSemiring R] [Field K]

/-- **Annihilating ideal of a sequence.** The polynomials `p` with
`∑ᵢ p.coeff i * u (i + k) = 0` for all `k ≥ 0`: the annihilator of `u` in the `R[X]`-module of
sequences on which `X` acts by the shift `u ↦ (k ↦ u (k + 1))`.

See more: Stein, *Modular Forms, a Computational Approach*, §7.5.3, unnumbered.
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
noncomputable def seqAnnIdeal (u : ℕ → R) : Ideal R[X] :=
  Ideal.torsionOf R[X] (Module.AEval' (LinearMap.funLeft R R Nat.succ))
    (Module.AEval'.of (LinearMap.funLeft R R Nat.succ) u)

/-- **Minimal polynomial of a linear recurrence sequence.** The monic generator of the
annihilating ideal of `u`: the monic `g` dividing the characteristic polynomial of every linear
recurrence `u` satisfies. It is `0` when `u` satisfies no recurrence and `1` for `u = 0`.

See more: Stein, *Modular Forms, a Computational Approach*, §7.5.3, unnumbered.
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
noncomputable def seqMinpoly (u : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (seqAnnIdeal K u)
  g * C g.leadingCoeff⁻¹

end LinearRecurrence

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **Wiedemann's algorithm.** The output on the matrix `A`, the vector `v` and the set `S` of
coordinates used: the least common multiple over `i ∈ S` of the minimal polynomials of the
scalar sequences `k ↦ (A^k v)ᵢ`. Berlekamp–Massey on `v₀, …, v_{2n-1}` returns each of them.

See more: Stein, *Modular Forms, a Computational Approach*, §7.5.3, unnumbered.
Catalogue: nt-con-wiedemann-s-algorithm-2. -/
noncomputable def wiedemannPoly [DecidableEq K] (A : Matrix n n K) (v : n → K) (S : Finset n) :
    K[X] :=
  S.lcm fun i => LinearRecurrence.seqMinpoly K fun k => (A ^ k *ᵥ v) i

variable {m α : Type*} [Fintype m] [DecidableEq m] [CommRing α]

/-- **One step of block inversion via the Schur complement.** For `M = (A B; C D)`, with
`invA`, `invF` the routines inverting `A` and `F`: `E = A⁻¹B`, `F = D - CE`,
`G = -F⁻¹CA⁻¹`, and the output `(A⁻¹ - EG, -EF⁻¹; G, F⁻¹)`.

See more: Stein, *Modular Forms, a Computational Approach*, §7.4, unnumbered.
Catalogue: nt-con-block-matrix-inversion-via-schur-complement. -/
def blockInverseStep (invA : Matrix m m α → Matrix m m α) (invF : Matrix n n α → Matrix n n α)
    (M : Matrix (m ⊕ n) (m ⊕ n) α) : Matrix (m ⊕ n) (m ⊕ n) α :=
  let Ai := invA M.toBlocks₁₁
  let E := Ai * M.toBlocks₁₂
  let Fi := invF (M.toBlocks₂₂ - M.toBlocks₂₁ * E)
  let G := -(Fi * M.toBlocks₂₁ * Ai)
  fromBlocks (Ai - E * G) (-(E * Fi)) G Fi

/-- **Strassen's recursive inversion.** A `2^{k+1} × 2^{k+1}` matrix is split into four
`2^k × 2^k` blocks and inverted by `blockInverseStep`, inverting `A` and `F` recursively; a
`1 × 1` matrix is inverted directly (`M⁻¹`, which is `0` on a non-unit).

See more: Stein, *Modular Forms, a Computational Approach*, §7.4, unnumbered.
Catalogue: nt-con-block-matrix-inversion-via-schur-complement. -/
noncomputable def strassenInverse :
    (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α
  | 0, M => M⁻¹
  | k + 1, M =>
    let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))
    reindex e e (blockInverseStep (strassenInverse k) (strassenInverse k) (reindex e.symm e.symm M))

end Matrix
