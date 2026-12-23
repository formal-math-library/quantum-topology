import Mathlib.FieldTheory.Galois.Notation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix

open Polynomial NumberField

noncomputable section

/-- A linear (Galois) representation of `G = Gal(ℚ̄/ℚ)` of degree `n` over the topological field
`k`: a continuous group homomorphism `ρ : G → GL_n(k)`, `G` carrying the Krull topology. The
source takes `k` to be `ℂ` or a finite field (both discrete) or a finite extension of `ℚ_ℓ`; here
`k` is any topological field, and the source's cases are the instances with those topologies.
See more: deligne-serre-poids-1, §3.1, intro.
Catalogue: nt-def-galois-representation-2. -/
abbrev GaloisRepresentation (k : Type*) [Field k] [TopologicalSpace k] (n : ℕ) : Type _ :=
  ContinuousMonoidHom Gal(AlgebraicClosure ℚ/ℚ) (GL (Fin n) k)

namespace GaloisRepresentation

variable {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}

/-- `ρ` is unramified at `p`: `p` is a prime number and `ρ` is trivial on the inertia group
`{σ | ∀ x, σ x - x ∈ P}` of some prime `P` of `𝓞 ℚ̄` lying over `pℤ` (a place of `ℚ̄` above `p`).
The inertia groups of the places above `p` are conjugate, so ⸢some⸣ may be read as ⸢every⸣.
See more: deligne-serre-poids-1, §3.1, continuation.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (paragraph headed ⸢Representations⸣).
Catalogue: nt-def-unramified-galois-representation-and-its-frobenius-conjugacy. -/
def IsUnramifiedAt (ρ : GaloisRepresentation k n) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧
    P.under ℤ = Ideal.span {(p : ℤ)} ∧ ∀ σ ∈ P.inertia Gal(AlgebraicClosure ℚ/ℚ), ρ σ = 1

/-- The Frobenius conjugacy class `F_{p,ρ}`: the conjugacy class in `GL_n(k)` of `ρ(σ)`, where `σ`
is an arithmetic Frobenius (`σ x ≡ x ^ p` modulo `P` on `𝓞 ℚ̄`, Artin's convention, inverse of
the geometric Frobenius) at a chosen prime `P` of `𝓞 ℚ̄` over `p`. For `ρ` unramified at `p` it
does not depend on the choices; elsewhere it is a chosen class, and `1` if no Frobenius exists.
See more: deligne-serre-poids-1, §3.1, continuation.
See more: darmon-diamond-taylor-flt, §2.1, unnumbered (paragraph headed ⸢Representations⸣).
Catalogue: nt-def-unramified-galois-representation-and-its-frobenius-conjugacy. -/
def frobeniusClass (ρ : GaloisRepresentation k n) (p : ℕ) : ConjClasses (GL (Fin n) k) := by
  classical
  exact if h : ∃ (P : Ideal (𝓞 (AlgebraicClosure ℚ))) (σ : Gal(AlgebraicClosure ℚ/ℚ)),
      P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ P
    then ConjClasses.mk (ρ h.choose_spec.choose) else 1

/-- The local characteristic polynomial of Frobenius
`P_{p,ρ}(T) = det(1 - F_{p,ρ} T) = 1 - Tr(F_{p,ρ}) T + ⋯ + (-1)^n det(F_{p,ρ}) T^n`, computed on
a representative of the class `F_{p,ρ}` (Mathlib's reversed characteristic polynomial
`Matrix.charpolyRev`, which is a conjugation invariant).
See more: deligne-serre-poids-1, §3.1 (3.1.1).
Catalogue: nt-not-local-characteristic-polynomial-of-frobenius. -/
def frobeniusCharpoly (ρ : GaloisRepresentation k n) (p : ℕ) : k[X] :=
  Matrix.charpolyRev ((ρ.frobeniusClass p).exists_rep.choose : Matrix (Fin n) (Fin n) k)

/-- `ρ` is unramified outside `N`: it is unramified at every prime number `p` not dividing `N`.
For `N = 0` every prime divides `N` and the condition is empty (the source takes `N ≥ 1`).
See more: deligne-serre-poids-1, §3.3, unnumbered (Remarque).
Catalogue: nt-def-unramified-outside-a-finite-set-of-primes. -/
def IsUnramifiedOutside (ρ : GaloisRepresentation k n) (N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ N → ρ.IsUnramifiedAt p

end GaloisRepresentation

end
