import Canon.NumberTheory.LSeries.Hecke
import Canon.NumberTheory.ClassFieldTheory.RayClassField
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Frobenius

noncomputable section

open Polynomial NumberField IsDedekindDomain

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The reversed characteristic polynomial `P_σ(T) = det(1 - ρ(σ)T | V)` of the automorphism
`ρ(σ)` of a finite-dimensional representation `ρ` of `G`. Over `ℂ` it is
`∏_{i=1}^{dim V} (1 - a_i(σ)T)` with `a_i(σ)` the eigenvalues of `ρ(σ)`.
Original citation: Milne (2020), Class Field Theory, Example 1.1(e).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.6.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
def charpolyRev (ρ : Representation k G V) (σ : G) : k[X] :=
  (LinearMap.toMatrix (Module.Free.chooseBasis k V) (Module.Free.chooseBasis k V)
    (ρ σ)).charpolyRev

/-- `P_σ(T) = det(1 - ρ(σ)T)` is the reverse of Mathlib's `det(T - ρ(σ))`.
Original citation: Milne (2020), Class Field Theory, Example 1.1(e).
See more: Poonen, Lectures on rational points on curves; Snowden, Math 776: Applications: L-functions
and densities, Example 1.6.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
@[simp] theorem charpolyRev_eq_reverse_charpoly (ρ : Representation k G V) (σ : G) :
    ρ.charpolyRev σ = (LinearMap.charpoly (ρ σ)).reverse :=
  (Matrix.reverse_charpoly _).symm

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- The characteristic polynomial `P_p(T) = det(1 - ρ(σ_p)T | V)` of a representation `ρ` of
`Gal(L/K)` at a prime `p` of `K`, where `σ_p` is an arithmetic Frobenius element at a prime `P` of
`L` above `p` (`σ_p x ≡ x^{Np} mod P` on `𝓞_L`). For `p` unramified in `L`, `σ_p` lies in the
Frobenius conjugacy class `(P, L/K)` and `P_p` is independent of the choices.
Original citation: Milne (2020), Class Field Theory, Example 1.1(e).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.6.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
def frobeniusCharpolyRev (ρ : Representation k Gal(L/K) V) (p : HeightOneSpectrum (𝓞 K)) :
    k[X] :=
  ρ.charpolyRev (Classical.epsilon fun σ : Gal(L/K) =>
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver p.asIdeal ∧ IsArithFrobAt (𝓞 K) σ P)

/-- The Artin L-series `L(s, ρ) = ∏_p P_p(Np^{-s})^{-1}` of a finite-dimensional complex
representation `ρ` of `Gal(L/K)`, the product over the primes `p` of `K` unramified in `L`. For
abelian `Gal(L/K)` the Artin map identifies it with a product of Dirichlet (Weber) L-series.
Original citation: Milne (2020), Class Field Theory, Remark 3.32.
See more: Garrett, Artin L-functions, p. 1, definition (unnumbered); Snowden, Math 776: Applications:
L-functions and densities, Example 1.6.
Catalogue: nt-con-artin-l-function. -/
def artinLSeries {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(L/K) W) (s : ℂ) : ℂ :=
  ∏' p : {p : HeightOneSpectrum (𝓞 K) // p.asIdeal.ramificationIdxIn (𝓞 L) = 1},
    ((ρ.frobeniusCharpolyRev p.1).eval ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))⁻¹

end Representation

end
