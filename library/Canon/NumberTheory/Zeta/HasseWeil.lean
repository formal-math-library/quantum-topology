import Canon.NumberTheory.LSeries.Artin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section

open CategoryTheory Polynomial IsDedekindDomain

namespace AlgebraicGeometry.Scheme.Hom

/-- The contribution `N_m(x)` of a point `x` of a `k`-scheme `f : X ⟶ Spec k` to the point count
over a field `L ⊇ k` (`L = 𝔽_{q^m}` in the usual case): the number of `k`-morphisms `Spec L → X` with
image `x`, i.e. of `k`-embeddings `κ(x) → L`, for `k = Γ(Spec k) → κ(f x) → κ(x)`.
`0` when there are infinitely many.
Original citation: Milne (2013), Lectures on Étale Cohomology, §27.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.2, equation (2.1) and Proposition 2.1.
Catalogue: nt-def-degree-of-a-closed-point-and-its-local-contribution-to-the-p. -/
def localPointCount {k : Type*} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) (x : X)
    (L : Type*) [Field L] [Algebra k L] : ℕ :=
  letI : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x) ≫
    f.residueFieldMap x).hom.toAlgebra
  Nat.card (X.residueField x →ₐ[k] L)

end AlgebraicGeometry.Scheme.Hom

namespace Ideal

variable {R : Type*} (S G : Type*) [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- The arithmetic Frobenius elements `φ_x` at a prime `p` of `R` (a closed point `x`) in a group
`G` acting on `S ⊇ R` (`π₁(U₀) = Gal(K^un/K)` on `A^un`): those which on `S/Q`, for some prime `Q`
of `S` over `p`, are the power map `y ↦ y^q` with `q = #(R/p)`. Empty when no prime of `S` lies over
`p`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 176.
See more: Fouvry, Kowalski, Michel, Sawin, Lectures on Applied ℓ-adic Cohomology, arXiv:1712.03173,
§3.1 (after (3.2)) and Remark 3.3; Stevenhagen, Number Rings
Catalogue: nt-con-frobenius-element. -/
def arithFrobeniusSet (p : Ideal R) : Set G :=
  {σ | ∃ Q : Ideal S, Q.IsPrime ∧ Q.LiesOver p ∧ IsArithFrobAt R σ Q}

/-- Deligne's geometric Frobenius elements `F_x = φ_x⁻¹` at a prime `p` of `R`: the inverses of the
arithmetic Frobenius elements.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 176.
See more: Fouvry, Kowalski, Michel, Sawin, Lectures on Applied ℓ-adic Cohomology, arXiv:1712.03173,
§3.1 (after (3.2)) and Remark 3.3; Stevenhagen, Number Rings
Catalogue: nt-con-frobenius-element. -/
def geomFrobeniusSet (p : Ideal R) : Set G :=
  {σ | σ⁻¹ ∈ p.arithFrobeniusSet S G}

end Ideal

namespace ValuationSubring

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- The ramification index `e(O'/O)` of a place `O'` of `L` over `O = O' ∩ K`: the index
`[Γ_{O'} : Γ_O] = [L^× : K^× · O'^×]` of the value groups (`0` if infinite).
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, chapter more-algebra.
See more: deligne-1980-weil-ii, §1.7.11.
Catalogue: nt-con-tame-fundamental-group. -/
def ramificationIndex (O' : ValuationSubring L) : ℕ :=
  (O'.unitGroup ⊔ (Units.map (algebraMap K L).toMonoidHom).range).index

/-- `L/K` is tamely ramified at the place `O'` of `L`: the residue characteristic does not divide
`e(O'/O)`, and every element of `κ(O')` is a root of a separable polynomial over `κ(O)`,
`O = O' ∩ K`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, chapter more-algebra.
See more: deligne-1980-weil-ii, §1.7.11.
Catalogue: nt-con-tame-fundamental-group. -/
def IsTamelyRamified (O' : ValuationSubring L) : Prop :=
  ¬ ringChar (IsLocalRing.ResidueField O') ∣ O'.ramificationIndex K ∧
    ∀ x ∈ O', ∃ f : Polynomial (O'.comap (algebraMap K L)),
      (f.map (IsLocalRing.residue (O'.comap (algebraMap K L)))).Separable ∧
      f.eval₂ ((algebraMap K L).comp (O'.comap (algebraMap K L)).subtype) x ∈ O'.nonunits

end ValuationSubring

namespace Field

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- `K^tame ⊆ Ω`: the composite of the finite subextensions `E` of `Ω/K` unramified at every place
of `E` over a place in `U` and tamely ramified at every place over a place in `S` (Milne:
`K = k(T)`, `Ω = K^al`, `U ⊆ ℙ¹` open, `S = ℙ¹ ∖ U`, places trivial on `k`).
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, chapter more-algebra.
See more: deligne-1980-weil-ii, §1.7.11.
Catalogue: nt-con-tame-fundamental-group. -/
def tameExtension (U S : Set (ValuationSubring K)) : IntermediateField K Ω :=
  ⨆ (E : IntermediateField K Ω) (_ : FiniteDimensional K E)
    (_ : ∀ O' : ValuationSubring E, O'.comap (algebraMap K E) ∈ U →
      O'.ramificationIndex K = 1 ∧ O'.IsTamelyRamified K)
    (_ : ∀ O' : ValuationSubring E, O'.comap (algebraMap K E) ∈ S → O'.IsTamelyRamified K), E

/-- The tame fundamental group `π₁^tame(U, x̄) = Gal(K^tame/K)`, the geometric point `x̄` being the
embedding `K ⊆ Ω`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, chapter more-algebra.
See more: deligne-1980-weil-ii, §1.7.11.
Catalogue: nt-con-tame-fundamental-group. -/
abbrev TameFundamentalGroup (U S : Set (ValuationSubring K)) : Type _ :=
  tameExtension K Ω U S ≃ₐ[K] tameExtension K Ω U S

end Field

namespace Representation

variable {A : Type*} (B : Type*) {G E V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B] [Field E] [CharZero E] [AddCommGroup V]
  [Module E V] [FiniteDimensional E V]

variable (A) {B} in
/-- The mean of the operators `ρ(φ)` over the arithmetic Frobenius elements `φ` at a prime `Q` of
`B` (`0` when there are none or infinitely many). The elements form a coset of the inertia group
`I` of `Q`, so the mean is `ρ(φ)` followed by the projection onto the invariants `V^I`. -/
def frobeniusMean (ρ : Representation E G V) (Q : Ideal B) : Module.End E V :=
  (Nat.card {φ : G | IsArithFrobAt A φ Q} : E)⁻¹ • ∑ᶠ φ ∈ {φ : G | IsArithFrobAt A φ Q}, ρ φ

/-- The Euler factor `det(1 - ρ(φ_p)T | V^I)` at a prime `p` of `A` of a representation `ρ` of `G`
acting on `B ⊇ A`, over a field `E` of characteristic `0`, for the inertia group `I` and the
Frobenius elements `φ_p` of a prime `Q` of `B` over `p`: it is `det(1 - MT | V)` for the mean `M` of
the `ρ(φ_p)`. For `G = Gal(L/K)` all `Q` over `p` give the same polynomial; in general their mean is
taken (`0` when there are none or infinitely many). A simpler version assumes that `B` is unramified over
`A`, so that `V^I = V`.
Original citation: Milne (2013), Lectures on Étale Cohomology, Example 29.14.
See more: Sharifi, Algebraic Number Theory, Definition 7.1.15; Snowden, Math 776: Applications:
L-functions and densities, Example 1.6.
Catalogue: nt-con-artin-l-function-3. -/
def artinEulerFactor (ρ : Representation E G V) (p : Ideal A) : E[X] :=
  ∑ᶠ Q ∈ p.primesOver B,
    (Nat.card (p.primesOver B) : E)⁻¹ • (ρ.frobeniusMean A Q).charpoly.reverse

variable (A) [IsDedekindDomain A]

/-- The Artin L-series `L_Artin(s, ρ) = ∏_{p ⊂ A} det(1 - ρ(φ_p) Np^{-s} | V)⁻¹`, `Np = #(A/p)`,
over the nonzero primes `p` of the Dedekind domain `A`, for `G = Gal(L/K)` acting on the integral
closure `B` of `A` in `L` and `ρ` over a field `E` of characteristic `0` embedded in `ℂ` by `ι`.
Mathlib's `∏'` (`1` when not multipliable).
Original citation: Milne (2013), Lectures on Étale Cohomology, Example 29.14.
See more: Sharifi, Algebraic Number Theory, Definition 7.1.15.
Catalogue: nt-con-artin-l-function-3. -/
def artinLFunction (ρ : Representation E G V) (ι : E →+* ℂ) (s : ℂ) : ℂ :=
  ∏' p : HeightOneSpectrum A, (((ρ.artinEulerFactor B p.asIdeal).map ι).eval
    ((Nat.card (A ⧸ p.asIdeal) : ℂ) ^ (-s)))⁻¹

end Representation
