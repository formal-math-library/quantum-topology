import Canon.NumberTheory.PAdicHodge.EtalePhiModule.GaloisRepresentation
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing
import Mathlib.Data.EReal.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Henselian

open Polynomial Filter

noncomputable section

namespace HenselianLocalRing

variable {O A : Type*} [CommRing O] [CommRing A] [HenselianLocalRing A] [Algebra O A]

/-- The canonical lift `π̃_K ∈ A_K`: the unique root of the monic lift `P_K` of `P̄_K` (mapped to
`A`) reducing to the simple root `π_K` of `P̄_K` in the residue field `E_K`; it exists by Hensel's
lemma. For `P_K = X - πε` it is `πε`, the source's case (1).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3.1, p. 105, prose.
Catalogue: nt-con-the-canonical-lift-k-ak-of-a-uniformizer-k. -/
def canonicalLift (P : O[X]) (hP : P.Monic) (πK : IsLocalRing.ResidueField A)
    (h₀ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).IsRoot πK)
    (h₁ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).derivative.eval πK ≠ 0) : A :=
  Classical.choose (HenselianLocalRing.is_henselian (P.map (algebraMap O A)) (hP.map _)
    (Function.surjInv IsLocalRing.residue_surjective πK)
    (by rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
          Function.surjInv_eq IsLocalRing.residue_surjective]
        exact h₀)
    (by rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← Polynomial.eval₂_hom,
          ← Polynomial.eval_map, ← Polynomial.derivative_map,
          Function.surjInv_eq IsLocalRing.residue_surjective]
        exact h₁))

end HenselianLocalRing

/-- The radius `r_K = (2 v(D_{E_K/E_{F'}^0}))⁻¹`, `v(D)` the valuation of a generator of the
different ideal of `O_L/O_E` (`O_L = O_{E_K}`, `O_E = O_{E_{F'}^0}`); `r_K = 1` when `v(D) = 0`,
the case `K = K_0`.
`v` is the nonnegative valuation of `O_L` (the hypothesis `_hv : ∀ b, 0 ≤ v b`, added so that
units have valuation `0` and `v(D)` does not depend on the chosen generator); its normalisation
is the caller's.
See more: 5.44 (the rest of the reference is not available).
Catalogue: nt-def-the-radius-rk. -/
def overconvergenceRadius (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsPrincipalIdealRing B]
    (v : AddValuation B (WithTop ℝ)) (_hv : ∀ b : B, 0 ≤ v b) : ℝ :=
  let d := (v (Submodule.IsPrincipal.generator (differentIdeal A B))).untopD 0
  if d = 0 then 1 else (2 * d)⁻¹

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p]

/-- The `i`-th Teichmüller coordinate `xᵢ` of `x ∈ W(F)`, `F` perfect: `x = Σᵢ pⁱ[xᵢ]`, so
`xᵢ = aᵢ^{p⁻ⁱ}` for the Witt coordinates `(aᵢ)` of `x`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.36.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
def teichmullerCoeff (x : WittVector p F) (i : ℕ) : F :=
  (iterateFrobeniusEquiv F p i).symm (x.coeff i)

variable {p} (v : AddValuation F (WithTop ℝ))

/-- `w_k(x) = inf_{i ≤ k} v(xᵢ) ∈ ℝ ∪ {+∞}` for `x = Σ pⁱ[xᵢ]`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.36.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
def truncatedVal (k : ℕ) (x : WittVector p F) : WithTop ℝ :=
  (Finset.range (k + 1)).inf fun i => v (teichmullerCoeff p x i)

/-- `v^{(0,r]}(x) = inf_{k ∈ ℕ} (v(x_k) + k/r) ∈ ℝ ∪ {±∞}` for `x = Σ pᵏ[x_k]`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.36.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
def overconvergentVal (r : ℝ) (x : WittVector p F) : EReal :=
  ⨅ k : ℕ, WithBot.some (v (teichmullerCoeff p x k) + ((k / r : ℝ) : WithTop ℝ))

/-- The ring `Ã^{(0,r]}` of overconvergent elements of radius `r`: the `x = Σ pᵏ[x_k]` with
`v(x_k) + k/r → +∞`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.36.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
def overconvergent (r : ℝ) : Set (WittVector p F) :=
  {x | ∀ M : ℝ, ∀ᶠ k : ℕ in atTop,
    (M : WithTop ℝ) ≤ v (teichmullerCoeff p x k) + ((k / r : ℝ) : WithTop ℝ)}

/-- The ring `Ã† = ⋃_{r>0} Ã^{(0,r]}` of overconvergent elements.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 103, prose.
Catalogue: nt-def-ring-of-overconvergent-elements-unbounded-radius. -/
def overconvergentDagger : Set (WittVector p F) :=
  ⋃ (r : ℝ) (_ : 0 < r), overconvergent v r

/-- Membership in `Ã^{(0,r]}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.36.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
@[simp] lemma mem_overconvergent (r : ℝ) (x : WittVector p F) :
    x ∈ overconvergent v r ↔ ∀ M : ℝ, ∀ᶠ k : ℕ in atTop,
      (M : WithTop ℝ) ≤ v (teichmullerCoeff p x k) + ((k / r : ℝ) : WithTop ℝ) := Iff.rfl

variable (p)

/-- `π̃_n = ϕ⁻ⁿ(πε) ∈ W(F)`, `πε = [ε] - 1`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3, p. 107, prose.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
def piTilde (ε : F) (n : ℕ) : WittVector p F :=
  (frobeniusEquiv p F).symm^[n] (teichmuller p ε - 1)

/-- `π̃_{K,n} = ϕ⁻ⁿ(π̃_K) ∈ W(F)`, `π̃_K` the canonical lift in `A_K`, `ι : A_K → Ã` the inclusion.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3, p. 107, prose.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
def canonicalLiftTower {O A : Type*} [CommRing O] [CommRing A] [HenselianLocalRing A]
    [Algebra O A] (ι : A →+* WittVector p F) (P : O[X]) (hP : P.Monic)
    (πK : IsLocalRing.ResidueField A)
    (h₀ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).IsRoot πK)
    (h₁ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).derivative.eval πK ≠ 0)
    (n : ℕ) : WittVector p F :=
  (frobeniusEquiv p F).symm^[n] (ι (HenselianLocalRing.canonicalLift P hP πK h₀ h₁))

end WittVector

/-- `K_n = K(ε^{(n)}) ⊆ K̄`, generated by the primitive `pⁿ`-th roots of unity of `K̄`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3, p. 107, prose.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
def IntermediateField.cyclotomicLayer (p : ℕ) (K Kbar : Type*) [Field K] [Field Kbar]
    [Algebra K Kbar] (n : ℕ) : IntermediateField K Kbar :=
  adjoin K {ζ : Kbar | IsPrimitiveRoot ζ (p ^ n)}
