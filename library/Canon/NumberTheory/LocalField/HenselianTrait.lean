import Canon.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization

namespace IsLocalRing

variable (R L : Type*) [CommRing R] [IsLocalRing R] [CommRing L] [Algebra R L]

/-- The maximal ideal `𝔪_{R'}` of the normalisation `R' = integralClosure R L` of a local ring
`R` in `L`: the radical of the extended ideal `𝔪_R R'`, i.e. the `x ∈ R'` with a power in
`𝔪_R R'`. The primes of `R'` over `𝔪_R` are the maximal ideals of `R'` (`R'` is integral over
`R`), so this is their intersection; for `R` henselian and `L` a field, `R'` is local and this is
its maximal ideal, with residue field `R'/𝔪_{R'} = k̄`. For `R` a field it is `⊥`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, §2.1.1, unnumbered.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
def integralClosureMaximalIdeal : Ideal (integralClosure R L) :=
  ((maximalIdeal R).map (algebraMap R (integralClosure R L))).radical

end IsLocalRing

namespace HenselianLocalRing

variable (R K Ks : Type*) [CommRing R] [HenselianLocalRing R] [Field K] [Algebra R K] [Field Ks]
  [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks] [IsSepClosure K Ks]

/-- The inertia group `I ⊂ G = Gal(Ks/K)` of the henselian trait `T = Spec R`, `K = Frac R`:
the kernel of `G → Gal(k̄/k)`, i.e. the `σ` acting trivially on the residue field
`k̄ = R'/𝔪_{R'}` of the normalisation `R'` of `R` in `Ks` (`σ x - x ∈ 𝔪_{R'}` for all `x ∈ R'`);
Mathlib's `Ideal.inertia` of `𝔪_{R'}`. The Galois group of `T` is `G` itself. Stated for a
henselian local ring `R` with `R → K → Ks` (the sources' case is `K = Frac R`, `R` a henselian
discrete valuation ring, in Laumon of equal characteristic `p` with perfect residue field); for
`R = K` a field it is trivial.
See more: Deligne, Weil II, §1.7.1, (1.7.1.1).
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, §2.1.1, unnumbered.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
def inertiaGroup : Subgroup (Field.absoluteGaloisGroupOf K Ks) :=
  (IsLocalRing.integralClosureMaximalIdeal R Ks).inertia (Field.absoluteGaloisGroupOf K Ks)

end HenselianLocalRing

namespace IsDiscreteValuationRing

open IsLocalRing

variable (R K Ks : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Field Ks] [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks]
  [IsSepClosure K Ks]

/-- A local reciprocity map for the local field `K` (with `R`, residue field `k`, `q = |k|`),
in Deligne's normalisation: a homomorphism `i_K : K^× → G_K^ab` to the topological
abelianisation of `G_K = Gal(Ks/K)` (`= Gal(K^ab/K)`) which is injective, has dense image, is
continuous (every open subgroup of `G_K^ab` contains the image of `1 + 𝔪_R^n` for some `n`),
sends each uniformiser `π` to a geometric Frobenius (every lift `σ ∈ G_K` of `i_K(π)` has `σ⁻¹`
acting on `k̄ = R'/𝔪_{R'}` as `x ↦ x^q`), and is norm-compatible: for every finite abelian
Galois subextension `L/K` of `Ks` and `x ∈ L^×`, every lift of `i_K(N_{L/K} x)` fixes `L`
pointwise. The last two laws characterise `i_K` (Lubin–Tate; without the norm law,
`i_K ∘ α` with `α(x) = π₀^{2v(x)} x⁻¹` would satisfy the others). Existence is local class
field theory, not assumed here.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil, (3.1.4), first paragraph.
Catalogue: rt-def-local-reciprocity-map. -/
structure LocalReciprocityMap [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
    where
  /-- The reciprocity homomorphism `i_K : K^× → G_K^ab`. -/
  toMonoidHom : Kˣ →* TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)
  /-- `i_K` is injective. -/
  injective : Function.Injective toMonoidHom
  /-- `i_K` has dense image in `G_K^ab`. -/
  denseRange : DenseRange toMonoidHom
  /-- `i_K` is continuous: every open subgroup of `G_K^ab` contains `i_K(1 + 𝔪_R^n)` for some
  `n`. -/
  continuous : ∀ U : Subgroup (TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)),
    IsOpen (U : Set (TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks))) →
      ∃ n : ℕ, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ n →
        toMonoidHom (Units.map (algebraMap R K : R →* K) u) ∈ U
  /-- Deligne's normalisation: if `σ ∈ G_K` lifts `i_K(π)` for a uniformiser `π`, then `σ⁻¹`
  acts on `R'/𝔪_{R'} = k̄` as the arithmetic Frobenius `x ↦ x^q`, so `σ` is a geometric
  Frobenius. -/
  geometricFrobenius : ∀ (π : R) (hπ : Irreducible π) (σ : Field.absoluteGaloisGroupOf K Ks),
    (QuotientGroup.mk σ : TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)) =
        toMonoidHom (Units.mk0 (algebraMap R K π)
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero)) →
      ∀ x : integralClosure R Ks,
        σ⁻¹ • x - x ^ Nat.card (ResidueField R) ∈ integralClosureMaximalIdeal R Ks
  /-- Norm compatibility: for a finite Galois subextension `L/K` of `Ks` with abelian Galois
  group and `x ∈ L^×`, every lift `σ ∈ G_K` of `i_K(N_{L/K} x)` fixes `L` pointwise, i.e.
  `i_K(N_{L/K} L^×)` lies in the image of `Gal(Ks/L)` in `G_K^ab`. -/
  normCompatible : ∀ (L : IntermediateField K Ks) [FiniteDimensional K L] [IsGalois K L],
    (∀ a b : L ≃ₐ[K] L, a * b = b * a) → ∀ (x : Lˣ) (σ : Field.absoluteGaloisGroupOf K Ks),
      (QuotientGroup.mk σ : TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)) =
          toMonoidHom (Units.map (Algebra.norm K : L →* K) x) →
        ∀ y : L, σ (y : Ks) = y

end IsDiscreteValuationRing
