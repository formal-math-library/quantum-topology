import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointGenerators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCrossing

/-!
# Expansions of the factors of a clasp

The clasp of two neighbouring legs is the product of the square of the Cartan part of the R-matrix
and two copies of its quasi part. For the commutators of two clasps on three legs one needs of
such a factor that it and its inverse are sums of transmuted pairs of total weight zero whose
scalars can be shared between the legs, and that the conjugation by it of an element in one of its
legs expands with decaying factors in the other one.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.firstPair`, `lastPair`: the neighbouring pairs of three legs.
* `Canon.FormalQuantumGroup.IsTransmutedPair`: pairs of the two graded lattices.
* `Canon.FormalQuantumGroup.IsPairExpansion`: expansions of an element of the square in them.
* `Canon.FormalQuantumGroup.IsSecondLegConjugation`, `IsFirstLegConjugation`: expansions of the
  conjugations of the second and of the first leg.

## Main results

* `Canon.FormalQuantumGroup.IsTransmutedPair.isRootWeight`: the weights of a transmuted pair.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup

/-- The first two of three legs. -/
abbrev firstPair : Fin 2 ↪ Fin 3 := pairLeg (show (0 : Fin 3) ≠ 1 by decide)

/-- The last two of three legs. -/
abbrev lastPair : Fin 2 ↪ Fin 3 := pairLeg (show (1 : Fin 3) ≠ 2 by decide)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {ι : Type*}
  (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)

/-- The elements `l`, `r` form a transmuted pair of weights `g`, `-g`: they lie in the integral
lattices, the first one after the tail, and in every bilinear expression they can be replaced by
such a pair of the middle lattices. -/
def IsTransmutedPair (g : I →₀ ℤ) (l r : RootPower D.a d 1) : Prop :=
  l * rootLeg D.a d 0 (K D.a d g) ∈ weightSpan e wt g ∧ r ∈ weightSpan e wt (-g) ∧
    ∃ l' r', l' * rootLeg D.a d 0 (K D.a d g) ∈ weightLattice e wt s g ∧
      r' ∈ weightLattice e wt s (-g) ∧
      ∀ (m : ℕ) (β : RootPower D.a d 1 →ₗ[PowerSeries ℂ]
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d m), β l r = β l' r'

/-- An element of the square is the sum of transmuted pairs of total weight zero, with a member
tending to zero. -/
structure IsPairExpansion {P : Type*} (g : P → I →₀ ℤ) (l r : P → RootPower D.a d 1)
    (x : RootPower D.a d 2) : Prop where
  pair : ∀ p, IsTransmutedPair e wt s (g p) (l p) (r p)
  null : ∀ N : ℕ, {p | ¬ (∃ y, l p = (X : PowerSeries ℂ) ^ N • y) ∧
    ¬ ∃ y, r p = (X : PowerSeries ℂ) ^ N • y}.Finite
  hasAdicSum : HasAdicSum (X : PowerSeries ℂ) (fun p ↦
    rootPlace D.a d (singleLeg (0 : Fin 2)) (l p) * rootPlace D.a d (singleLeg 1) (r p)) x

/-- Conjugation by `x` of an element `z` of weight `γ` in the second leg is the sum of the `φ p` in
the first leg times the `δ p γ z` in the second. The `φ p` have the weights `g p` and are
multiples of `(q; q)` of indices `ν p` tending to infinity; the `δ p γ` lower the weight by `g p`
and respect the lattices of twisted elements. -/
structure IsSecondLegConjugation {P : Type*} (ν : P → ℕ) (g : P → I →₀ ℤ)
    (φ : P → RootPower D.a d 1)
    (δ : P → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1)
    (x : (RootPower D.a d 2)ˣ) : Prop where
  finite : ∀ j, {p | ν p ≤ j}.Finite
  finite_weight : ∀ γ, {p | g p = γ}.Finite
  factor_span : ∀ p, φ p * rootLeg D.a d 0 (K D.a d (g p)) ∈ weightSpan e wt (g p)
  factor_lattice : ∀ p, ∃ y, y * rootLeg D.a d 0 (K D.a d (g p)) ∈ weightLattice e wt s (g p) ∧
    φ p = rootPochhammer ℂ (ν p) • y
  map_span : ∀ p γ, ∀ z ∈ weightSpan e wt γ,
    δ p γ (z * rootLeg D.a d 0 (K D.a d (-γ))) * rootLeg D.a d 0 (K D.a d γ) ∈
      weightSpan e wt (γ - g p)
  map_lattice : ∀ p γ, ∀ z ∈ weightLattice e wt s γ,
    δ p γ (z * rootLeg D.a d 0 (K D.a d (-γ))) * rootLeg D.a d 0 (K D.a d γ) ∈
      weightLattice e wt s (γ - g p)
  hasAdicSum : ∀ γ z, IsRootWeight D d γ z → HasAdicSum (X : PowerSeries ℂ)
    (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2)) (φ p) *
      rootPlace D.a d (singleLeg 1) (δ p γ z))
    ((x : RootPower D.a d 2) * rootPlace D.a d (singleLeg (1 : Fin 2)) z * ↑x⁻¹)

/-- Conjugation by `x` of an element `z` of weight `γ` in the first leg is the sum of the `δ p γ z`
in the first leg times the `η p` in the second. The `η p` have the weights `g p` and are multiples
of `(q; q)` of indices `ν p` tending to infinity; the `δ p γ` lower the weight by `g p` and take
plain elements to twisted ones. -/
structure IsFirstLegConjugation {P : Type*} (ν : P → ℕ) (g : P → I →₀ ℤ)
    (η : P → RootPower D.a d 1)
    (δ : P → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1)
    (x : (RootPower D.a d 2)ˣ) : Prop where
  finite : ∀ j, {p | ν p ≤ j}.Finite
  finite_weight : ∀ γ, {p | g p = γ}.Finite
  factor_span : ∀ p, η p ∈ weightSpan e wt (g p)
  factor_lattice : ∀ p, ∃ y ∈ weightLattice e wt s (g p), η p = rootPochhammer ℂ (ν p) • y
  map_span : ∀ p γ, ∀ z ∈ weightSpan e wt γ,
    δ p γ z * rootLeg D.a d 0 (K D.a d (-g p)) ∈ weightSpan e wt (γ - g p)
  map_lattice : ∀ p γ, ∀ z ∈ weightLattice e wt s γ,
    δ p γ z * rootLeg D.a d 0 (K D.a d (-g p)) ∈ weightLattice e wt s (γ - g p)
  hasAdicSum : ∀ γ z, IsRootWeight D d γ z → HasAdicSum (X : PowerSeries ℂ)
    (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2)) (δ p γ z) *
      rootPlace D.a d (singleLeg 1) (η p))
    ((x : RootPower D.a d 2) * rootPlace D.a d (singleLeg (0 : Fin 2)) z * ↑x⁻¹)

variable {e wt s}

/-- An element with its tail taken off and put back. -/
theorem mul_K_mul_K_neg (x : RootPower D.a d 1) (γ : I →₀ ℤ) :
    x * rootLeg D.a d 0 (K D.a d γ) * rootLeg D.a d 0 (K D.a d (-γ)) = x := by
  rw [mul_assoc, rootLeg_K_mul_neg, mul_one]

/-- An element of a weight after a tail has the weight. -/
theorem isRootWeight_of_mul_K {γ δ : I →₀ ℤ} {x : RootPower D.a d 1}
    (hx : IsRootWeight D d γ (x * rootLeg D.a d 0 (K D.a d δ))) : IsRootWeight D d γ x := by
  simpa [mul_K_mul_K_neg] using hx.mul (isRootWeight_rootLeg_K (-δ))

/-- The two members of a transmuted pair have opposite weights. -/
theorem IsTransmutedPair.isRootWeight
    (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J))) {g : I →₀ ℤ}
    {l r : RootPower D.a d 1} (h : IsTransmutedPair e wt s g l r) :
    IsRootWeight D d g l ∧ IsRootWeight D d (-g) r :=
  ⟨isRootWeight_of_mul_K (isRootWeight_of_mem_weightSpan hwt h.1),
    isRootWeight_of_mem_weightSpan hwt h.2.1⟩

end Canon.FormalQuantumGroup

end
