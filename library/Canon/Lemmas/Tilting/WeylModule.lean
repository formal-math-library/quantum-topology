/-
Weyl modules of the restricted quantum group: coordinates in rank one.
-/
import Canon.Tilting.WeylModule
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.Tilting.IntegralLattice
import Canon.Lemmas.Tilting.WeylVector
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.VermaLift

/-!
# Lemmas on Weyl modules at a value of the parameter

Let `W = Tilting.WeylModule C B ζ x` be the Weyl module of highest weight `x` at a unit `ζ` of a
commutative ring `B`, with generator `v = Tilting.WeylModule.highestWeightVector C B ζ x`.  The
action on `v` in every rank is in `Canon.Lemmas.Tilting.WeylVector`.

In rank one, for `x = n` a natural number, `Tilting.WeylModule.rankOneCoord` gives coordinates
`W ≃ B ^ (n + 1)` in which the divided powers `E^(r)`, `F^(r)` act by the matrices
`Sl2Weyl.EDiv`, `Sl2Weyl.FDiv` of Gaussian binomial coefficients at `ζ ^ d`, and `K_i` and the
binomial elements act diagonally.
-/

namespace Tilting

open QuantumGroup TensorProduct

attribute [local instance] instModuleSpan instIsScalarTowerSpan

namespace WeylModule

/-! ### Rank one: the Weyl module of highest weight `n` -/

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ)

/-- Coordinates on the Weyl module of highest weight `n` of a quantum group of rank one at any
unit `ζ`: it is free of rank `n + 1`. -/
noncomputable def rankOneCoord (hx : x default = n) :
    WeylModule C B ζ x ≃ₗ[B] (Fin (n + 1) → B) :=
  letI := specializationAlgebra B ζ
  Sl2Weyl.specializedCoord (v := genericVector C x)
    (algebraMap_laurentSubalgebra_injective ℤ ℚ)
    (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ)
    (qFactorial_genericParameter_pow_ne_zero ℚ (C.d_pos default).ne')
    (SimpleModule.rankOneEquiv (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) n
      (fun _ hm => genericParameter_pow_ne_one ℚ hm)
      (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
      (by rw [weight_root, hx]))
    (SimpleModule.rankOneEquiv_simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
      (C.weight x) n (fun _ hm => genericParameter_pow_ne_one ℚ hm)
      (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
      (by rw [weight_root, hx])) B

variable (hx : x default = n)

/-- The highest weight vector has coordinates `(1, 0, …, 0)`. -/
theorem rankOneCoord_highestWeightVector :
    rankOneCoord C B ζ x n hx (WeylModule.highestWeightVector C B ζ x) = Pi.single 0 1 :=
  letI := specializationAlgebra B ζ
  Sl2Weyl.specializedCoord_generator (v := genericVector C x) _ _ _ _ _ _ B

/-- In coordinates, the divided power `E^(r)` acts on the Weyl module of highest weight `n` by
the matrix with `e_j ↦ [n - j + r choose r] e_(j - r)`, the Gaussian binomial coefficients
being taken at `ζ ^ d`. -/
theorem rankOneCoord_E_smul (i : I) (r : ℕ) (w : WeylModule C B ζ x) :
    rankOneCoord C B ζ x n hx (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • w) =
      (Sl2Weyl.EDiv (ζ ^ C.d default) n r).mulVec (rankOneCoord C B ζ x n hx w) :=
  letI := specializationAlgebra B ζ
  Sl2Weyl.specializedCoord_dividedPower_E (v := genericVector C x) _ _ _ _ _ _ B i r w ζ
    (map_specialization_laurentUnit B ζ)

/-- In coordinates, the divided power `F^(r)` acts on the Weyl module of highest weight `n` by
the matrix with `e_j ↦ [j + r choose r] e_(j + r)`, the Gaussian binomial coefficients being
taken at `ζ ^ d`. -/
theorem rankOneCoord_F_smul (i : I) (r : ℕ) (w : WeylModule C B ζ x) :
    rankOneCoord C B ζ x n hx (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • w) =
      (Sl2Weyl.FDiv (ζ ^ C.d default) n r).mulVec (rankOneCoord C B ζ x n hx w) :=
  letI := specializationAlgebra B ζ
  Sl2Weyl.specializedCoord_dividedPower_F (v := genericVector C x) _ _ _ _ _ _ B i r w ζ
    (map_specialization_laurentUnit B ζ)

/-- In coordinates, `K_i` multiplies the `j`-th coordinate of the Weyl module of highest weight
`n` by `ζ_i ^ (n - 2 j)`, where `ζ_i = ζ ^ d`. -/
theorem rankOneCoord_K_root_smul (i : I) (w : WeylModule C B ζ x) (j : Fin (n + 1)) :
    rankOneCoord C B ζ x n hx (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        ((RootDatum.rootLattice C).root i) • w) j =
      (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B) *
        rankOneCoord C B ζ x n hx w j := by
  have h := (letI := specializationAlgebra B ζ
    Sl2Weyl.specializedCoord_K (v := genericVector C x)
      (algebraMap_laurentSubalgebra_injective ℤ ℚ)
      (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ)
      (qFactorial_genericParameter_pow_ne_zero ℚ (C.d_pos default).ne')
      (SimpleModule.rankOneEquiv (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) n
        (fun _ hm => genericParameter_pow_ne_one ℚ hm)
        (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
        (by rw [weight_root, hx]))
      (SimpleModule.rankOneEquiv_simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
        (C.weight x) n (fun _ hm => genericParameter_pow_ne_one ℚ hm)
        (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
        (by rw [weight_root, hx])) B ((RootDatum.rootLattice C).root i) w j ζ
      (map_specialization_laurentUnit B ζ))
  have e : C.weight x ((RootDatum.rootLattice C).root i) -
      ((j : ℕ) : ℤ) * (RootDatum.rootLattice C).pairing default
        ((RootDatum.rootLattice C).root i) = (C.d default : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) := by
    rw [Unique.eq_default i, weight_root, hx, LatticeDatum.pairing_root, C.cartan_diag]
    ring
  refine h.trans ?_
  congr 1
  rw [e, zpow_mul, zpow_natCast]

/-- In coordinates, `K_μ` multiplies the `j`-th coordinate of the Weyl module of highest weight
`n` by `ζ ^ ((μ | x) - j ⟨μ, α⟩)`. -/
theorem rankOneCoord_K_smul (μ : I →₀ ℤ) (w : WeylModule C B ζ x) (j : Fin (n + 1)) :
    rankOneCoord C B ζ x n hx (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • w) j =
      ((ζ ^ (C.weight x μ - ((j : ℕ) : ℤ) * (RootDatum.rootLattice C).pairing default μ) :
        Bˣ) : B) * rankOneCoord C B ζ x n hx w j :=
  letI := specializationAlgebra B ζ
  Sl2Weyl.specializedCoord_K (v := genericVector C x)
    (algebraMap_laurentSubalgebra_injective ℤ ℚ)
    (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ)
    (qFactorial_genericParameter_pow_ne_zero ℚ (C.d_pos default).ne')
    (SimpleModule.rankOneEquiv (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) n
      (fun _ hm => genericParameter_pow_ne_one ℚ hm)
      (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
      (by rw [weight_root, hx]))
    (SimpleModule.rankOneEquiv_simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
      (C.weight x) n (fun _ hm => genericParameter_pow_ne_one ℚ hm)
      (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
      (by rw [weight_root, hx])) B μ w j ζ
    (map_specialization_laurentUnit B ζ)

/-- In coordinates, the binomial element `[K_i; c choose t]` multiplies the `j`-th coordinate
of the Weyl module of highest weight `n` by the Gaussian binomial coefficient
`[n - 2 j + c choose t]` at `ζ_i = ζ ^ d`. -/
theorem rankOneCoord_kBinomial_smul (i : I) (c : ℤ) (t : ℕ) (w : WeylModule C B ζ x)
    (j : Fin (n + 1)) :
    rankOneCoord C B ζ x n hx (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i c t • w) j =
      qBinomialInt (ζ ^ C.d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c) t *
        rankOneCoord C B ζ x n hx w j := by
  have hi := Unique.eq_default i
  subst hi
  exact (letI := specializationAlgebra B ζ
    Sl2Weyl.specializedCoord_kBinom (v := genericVector C x)
      (algebraMap_laurentSubalgebra_injective ℤ ℚ)
      (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ)
      (qFactorial_genericParameter_pow_ne_zero ℚ (C.d_pos default).ne')
      (SimpleModule.rankOneEquiv (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) n
        (fun _ hm => genericParameter_pow_ne_one ℚ hm)
        (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
        (by rw [weight_root, hx]))
      (SimpleModule.rankOneEquiv_simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
        (C.weight x) n (fun _ hm => genericParameter_pow_ne_one ℚ hm)
        (genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos default).ne')
        (by rw [weight_root, hx])) B (fun _ hm => genericParameter_pow_ne_one ℚ hm) c t _ w j ζ
      (map_specialization_laurentUnit B ζ))

end RankOne

end WeylModule

end Tilting
