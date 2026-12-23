import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCartan
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.WeightComponents
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanFactors

/-!
# Conjugation by the R-matrix through expansions of the quasi-R-matrix

Let `Θ⁻¹ = ∑ uₚ ⊗ cₚ` and `Θ = ∑ aₚ ⊗ Bₚ` with `uₚ`, `aₚ` of weight `-μₚ` and `cₚ`, `Bₚ` of weight
`μₚ`. As the R-matrix is `D Θ⁻¹`, it conjugates a first leg `x` of weight `γ` to
`∑ (uₚ ▷ x) ⊗ K_{γ - μₚ} cₚ`, its inverse conjugates a second one to
`∑ aₚ K_{-γ} ⊗ (Bₚ ▷ x)`, and the two crossings take a pair of weight elements to double sums of
pairs of weight elements.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 7.2 and 8.7.

## Main definitions

* `Canon.FormalQuantumGroup.cartanUnit`: the Cartan part `D` as a unit.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_conj_first`, `hasAdicSum_conj_second`: the
  conjugations of one leg.
* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_crossingOver_pair`,
  `hasAdicSum_crossingUnder_pair`: the crossings of a pair.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section General

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {γ δ : I →₀ ℤ}

omit [Fintype I] [DecidableEq I] in
/-- An element of `U_ℏ` placed in a leg. -/
theorem rootPlace_singleLeg_rootLeg {n : ℕ} (l : Fin n) (z : FormalQuantumGroup D.a d) :
    rootPlace D.a d (singleLeg l) (rootLeg D.a d 0 z) = rootLeg D.a d l z :=
  rootPlace_rootLeg (singleLeg l) 0 z

/-- The adjoint action adds weights. -/
theorem IsRootWeight.adjoint {x y : RootPower D.a d 1} (hy : IsRootWeight D d δ y)
    (hx : IsRootWeight D d γ x) (h : IsStandardData D d w) :
    IsRootWeight D d (δ + γ) (sandwichLeg h (0 : Fin 1) (h.rootComul y) x) := fun i ↦ by
  set ρ := (sandwichLeg h (0 : Fin 1)).comp h.rootComul with hρ
  have key := LinearMap.congr_fun (congrArg ρ (hy i)) x
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    Int.cast_smul_eq_zsmul, map_zsmul, LinearMap.smul_apply] at key
  simp only [hρ, AlgHom.comp_apply, sandwichLeg_rootComul_H] at key
  rw [hx i, Int.cast_smul_eq_zsmul, map_zsmul, sub_eq_iff_eq_add] at key
  rw [key, Int.cast_smul_eq_zsmul, map_add, add_smul]

omit [DecidableEq I] in
/-- Opposite matrices give inverse Cartan factors. -/
theorem rootMk_cartanFactor_mul_neg (C : Matrix I I k) :
    rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor C)) *
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-C))) = 1 := by
  rw [← map_mul, ← map_mul, cartanFactor, cartanFactor,
    show algebraMap ℚ k (1 / 2) • (∑ i, ∑ j, (-C) i j • cartanPair (k := k) i j) =
      -(algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j • cartanPair (k := k) i j) by
    simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.neg_apply]
      module, expSeries_mul_neg, map_one, map_one]

/-- The Cartan part `D` of the R-matrix, as a unit of the square of `U_√ℏ`. -/
def cartanUnit (D : CartanDatum I) (d : I → kˣ) : (RootPower D.a d 2)ˣ where
  val := rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (gramMatrix D.a d)⁻¹))
  inv := rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹)))
  val_inv := rootMk_cartanFactor_mul_neg _
  inv_val := by simpa using rootMk_cartanFactor_mul_neg (D := D) (d := d) (-(gramMatrix D.a d)⁻¹)

/-- The Cartan factor conjugates a pair of weight elements by `K` of each weight in the other
leg. -/
theorem IsStandardData.cartanFactor_conj_pair (h : IsStandardData D d w)
    {x y : FormalQuantumGroup D.a d} (hx : IsRootWeight D d γ (rootLeg D.a d 0 x))
    (hy : IsRootWeight D d δ (rootLeg D.a d 0 y)) :
    rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (gramMatrix D.a d)⁻¹)) *
        (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) *
        rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))) =
      rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (x * K D.a d δ)) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d γ * y)) := by
  have hT : ∀ (l : Fin 2) (z : FormalQuantumGroup D.a d),
      toRootPower D.a d 2 (tensorLeg D.a d l z) = rootLeg D.a d l z := fun l z ↦ by
    obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) z
    rfl
  have hmove : ∀ (l l' : Fin 2), l ≠ l' → ∀ {z : FormalQuantumGroup D.a d} {ε : I →₀ ℤ},
      IsRootWeight D d ε (rootLeg D.a d 0 z) →
      rootLeg D.a d l z * rootMk D.a d 2
          (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))) =
        rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))) *
          rootLeg D.a d l' (K D.a d ε) * rootLeg D.a d l z := fun l l' hll z ε hz ↦ by
    have hz' : ∀ j, H D.a d j * z - z * H D.a d j = (D.rootLattice.coroot j ε : k) • z := fun j ↦ by
      refine rootLeg_injective ?_
      rw [map_sub, map_mul, map_mul, hz j, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
        map_zsmul]
    have key := congrArg (toRootPower D.a d 2) (tensorLeg_mul_cartanFactor h hll hz')
    erw [map_mul, map_mul, map_mul, hT, hT] at key
    exact key
  have hDD := rootMk_cartanFactor_mul_neg (D := D) (d := d) (gramMatrix D.a d)⁻¹
  have e0 := rootPlace_singleLeg_rootLeg (D := D) (d := d) (0 : Fin 2)
  have e1 := rootPlace_singleLeg_rootLeg (D := D) (d := d) (1 : Fin 2)
  have hc : Commute (rootLeg D.a d (1 : Fin 2) (K D.a d γ))
      (rootLeg D.a d 0 (x * K D.a d δ)) := by
    rw [← e0, ← e1]
    exact commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _
  rw [e0, e1, e0, e1, mul_assoc, mul_assoc (rootLeg D.a d 0 x), hmove 1 0 (by decide) hy,
    ← mul_assoc (rootLeg D.a d 0 x), ← mul_assoc (rootLeg D.a d 0 x), hmove 0 1 (by decide) hx,
    mul_assoc (_ * _) (rootLeg D.a d 0 x), ← map_mul (rootLeg D.a d (0 : Fin 2)), ← mul_assoc,
    ← mul_assoc, ← mul_assoc, hDD, one_mul, hc.eq, mul_assoc,
    ← map_mul (rootLeg D.a d (1 : Fin 2))]

end General

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {P : Type*} {μ : P → I →₀ ℤ} {u c a B : P → FormalQuantumGroup D.a d} {γ δ : I →₀ ℤ}

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- The R-matrix conjugates a first leg of weight `γ` to the adjoint actions of the first factors of
an expansion of `Θ⁻¹`. -/
theorem hasAdicSum_conj_first (hu : ∀ p, IsRootWeight D d (-μ p) (rootLeg D.a d 0 (u p)))
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (u p) * rootLeg D.a d 1 (c p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))))
    {x : RootPower D.a d 1} (hx : IsRootWeight D d γ x) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
          (sandwichLeg h (0 : Fin 1) (h.rootComul (rootLeg D.a d 0 (u p))) x) *
        rootPlace D.a d (singleLeg (1 : Fin 2))
          (rootLeg D.a d 0 (K D.a d (γ - μ p)) * rootLeg D.a d 0 (c p)))
      ((rootRMatrix h : RootPower D.a d 2) * rootPlace D.a d (singleLeg (0 : Fin 2)) x *
        ↑(rootRMatrix h)⁻¹) := by
  have hterm : ∀ p, adjointFirst h (rootLeg D.a d (0 : Fin 2) (u p) * rootLeg D.a d 1 (c p))
      (rootPlace D.a d (singleLeg (0 : Fin 2)) x) =
      rootPlace D.a d (singleLeg (0 : Fin 2))
          (sandwichLeg h (0 : Fin 1) (h.rootComul (rootLeg D.a d 0 (u p))) x) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (c p)) := fun p ↦ by
    have e0 : rootLeg D.a d (0 : Fin 2) (u p) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (u p)) :=
      (rootPlace_singleLeg_rootLeg _ _).symm
    have e1 : rootLeg D.a d (1 : Fin 2) (c p) =
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (c p)) :=
      (rootPlace_singleLeg_rootLeg _ _).symm
    rw [e0, e1, map_mul, Module.End.mul_apply, adjointFirst_one,
      (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ x).eq,
      adjointFirst_zero]
  have h1 := hsum.map (((adjointFirst h (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
      (cartanFactor (gramMatrix D.a d)⁻¹))))) ∘ₗ
    (adjointFirst h).toLinearMap.flip (rootPlace D.a d (singleLeg (0 : Fin 2)) x))
  convert h1 using 1
  · funext p
    rw [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply, hterm,
      adjointFirst_cartanFactor h ((hu p).adjoint hx h), neg_add_eq_sub]
  · rw [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
      ← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul]
    exact (adjointFirst_rMatrix h x).symm

/-- The inverse R-matrix conjugates a second leg of weight `γ` to the adjoint actions of the second
factors of an expansion of `Θ`. -/
theorem hasAdicSum_conj_second
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (a p) * rootLeg D.a d 1 (B p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))))
    {x : RootPower D.a d 1} (hx : IsRootWeight D d γ x) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
          (rootLeg D.a d 0 (a p * K D.a d (μ p)) * rootLeg D.a d 0 (K D.a d (-μ p - γ))) *
        rootPlace D.a d (singleLeg (1 : Fin 2))
          (sandwichLeg h (0 : Fin 1) (h.rootComul (rootLeg D.a d 0 (B p))) x))
      ((↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) * rootPlace D.a d (singleLeg (1 : Fin 2)) x *
        rootRMatrix h) := by
  have h0 : adjointSecond h (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (cartanFactor (-(gramMatrix D.a d)⁻¹)))) (rootPlace D.a d (singleLeg (1 : Fin 2)) x) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-γ))) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) x := by
    have e := adjointSecond_cartanFactor_neg h hx 1
    rw [map_one, mul_one, mul_one] at e
    rw [e, (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) x _).eq]
  have h1 := hsum.map ((adjointSecond h).toLinearMap.flip
    (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-γ))) *
      rootPlace D.a d (singleLeg (1 : Fin 2)) x))
  convert h1 using 1
  · funext p
    have e0 : rootLeg D.a d (0 : Fin 2) (a p) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (a p)) :=
      (rootPlace_singleLeg_rootLeg _ _).symm
    have e1 : rootLeg D.a d (1 : Fin 2) (B p) =
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (B p)) :=
      (rootPlace_singleLeg_rootLeg _ _).symm
    rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, e0, e1, map_mul (adjointSecond h),
      Module.End.mul_apply,
      adjointSecond_one, adjointSecond_zero, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      mul_assoc, K_mul_K, show μ p + (-μ p - γ) = -γ by abel]
  · rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, ← h0, ← Module.End.mul_apply, ← map_mul,
      ← map_mul, ← map_mul]
    exact (adjointSecond_rMatrix_inv h x).symm

section Pair

variable (hu : ∀ p, IsRootWeight D d (-μ p) (rootLeg D.a d 0 (u p)))
  (hc : ∀ p, IsRootWeight D d (μ p) (rootLeg D.a d 0 (c p)))
  (ha : ∀ p, IsRootWeight D d (-μ p) (rootLeg D.a d 0 (a p)))
  (hB : ∀ p, IsRootWeight D d (μ p) (rootLeg D.a d 0 (B p)))
  (huc : HasAdicSum (X : PowerSeries ℂ)
    (fun p ↦ rootLeg D.a d (0 : Fin 2) (u p) * rootLeg D.a d 1 (c p))
    (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
      (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))))
  (haB : HasAdicSum (X : PowerSeries ℂ)
    (fun p ↦ rootLeg D.a d (0 : Fin 2) (a p) * rootLeg D.a d 1 (B p))
    (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))))
  {x y : FormalQuantumGroup D.a d} (hx : IsRootWeight D d γ (rootLeg D.a d 0 x))
  (hy : IsRootWeight D d δ (rootLeg D.a d 0 y))

include hu hc ha hB huc haB hx hy in
/-- The crossing pushed down takes a pair of weight elements to a double sum of pairs, of weights
`δ + μₚ + μ_q` in the first leg. -/
theorem hasAdicSum_crossingOver_pair :
    HasAdicSum (X : PowerSeries ℂ)
        (fun z : P × P ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
            (rootLeg D.a d 0 (K D.a d (γ - (μ z.1 + μ z.2)) * (c z.1 * y * B z.2))) *
          rootPlace D.a d (singleLeg (1 : Fin 2))
            (rootLeg D.a d 0 (u z.1 * x * a z.2 * K D.a d (δ + (μ z.1 + μ z.2)))))
        (crossingOver h (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 y))) ∧
      ∀ z : P × P, IsLegWeight D d (0 : Fin 2) (δ + (μ z.1 + μ z.2))
        (rootPlace D.a d (singleLeg (0 : Fin 2))
            (rootLeg D.a d 0 (K D.a d (γ - (μ z.1 + μ z.2)) * (c z.1 * y * B z.2))) *
          rootPlace D.a d (singleLeg (1 : Fin 2))
            (rootLeg D.a d 0 (u z.1 * x * a z.2 * K D.a d (δ + (μ z.1 + μ z.2))))) := by
  have hW : ∀ z : P × P,
      IsRootWeight D d (-μ z.1 + (γ + -μ z.2)) (rootLeg D.a d 0 (u z.1 * (x * a z.2))) ∧
      IsRootWeight D d (μ z.1 + (δ + μ z.2)) (rootLeg D.a d 0 (c z.1 * (y * B z.2))) := fun z ↦ by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact ⟨(hu _).mul (hx.mul (ha _)), (hc _).mul (hy.mul (hB _))⟩
  refine ⟨?_, fun z ↦ IsRootWeight.isLegWeight_pair ?_ _⟩
  · have hg := haB.map (LinearMap.mulLeft (PowerSeries ℂ)
      (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 x) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 y)))
    have hfg := huc.mul_prod hg huc.isAdicNull hg.isAdicNull
    have hm := hfg.map ((rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      LinearMap.mulLeft (PowerSeries ℂ) (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (cartanFactor (gramMatrix D.a d)⁻¹))) ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ) (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (cartanFactor (-(gramMatrix D.a d)⁻¹)))))
    convert hm using 1
    · funext z
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply]
      simp only [← rootPlace_singleLeg_rootLeg (0 : Fin 2) (u z.1),
        ← rootPlace_singleLeg_rootLeg (1 : Fin 2) (c z.1),
        ← rootPlace_singleLeg_rootLeg (0 : Fin 2) (a z.2),
        ← rootPlace_singleLeg_rootLeg (1 : Fin 2) (B z.2)]
      rw [FormalQuantumGroup.pair_mul_pair, FormalQuantumGroup.pair_mul_pair,
        ← map_mul (rootLeg D.a d (0 : Fin 1)),
        ← map_mul (rootLeg D.a d (0 : Fin 1)), ← map_mul (rootLeg D.a d (0 : Fin 1)),
        ← map_mul (rootLeg D.a d (0 : Fin 1))]
      rw [← mul_assoc (rootMk D.a d 2 _), h.cartanFactor_conj_pair (hW z).1 (hW z).2,
        map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero, rootPlace_swap_one,
        (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq,
        show -μ z.1 + (γ + -μ z.2) = γ - (μ z.1 + μ z.2) by abel,
        show μ z.1 + (δ + μ z.2) = δ + (μ z.1 + μ z.2) by abel]
      simp only [mul_assoc]
    · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, crossingOver, coe_rootRMatrix, coe_rootRMatrix_inv,
        rMatrixSeries, rMatrixInvSeries, map_mul (HAdic.squareParameter (k := ℂ)),
        map_mul (rootMk D.a d 2), mul_assoc]
  · rw [map_mul, map_mul, map_mul, show δ + (μ z.1 + μ z.2) = 0 + (μ z.1 + δ + μ z.2) by abel]
    exact (isRootWeight_rootLeg_K _).mul (((hc _).mul hy).mul (hB _))

include hu ha huc haB hx hy in
/-- The crossing pushed up takes a pair of weight elements to a double sum of pairs, of weights
`δ - μₚ - μ_q` in the first leg. -/
theorem hasAdicSum_crossingUnder_pair :
    HasAdicSum (X : PowerSeries ℂ)
        (fun z : P × P ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
            (rootLeg D.a d 0 (a z.1 * (y * K D.a d (-γ)) * u z.2)) *
          rootPlace D.a d (singleLeg (1 : Fin 2))
            (rootLeg D.a d 0 (B z.1 * (K D.a d (-δ) * x) * c z.2)))
        (crossingUnder h (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 y))) ∧
      ∀ z : P × P, IsLegWeight D d (0 : Fin 2) (δ - (μ z.1 + μ z.2))
        (rootPlace D.a d (singleLeg (0 : Fin 2))
            (rootLeg D.a d 0 (a z.1 * (y * K D.a d (-γ)) * u z.2)) *
          rootPlace D.a d (singleLeg (1 : Fin 2))
            (rootLeg D.a d 0 (B z.1 * (K D.a d (-δ) * x) * c z.2))) := by
  have hW : IsRootWeight D d δ (rootLeg D.a d 0 (y * K D.a d (-γ))) ∧
      IsRootWeight D d γ (rootLeg D.a d 0 (K D.a d (-δ) * x)) := by
    rw [map_mul, map_mul]
    exact ⟨add_zero δ ▸ hy.mul (isRootWeight_rootLeg_K _),
      zero_add γ ▸ (isRootWeight_rootLeg_K _).mul hx⟩
  refine ⟨?_, fun z ↦ IsRootWeight.isLegWeight_pair ?_ _⟩
  · have hg := huc.map (LinearMap.mulLeft (PowerSeries ℂ)
      (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (y * K D.a d (-γ))) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-δ) * x))))
    have hfg := haB.mul_prod hg haB.isAdicNull hg.isAdicNull
    have hneg := rootMk_cartanFactor_mul_neg (D := D) (d := d) (-(gramMatrix D.a d)⁻¹)
    rw [neg_neg] at hneg
    have hZ := h.cartanFactor_conj_pair hW.1 hW.2
    rw [mul_assoc y, ← mul_assoc (K D.a d δ), K_mul_K, K_mul_K, neg_add_cancel, add_neg_cancel,
      K_zero_eq_one, mul_one, one_mul] at hZ
    convert hfg using 1
    · funext z
      simp only [LinearMap.mulLeft_apply]
      simp only [← rootPlace_singleLeg_rootLeg (0 : Fin 2) (u z.2),
        ← rootPlace_singleLeg_rootLeg (1 : Fin 2) (c z.2),
        ← rootPlace_singleLeg_rootLeg (0 : Fin 2) (a z.1),
        ← rootPlace_singleLeg_rootLeg (1 : Fin 2) (B z.1)]
      rw [FormalQuantumGroup.pair_mul_pair, FormalQuantumGroup.pair_mul_pair,
        ← map_mul (rootLeg D.a d (0 : Fin 1)),
        ← map_mul (rootLeg D.a d (0 : Fin 1)), ← map_mul (rootLeg D.a d (0 : Fin 1)),
        ← map_mul (rootLeg D.a d (0 : Fin 1))]
      simp only [mul_assoc]
    · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, crossingUnder, coe_rootRMatrix, coe_rootRMatrix_inv,
        rMatrixSeries, rMatrixInvSeries, map_mul (HAdic.squareParameter (k := ℂ)),
        map_mul (rootMk D.a d 2), map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero,
        rootPlace_swap_one]
      rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq, ← hZ]
      simp only [mul_assoc]
      generalize rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (cartanFactor (gramMatrix D.a d)⁻¹)) = D₁ at hneg ⊢
      generalize rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (cartanFactor (-(gramMatrix D.a d)⁻¹))) = D₂ at hneg ⊢
      simp only [← mul_assoc D₂ D₁, hneg, one_mul]
  · rw [map_mul, map_mul, map_mul,
      show δ - (μ z.1 + μ z.2) = -μ z.1 + (δ + 0) + -μ z.2 by abel]
    exact ((ha _).mul (hy.mul (isRootWeight_rootLeg_K _))).mul (hu _)

end Pair

end IsStandardData

end Canon.FormalQuantumGroup

end
