import Canon.Lemmas.FurtherTheory.TiltingRibbon.RootLaws
import Canon.Lemmas.Tilting.Linkage.TwistMaximal

/-!
# The twist at a root of the parameter on vectors of maximal weight

Let `L (x, y)` be an integer for all weights `x`, `y`, and let `s` be a unit of a field of
characteristic zero.  The twist of a representation at `q = s ^ L` multiplies a vector of weight
`x`, above whose weight there is no other, by `q^(x, x + 2ρ) = s ^ (L (x, x + 2ρ))`
(`FurtherTheory.TiltingRibbon.rootTwist_apply_of_maximal`).
-/

universe v u

namespace FurtherTheory.TiltingRibbon

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct Tilting.IsRibbonStructure

/-- **The twist at a root of the parameter on vectors of maximal weight.**  Let `L (x, y)` be an
integer for all weights `x`, `y`.  On a finite-dimensional representation of type 1 at `q = s ^ L`
the twist multiplies a vector `m` of weight `x`, above whose weight there is no other, by
`q^(x, x + 2ρ) = s ^ n`, where `n = L (x, x + 2ρ)`. -/
theorem rootTwist_apply_of_maximal {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {k : Type u} [Field k] [Algebra ℚ k] {s : kˣ} {L : ℤ} {V : Type u} [AddCommGroup V]
    [Module k V] [Module.Finite k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V} {w : List I}
    (hC : C.IsFiniteType) (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) (hρ : IsTypeOne ρ)
    (hw : C.IsLongestWord w) {x : I → ℤ} {n : ℤ}
    (hn : C.index * n = L * (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho)) {m : V}
    (hm : m ∈ weightSpace ρ x)
    (hmax : ∀ z : I → ℤ, weightSpace ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    rootTwist s ρ w m = ((s ^ n : kˣ) : k) • m := by
  let K := AlgebraicClosure k
  obtain ⟨t, ht⟩ := exists_zpow_index_eq (C := C) hC (Units.map (algebraMap k K : k →* K) s)
  let b := Module.finBasis k V
  have h : twist C (t ^ L) (extendScalars K (map_zpow_eq ht L) ρ) w =
      (rootTwist s ρ w).baseChange K := by
    refine (LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis K b)).injective
      ((isBaseChangeAlong_rootTwist (φ := algebraMap k K) (map_zpow_eq ht L) (fun x y => ?_)
        (toMatrixAlgEquiv_extendScalars K (map_zpow_eq ht L) ρ b) hw hρ).trans
          (LinearMap.toMatrix_baseChange K (rootTwist s ρ w) _ _).symm)
    rw [map_zpow, ← ht, ← zpow_mul, ← zpow_mul, Int.mul_ediv_cancel' (hL x y)]
  have e := Tilting.twist_apply_of_maximal C (t ^ L) hC hw
    (M := ⟨K ⊗[k] V, extendScalars K (map_zpow_eq ht L) ρ⟩)
    (isTypeOne_extendScalars K (map_zpow_eq ht L) hρ)
    (one_tmul_mem_weightSpace_extendScalars K (map_zpow_eq ht L) hm)
    fun z hz => hmax z (weightSpace_ne_bot_of_extendScalars K (map_zpow_eq ht L) hρ hz)
  have e1 : (((t ^ L) ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : Kˣ) : K) =
      algebraMap k K ((s ^ n : kˣ) : k) := by
    refine congrArg Units.val (?_ : (t ^ L) ^
      (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) =
        Units.map (algebraMap k K : k →* K) (s ^ n))
    rw [map_zpow, ← ht, ← zpow_mul, ← zpow_mul, hn]
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) _ ?_
  refine (LinearMap.congr_fun h ((1 : K) ⊗ₜ[k] m)).symm.trans (e.trans ?_)
  rw [e1, TensorProduct.mk_apply, TensorProduct.tmul_smul, algebraMap_smul]

end FurtherTheory.TiltingRibbon
