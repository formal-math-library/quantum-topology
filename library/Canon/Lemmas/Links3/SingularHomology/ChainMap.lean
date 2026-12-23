import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# Multiples of the chain map of a continuous map

## Main results

* `SingularHomology.zsmul_singularChainComplex_map_ne_zero`: for a map from a nonempty space no
  nonzero multiple of the map of integral singular chains is zero.
-/

namespace SingularHomology

open CategoryTheory Opposite Simplicial

/-- The chain `1 · σ` of a simplex `σ` of a simplicial set has infinite order. -/
theorem zsmul_ιChainComplex_ne_zero {S : SSet.{0}} {k : ℕ} (σ : S _⦋k⦌) {n : ℤ} (hn : n ≠ 0) :
    n • S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ : ∃ e : (S.chainComplex (ModuleCat.of ℤ ℤ)).X k →ₗ[ℤ] (S _⦋k⦌ →₀ ℤ),
      e ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom (1 : ℤ)) = Finsupp.single σ 1 :=
    ⟨(AlgebraicTopology.sigmaConstLinearEquivFinsupp _ (ModuleCat.of ℤ ℤ)).toLinearMap,
      AlgebraicTopology.sigmaConstLinearEquivFinsupp_ι _ (ModuleCat.of ℤ ℤ) σ (1 : ℤ)⟩
  have h1 : n • (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom (1 : ℤ) = 0 :=
    congrArg (fun φ => φ.hom (1 : ℤ)) h
  have h2 := congrArg e h1
  rw [map_zsmul, he, map_zero] at h2
  simp [hn] at h2

/-- A map of simplicial sets induces a map of integral chains of which no nonzero multiple is zero,
if its source has a simplex. -/
theorem zsmul_chainComplexMap_ne_zero {S T : SSet.{0}} (f : S ⟶ T) {k : ℕ} (σ : S _⦋k⦌) {n : ℤ}
    (hn : n ≠ 0) : n • SSet.chainComplexMap f (ModuleCat.of ℤ ℤ) ≠ 0 := by
  intro h
  refine zsmul_ιChainComplex_ne_zero (f.app _ σ) hn ?_
  rw [← SSet.ι_chainComplexMap_f, ← Preadditive.comp_zsmul, ← HomologicalComplex.zsmul_f_apply, h,
    HomologicalComplex.zero_f, Limits.comp_zero]

/-- A continuous map from a nonempty space induces a map of integral singular chains of which no
nonzero multiple is zero: a point of the source goes to a single point. -/
theorem zsmul_singularChainComplex_map_ne_zero {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) {n : ℤ}
    (hn : n ≠ 0) : n • (TopCat.singularChainComplex ℤ).map f ≠ 0 :=
  zsmul_chainComplexMap_ne_zero (TopCat.toSSet.map f)
    ((TopCat.toSSetObjEquiv X (op ⦋0⦌)).symm (ContinuousMap.const _ x)) hn

end SingularHomology
