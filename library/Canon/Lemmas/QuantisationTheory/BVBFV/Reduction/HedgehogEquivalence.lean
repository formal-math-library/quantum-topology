/-
The order on the spaces of residual fields is that of hedgehog fibrations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BoundaryRanks
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ChainSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.IsomorphicBase
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.PairCount
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.PairExchange
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.PairSubspace
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# The order on the spaces of residual fields

A space of residual fields is a smaller one than another exactly if it is the base of a hedgehog
fibration over which the free state goes to the free state, for some gauge fixing of any form.  The
fibration takes `A`-fields to `A`-fields and `B`-fields to `B`-fields; without this condition its
base is isomorphic to a smaller space.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_iff_isHedgehog`: the order on the spaces
* `QuantisationTheory.BVBFV.exists_isHedgehog_iff_exists_equiv`: the order up to isomorphism

This file contains lemmas only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

/-- **The order on the spaces of residual fields is that of hedgehog fibrations.**  The space `W'`
lies inside `W` as a smaller space of residual fields if and only if there are

* a hedgehog fibration `π` of the residual fields of `W` over those of `W'`, `A`-fields over
  `A`-fields and `B`-fields over `B`-fields, with the section `M` orthogonal to the fibres,
* and a Lagrangian subspace `L` of the fibre for which the BV pushforward takes the free state of
  `W` to that of `W'`.

Neither the section nor `L` need treat the components alike, and `L` need not be a sum of a space of
`A`-fields and one of `B`-fields.  If the section is given by a reduction, the factor `κ` of the
integral is the quotient of the torsion half-densities of the two spaces
(`Supplements.ResidualTorsion.isTorsionFactor_mul`).

The condition on the two kinds of fields is needed
(`exists_isHedgehog_and_not_isResidualReduction`).  Without it `W'` is isomorphic to a smaller space
(`exists_isHedgehog_iff_exists_equiv`). -/
theorem exists_isResidualReduction_iff_isHedgehog [Nonempty ι] :
    (∃ M, IsResidualReduction W W' M) ↔
      ∃ (π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g)
        (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
        (κ : LaurentSeries ℂ),
        IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
        (∀ g v k, (∀ i r, v.1 (k, i, r) = 0) → ∀ i t, (π g v).1 (k, i, t) = 0) ∧
        (∀ g x, ∃ v, v.1 = x.1 ᵥ* Matrix.of M ∧ π g v = x ∧
          ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
        IsFibreIntegral n P.aPart W.deg W'.deg M L
          (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
          (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨Ψ, κ, L, h⟩ := exists_isFibreIntegral_exp (ι := ι) hM
    obtain rfl := eq_exp_of_isFibreIntegral_exp hM h
    refine ⟨fibration hM.1, componentMatrix ι M, L, κ, isHedgehog_fibration hM,
      fun g v k hv i t => ?_, fun g x => ⟨zeroSection hM.1 g x, rfl, ?_, fun h u hu => ?_⟩, h⟩
    · exact (mulVec_reductionMatrix_apply v.1 k i t).trans
        (Finset.sum_eq_zero fun r _ => by rw [hv, mul_zero])
    · exact apply_adjoint isOddSymplectic_residualForm (b := residualForm W ι)
        (Φ := zeroSection hM.1) (fun _ _ x y => (coordinatePairing_vecMul hM x.1 y.1).1)
        (fun _ _ => residualForm_zeroSection hM.1) g x
    · rw [residualForm_zeroSection, hu, map_zero]
  · rintro ⟨π, M, L, κ, hπ, hk, hs, hL⟩
    obtain ⟨Φ, hΦ, hd⟩ := exists_chainMap_of_isHedgehog hπ hs hL
    exact exists_isResidualReduction_iff_boundaryRank_le.2
      (boundaryRank_le_of_chainMap hΦ hd fun g v hv => hk g v true hv)

/-- **The order on the spaces of residual fields up to isomorphism.**  A space `W'` is the base of a
hedgehog fibration of `W` over which the free state goes to the free state if and only if `W` has a
smaller space `W''` of residual fields that is isomorphic to `W'` as an odd symplectic space with
its action.

The isomorphism may exchange `A`-fields and `B`-fields: a form of degree `0` with its differential
has the same residual fields as a form of degree `2` with its differential. -/
theorem exists_isHedgehog_iff_exists_equiv [Nonempty ι] :
    (∃ (π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g)
        (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
        (κ : LaurentSeries ℂ),
        IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
        (∀ g x, ∃ v, v.1 = x.1 ᵥ* Matrix.of M ∧ π g v = x ∧
          ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
        IsFibreIntegral n P.aPart W.deg W'.deg M L
          (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
          (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ) ↔
      ∃ (W'' : ResidualSpace P) (M : Bool → W''.Res → W.Res → ℝ)
        (φ : ∀ g, residualPart W'' ι g ≃ₗ[ℝ] residualPart W' ι g), IsResidualReduction W W'' M ∧
        (∀ g h x y, residualForm W' ι g h (φ g x) (φ h y) = residualForm W'' ι g h x y) ∧
        ∀ g h (x : residualPart W'' ι g) (y : residualPart W'' ι h),
          actionValue W' (φ g x).1 (φ h y).1 = actionValue W'' x.1 y.1 := by
  refine ⟨?_, fun ⟨W'', M, φ, hM, hφ, hS⟩ => exists_isHedgehog_of_equiv hM φ hφ hS⟩
  rintro ⟨π, M, L, κ, hπ, hs, hL⟩
  obtain ⟨Φ, hΦ, hd⟩ := exists_chainMap_of_isHedgehog hπ hs hL
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨N, hN⟩ := exists_isResidualReduction_ofBases (W := W) c
  obtain ⟨N', hN'⟩ := exists_isResidualReduction_ofBases (W := W') c
  obtain ⟨S⟩ := exists_splitting hN
  obtain ⟨S'⟩ := exists_splitting hN'
  obtain ⟨j, hj⟩ := exists_embedding_of_chainMap hN hN' (fun _ _ => rfl) S S' Φ
    (fun g => Function.LeftInverse.injective (hΦ g)) hd
  obtain ⟨W'', M'', N'', S'', e, hM'', hN'', he⟩ := exists_isResidualReduction_of_pairs hN S j
  obtain ⟨φ, hφ, hS⟩ := exists_equiv_of_pairs (ι := ι) hN'' hN' S'' S' e fun u => by
    rw [he, add_comm, eq_comm (b := S.degree _)]
    exact hj (e u)
  exact ⟨W'', M'', φ, hM'', hφ, hS⟩

end QuantisationTheory.BVBFV
