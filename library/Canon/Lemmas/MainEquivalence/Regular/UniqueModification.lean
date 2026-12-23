import Canon.Lemmas.MainEquivalence.Nilpotency.OpenCell
import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent

/-!
# Modifications that keep a regular nilpotent Higgs field

A Higgs field on the disc that is regular nilpotent everywhere gives a linear form on tangent
vectors with poles that kills a Borel subalgebra and whose values on the root vectors of the
negative simple roots are residues against units.  A modification on which it stays regular lies in
the semi-infinite orbit of an antidominant coweight, and among the modifications bounded by a
coweight only one has the largest zeros.

## Main results

* `HopfAlgebra.CellDatum.isDominantCoweight_of_forall`: the coweight of the zeros is dominant.
* `HopfAlgebra.WeightRep.exists_isDominantCoweight_of_forall`: bounded modifications.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  [Fintype ι] {θ : tangentSpace k H k⸨X⸩ →+ k}
  (hB : ∀ v ∈ D.borelTangent b k⸨X⸩, θ v = 0) {q : ι → k⟦X⟧ˣ}
  (hθ : ∀ j, b.height j = -1 → ∀ a : k⸨X⸩, θ (a • (D.isRootHom j).rootTangent k⸨X⸩) =
    (a * HahnSeries.ofPowerSeries ℤ k (q j)).coeff (-1))

include hB hθ

/-- The zeros of a regular nilpotent Higgs field on a modification. -/
theorem CellDatum.isDominantCoweight_of_forall {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b)
    {y : Y} {c : ArcGroup k H k}
    (h : ∀ v, θ (tangentAdjoint (u * D.tpow (ofAdd (-y)) * ArcGroup.toLoopGroup k H k c)
      (integral v)) = 0) : b.IsDominantCoweight y := by
  let := D.P.indexNeg
  intro i hi
  by_contra! hlt
  have hj : b.height (-i) = -1 := by
    rw [b.height_reflectionPerm_self, b.height_one_of_mem_support hi]
  have hroot : D.P.root (-i) = -D.P.root i := by
    rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, D.P.root' i y = -(m + 1 : ℤ) := ⟨(-1 - D.P.root' i y).toNat, by omega⟩
  let a : k⟦X⟧ := PowerSeries.X ^ m * (q (-i))⁻¹.val
  have h1 := h (tangentAdjoint c⁻¹ (a • (D.isRootHom (-i)).rootTangent k⟦X⟧))
  have h2 : tangentAdjoint (D.tpow (ofAdd (-y))) ((D.isRootHom (-i)).rootTangent k⸨X⸩) =
      (HahnSeries.single (-(m + 1 : ℤ)) 1 : k⸨X⸩) • (D.isRootHom (-i)).rootTangent k⸨X⸩ := by
    refine ((D.isRootHom (-i)).tangentAdjoint_torusPoint_rootTangent _).trans ?_
    have h3 : D.P.toLinearMap (D.P.root (-i)) (-y) = -(m + 1 : ℤ) := by
      rw [hroot, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      exact hm
    rw [← h3, ← LaurentSeries.coe_unitT_zpow]
    rfl
  have h4 : tangentAdjoint (ArcGroup.toLoopGroup k H k c)
      (integral (tangentAdjoint c⁻¹ (a • (D.isRootHom (-i)).rootTangent k⟦X⟧))) =
        (HahnSeries.ofPowerSeries ℤ k a : k⸨X⸩) • (D.isRootHom (-i)).rootTangent k⸨X⸩ := by
    have h3 : integral (tangentAdjoint c⁻¹ (a • (D.isRootHom (-i)).rootTangent k⟦X⟧)) =
        tangentAdjoint (ArcGroup.toLoopGroup k H k c)⁻¹
          ((HahnSeries.ofPowerSeries ℤ k a : k⸨X⸩) • (D.isRootHom (-i)).rootTangent k⸨X⸩) := by
      rw [integral, tangentMap_tangentAdjoint, map_inv, tangentBaseChange_smul,
        (D.isRootHom (-i)).tangentBaseChange_rootTangent]
      rfl
    rw [h3, ← LinearMap.comp_apply, ← tangentAdjoint_mul, mul_inv_cancel, tangentAdjoint_one,
      LinearMap.id_apply]
  rw [tangentAdjoint_mul, tangentAdjoint_mul, LinearMap.comp_apply, LinearMap.comp_apply, h4,
    map_smul, h2, smul_smul] at h1
  obtain ⟨v, hv, h5⟩ := D.exists_tangentAdjoint_rootTangent hu hj
    (HahnSeries.ofPowerSeries ℤ k a * HahnSeries.single (-(m + 1 : ℤ)) 1)
  have h6 : HahnSeries.ofPowerSeries ℤ k a * HahnSeries.single (-(m + 1 : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ k (q (-i)) = HahnSeries.single (-1) 1 := by
    rw [mul_right_comm, ← map_mul, mul_assoc, Units.inv_mul, mul_one,
      HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single, mul_one,
      show (m : ℤ) + -(m + 1) = -1 by ring]
  rw [h5, map_add, hB v hv, add_zero, hθ _ hj, h6, HahnSeries.coeff_single_same] at h1
  exact one_ne_zero h1

/-- **Bounded modifications of a regular nilpotent Higgs field.** A modification, bounded by `μ`, on
which the field stays regular has zeros at most `μ`, and only one has the zeros `μ`. -/
theorem WeightRep.exists_isDominantCoweight_of_forall {n : ℕ} [NeZero n] (V : WeightRep D.torus n)
    [IsAlgClosed k] [NeZero (2 : k)] [D.P.IsReduced] [Module.Finite ℤ X]
    (hsurj : Function.Surjective D.torus) {μ : Y} (hμ : b.IsDominantCoweight μ)
    {g : LoopGroup k H k} (hg : g⁻¹ ∈ D.schubertUnion b μ)
    (h : ∀ v, θ (tangentAdjoint g (integral v)) = 0) :
    ∃ ν : Y, b.IsDominantCoweight ν ∧ μ - ν ∈ b.corootCone ∧ g ∈ D.semiOrbit b (-ν) ∧
      (ν = μ → D.tpow (ofAdd μ) * g ∈ (ArcGroup.toLoopGroup k H k).range) := by
  obtain ⟨u, hu, y, c, rfl⟩ := D.exists_loopUnipotent_mul b g
  obtain ⟨ν, rfl⟩ : ∃ ν, y = -ν := ⟨-y, (neg_neg y).symm⟩
  have hν := CellDatum.isDominantCoweight_of_forall hB hθ hu h
  have hw := D.tpow_loopUnipotent b (ofAdd ν) (inv_mem hu)
  have hmem := D.mul_mem_schubertUnion b ⟨c, rfl⟩ hg
  rw [show ArcGroup.toLoopGroup k H k c *
    (u * D.tpow (ofAdd (-ν)) * ArcGroup.toLoopGroup k H k c)⁻¹ =
      D.tpow (ofAdd ν) * u⁻¹ * (D.tpow (ofAdd ν))⁻¹ * D.tpow (ofAdd ν) by
    rw [ofAdd_neg, map_inv]
    group] at hmem
  refine ⟨ν, hν, ?_, ⟨u, hu, _, ⟨c, rfl⟩, rfl⟩, ?_⟩
  · obtain ⟨ν', hν', hle, hcell⟩ := V.tpow_mem_schubertUnion b hsurj hμ
      ⟨_, hw, 1, one_mem _, (mul_one _).symm⟩ hmem
    rwa [D.arcCell_unique b hsurj hν hν' (D.tpow_mem_arcCell ν) hcell]
  · rintro rfl
    have h1 := D.unipotentGE_zero_le_range b
      (V.mem_unipotentGE_zero_of_mul_tpow_mem b hsurj hμ hw hmem)
    have h2 := mul_mem (inv_mem h1) (MonoidHom.mem_range.2 ⟨c, rfl⟩)
    rwa [show (D.tpow (ofAdd ν) * u⁻¹ * (D.tpow (ofAdd ν))⁻¹)⁻¹ * ArcGroup.toLoopGroup k H k c =
      D.tpow (ofAdd ν) * (u * D.tpow (ofAdd (-ν)) * ArcGroup.toLoopGroup k H k c) by
      rw [ofAdd_neg, map_inv]
      group] at h2

end HopfAlgebra
