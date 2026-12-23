import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent
import Canon.Lemmas.MainEquivalence.Torsors.OppositeBase

/-!
# Coefficients of covectors at the simple roots

Let a linear form on the tangent vectors with poles kill the integral ones, and let it be a sum of
coordinates at positive roots in a frame that is moved by a unipotent loop and a translation.  Then
its coefficients at the simple roots have zeros at least of the orders given by the translation.

## Main results

* `HopfAlgebra.CellDatum.le_order_of_forall_integral`
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup)
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type*}
  [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y} {b b' : D.P.Base}

/-- **Differentials at simple roots have no poles** as sections of their lines. -/
theorem le_order_of_forall_integral (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    {θ : tangentSpace k H k⸨X⸩ →+ k} (hθ : ∀ v : tangentSpace k H k⟦X⟧, θ (integral v) = 0)
    {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b') {y : Y} {f : ι → k⸨X⸩}
    (hf : ∀ i, ¬ b.IsPos i → f i = 0)
    (h : ∀ (c : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩), θ (tangentAdjoint (u * D.tpow (ofAdd y))
      (bigCellTangent D.isRootHom (c, a))) = ∑ i, (a i * f i).coeff (-1))
    {i : ι} (hi : i ∈ b.support) (hfi : f i ≠ 0) :
    D.P.toLinearMap (D.P.root i) y ≤ (f i).order := by
  classical
  by_contra! hlt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, D.P.toLinearMap (D.P.root i) y = (f i).order + 1 + m :=
    ⟨(D.P.toLinearMap (D.P.root i) y - (f i).order - 1).toNat, by omega⟩
  obtain ⟨v, hv, h₁⟩ := D.exists_tangentAdjoint_rootTangent (inv_mem hu)
    (by rw [RootPairing.Base.height_eq_neg hb', b.height_one_of_mem_support hi])
      (HahnSeries.single (m : ℤ) 1)
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  rw [D.bigCellTangent_mem_borelTangent_iff] at hv
  let s : ι → k⸨X⸩ := Pi.single i (HahnSeries.single (m : ℤ) 1) + a
  let s' (j : ι) : k⸨X⸩ := HahnSeries.single (-D.P.toLinearMap (D.P.root j) y) 1 * s j
  have hs : bigCellTangent D.isRootHom (c, s) = tangentAdjoint u⁻¹
      (integral ((PowerSeries.X ^ m : k⟦X⟧) • (D.isRootHom i).rootTangent k⟦X⟧)) := by
    have h₂ : integral ((PowerSeries.X ^ m : k⟦X⟧) • (D.isRootHom i).rootTangent k⟦X⟧) =
        (HahnSeries.single (m : ℤ) 1 : k⸨X⸩) • (D.isRootHom i).rootTangent k⸨X⸩ := by
      rw [integral, tangentBaseChange_smul, (D.isRootHom i).tangentBaseChange_rootTangent]
      congr 1
      exact HahnSeries.ofPowerSeries_X_pow m
    rw [h₂, h₁, bigCellTangent_apply, bigCellTangent_apply]
    simp only [s, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      fun h => (h (Finset.mem_univ _)).elim, Pi.single_eq_same, add_left_comm]
  have hs' : tangentAdjoint (D.tpow (ofAdd y)) (bigCellTangent D.isRootHom (c, s')) =
      bigCellTangent D.isRootHom (c, s) := by
    refine (tangentAdjoint_torusPoint_bigCellTangent _ _ _ _).trans ?_
    congr 2
    funext j
    refine (congrArg (· * s' j) (LaurentSeries.coe_unitT_zpow _)).trans ?_
    rw [← mul_assoc, HahnSeries.single_mul_single]
    simp
  have h₃ := h c s'
  rw [tangentAdjoint_mul, LinearMap.comp_apply, hs', hs, ← LinearMap.comp_apply,
    ← tangentAdjoint_mul, mul_inv_cancel, tangentAdjoint_one, LinearMap.id_apply, hθ,
    Finset.sum_eq_single i] at h₃
  · have hp : b.IsPos i := RootPairing.Base.isPos_of_mem_support hi
    have h₄ : s' i = HahnSeries.single (-1 - (f i).order) 1 := by
      simp only [s', s, Pi.add_apply, Pi.single_eq_same, hv i (by rwa [hb', not_not]), add_zero,
        HahnSeries.single_mul_single, mul_one]
      congr 2
      rw [hm]
      ring
    rw [h₄, HahnSeries.coeff_single_mul, one_mul, sub_sub_cancel] at h₃
    exact hfi (HahnSeries.coeff_order_eq_zero.1 h₃.symm)
  · intro j _ hj
    by_cases hp : b.IsPos j
    · have : s' j = 0 := by
          simp [s', s, hj, hv j (by rwa [hb', not_not])]
      rw [this, zero_mul, HahnSeries.coeff_zero]
    · rw [hf j hp, mul_zero, HahnSeries.coeff_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end HopfAlgebra.CellDatum
