import Canon.Lemmas.MainEquivalence.CasselmanShalika.CellLoops

/-!
# Translations of a coroot and the points of its root subgroup

The translation of a coroot conjugates the points of the root subgroup to ones with a zero of higher
order.  So a group of loops with all arcs and this translation has all points of the root subgroup.

## Main results

* `HopfAlgebra.CellDatum.tpow_conj_x`: translations of root points.
* `HopfAlgebra.CellDatum.x_mem_of_tpow_mem`: groups of loops with the points of a root subgroup.
-/

noncomputable section

universe u

open AlgebraicGeometry
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {R : Type u} [CommRing R]
  [Algebra k R]

/-- Translations conjugate the points of the root subgroups. -/
theorem tpow_conj_x (y : Y) (i : ι) (c : LaurentSeries R) :
    constantLoop k H (.of k R) (D.tpow (ofAdd y)) * D.x i c *
        (constantLoop k H (.of k R) (D.tpow (ofAdd y)))⁻¹ =
      D.x i (HahnSeries.single (D.P.root' i y) 1 * c) := by
  let t := ((mapCoeffAlgHom (Algebra.ofId k R) : LaurentSeries k →* LaurentSeries R)).comp
    (cocharacterPoint (D.P.toLinearMap.flip y) (LaurentSeries.unitT k))
  have h : t (ofAdd (D.P.root i)) = HahnSeries.single (D.P.root' i y) 1 := by
    change mapCoeffAlgHom (Algebra.ofId k R) (((LaurentSeries.unitT k) ^ D.P.root' i y :
      (LaurentSeries k)ˣ) : LaurentSeries k) = _
    rw [LaurentSeries.coe_unitT_zpow, mapCoeff_single, map_one]
  have e : constantLoop k H (.of k R) (D.tpow (ofAdd y)) = D.tor t := D.map_tor _ _
  rw [e, D.tor_x, h]

/-- **A group of loops with all arcs and the translation of a coroot has all points of the root
subgroup**: translations carry them to arcs. -/
theorem x_mem_of_tpow_mem {U : Subgroup (LoopGroup k H R)}
    (hU : (ArcGroup.toLoopGroup k H R).range ≤ U) {i : ι}
    (hi : constantLoop k H (.of k R) (D.tpow (ofAdd (D.P.coroot i))) ∈ U) (c : LaurentSeries R) :
    D.x i c ∈ U := by
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries R)) c
  replace hp : c * HahnSeries.ofPowerSeries ℤ R (PowerSeries.X ^ n) =
    HahnSeries.ofPowerSeries ℤ R p := hp
  let T : LoopGroup k H R := constantLoop k H (.of k R) (D.tpow (ofAdd (n • D.P.coroot i)))
  have hT : T ∈ U := by
    have h : T = constantLoop k H (.of k R) (D.tpow (ofAdd (D.P.coroot i))) ^ n :=
      (congrArg (constantLoop k H (.of k R)) ((congrArg D.tpow (ofAdd_nsmul n _)).trans
        (map_pow D.tpow _ n))).trans (map_pow ((loopGroupPresheaf k H).map _).hom _ n)
    exact h ▸ pow_mem hi n
  have h : T * D.x i c * T⁻¹ ∈ U := by
    rw [D.tpow_conj_x]
    refine hU ⟨D.x i (PowerSeries.X ^ n * p), (D.map_x _ _ _).trans (congrArg _ ?_)⟩
    change HahnSeries.ofPowerSeries ℤ R _ = _
    rw [map_nsmul, RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same, map_mul, ← hp,
      HahnSeries.ofPowerSeries_X_pow, mul_left_comm, HahnSeries.single_mul_single, one_mul,
      mul_comm, nsmul_eq_mul, mul_two]
  rwa [U.mul_mem_cancel_right (inv_mem hT), U.mul_mem_cancel_left hT] at h

end HopfAlgebra.CellDatum

end
