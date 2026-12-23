/-
Marked ends from translations and a reflection.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.SmallVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph

/-!
# Marked ends of edge groups

A group whose even part is free abelian of rank two on `c` and `b` is a toral end when it is all
even.  When it has an odd involution that commutes with `c` and inverts `b` it is an annular end.

## Main results

* `LowDimensionalTopology.Chambers.exists_toralEnd`: the toral end.
* `LowDimensionalTopology.Chambers.exists_annularEnd`: the annular end.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

namespace LowDimensionalTopology.Chambers

variable {O : Type} [Group O] {χ : O →* Multiplicative (ZMod 2)} {K : Subgroup O} {b c : O}
  (hb : b ∈ K) (hc : c ∈ K) (hχb : χ b = 1) (hχc : χ c = 1) (hcb : Commute c b)
  (hind : ∀ k n : ℤ, c ^ k * b ^ n = 1 → k = 0 ∧ n = 0)
  (heven : ∀ g ∈ K, χ g = 1 → ∃ k n : ℤ, c ^ k * b ^ n = g)
include hb hc hχb hχc hcb hind heven

/-- **An even edge group is a toral end.** -/
theorem exists_toralEnd (hall : ∀ g ∈ K, χ g = 1) :
    ∃ m : MarkedEnd O, m.Injective ∧ m.range = K ∧ IsEvenEnd χ m := by
  let κ : TorusEnd →* O := MonoidHom.mk' (fun x => c ^ x.toAdd 0 * b ^ x.toAdd 1) fun x y => by
    show c ^ (x.toAdd 0 + y.toAdd 0) * b ^ (x.toAdd 1 + y.toAdd 1) =
      c ^ x.toAdd 0 * b ^ x.toAdd 1 * (c ^ y.toAdd 0 * b ^ y.toAdd 1)
    rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (c ^ y.toAdd 0),
      ← mul_assoc (b ^ x.toAdd 1), (hcb.zpow_zpow (y.toAdd 0) (x.toAdd 1)).eq]
  refine ⟨.inl κ, (injective_iff_map_eq_one κ).2 fun x hx => ?_, ?_, fun y => ?_⟩
  · obtain ⟨h0, h1⟩ := hind _ _ hx
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    fin_cases i
    exacts [h0, h1]
  · refine le_antisymm ?_ fun g hg => ?_
    · rintro _ ⟨x, rfl⟩
      exact K.mul_mem (K.zpow_mem hc _) (K.zpow_mem hb _)
    · obtain ⟨k, n, rfl⟩ := heven g hg (hall g hg)
      exact ⟨Multiplicative.ofAdd ![k, n], rfl⟩
  · show χ (c ^ y.toAdd 0 * b ^ y.toAdd 1) = 1
    rw [map_mul, map_zpow, map_zpow, hχb, hχc, one_zpow, one_zpow, mul_one]

/-- **An edge group with a reflection is an annular end.** -/
theorem exists_annularEnd {r : O} (hrK : r ∈ K) (hr : r * r = 1)
    (hχr : χ r = Multiplicative.ofAdd 1) (hrc : Commute r c) (hrb : r * b * r = b⁻¹) :
    ∃ m : MarkedEnd O, m.Injective ∧ m.range = K ∧ IsEvenEnd χ m := by
  have hrb' : r * b * (r * b) = 1 := by rw [← mul_assoc, hrb, inv_mul_cancel]
  let π := Fibred.dihedralLift r (r * b) hr hrb'
  have hab : r * (r * b) = b := by rw [← mul_assoc, hr, one_mul]
  have hπr : ∀ i : ℤ, π (DihedralGroup.r (i : ZMod 0)) = b ^ i := fun i => by
    rw [show π _ = (r * (r * b)) ^ i from Fibred.dihedralLift_r hr hrb' i, hab]
  have hπs : ∀ i : ℤ, π (sr (i : ZMod 0)) = r * b ^ i := fun i => by
    rw [show π _ = r * (r * (r * b)) ^ i from Fibred.dihedralLift_sr hr hrb' i, hab]
  let κ : AnnulusEnd →* O := MonoidHom.noncommCoprod (zpowersHom _ c) π fun k d => by
    rw [zpowersHom_apply]
    rcases d with (i | i) <;> refine Commute.zpow_left ?_ _
    · exact hπr i ▸ hcb.zpow_right _
    · exact hπs i ▸ hrc.symm.mul_right (hcb.zpow_right _)
  have hκr : ∀ k (i : ℤ), κ (k, DihedralGroup.r (i : ZMod 0)) = c ^ k.toAdd * b ^ i := fun k i => by
    show c ^ k.toAdd * π _ = _
    rw [hπr]
  have hκs : ∀ k (i : ℤ), κ (k, sr (i : ZMod 0)) = c ^ k.toAdd * (r * b ^ i) := fun k i => by
    show c ^ k.toAdd * π _ = _
    rw [hπs]
  have hodd : ∀ k (i : ℤ), χ (κ (k, sr (i : ZMod 0))) = Multiplicative.ofAdd 1 := fun k i => by
    rw [hκs, map_mul, map_mul, map_zpow, map_zpow, hχb, hχc, one_zpow, one_zpow, one_mul, mul_one,
      hχr]
  refine ⟨.inr κ, (injective_iff_map_eq_one κ).2 ?_, ?_, fun t => ?_, fun i => hodd _ i⟩
  · rintro ⟨k, (i | i)⟩ hx
    · obtain ⟨h0, h1⟩ := hind _ _ ((hκr k i).symm.trans hx)
      exact Prod.ext (Multiplicative.toAdd.injective h0) (congrArg DihedralGroup.r h1)
    · have h := (hodd k i).symm.trans ((congrArg χ hx).trans (map_one χ))
      exact absurd h (by decide)
  · refine le_antisymm ?_ fun g hg => ?_
    · rintro _ ⟨⟨k, (i | i)⟩, rfl⟩
      · exact (hκr k i).symm ▸ K.mul_mem (K.zpow_mem hc _) (K.zpow_mem hb _)
      · exact (hκs k i).symm ▸ K.mul_mem (K.zpow_mem hc _) (K.mul_mem hrK (K.zpow_mem hb _))
    · rcases (by decide : ∀ s : Multiplicative (ZMod 2), s = 1 ∨ s = Multiplicative.ofAdd 1) (χ g)
        with h | h
      · obtain ⟨k, n, rfl⟩ := heven g hg h
        exact ⟨(Multiplicative.ofAdd k, DihedralGroup.r (n : ZMod 0)), hκr _ n⟩
      · obtain ⟨k, n, hkn⟩ := heven (r * g) (K.mul_mem hrK hg) (by rw [map_mul, hχr, h]; decide)
        refine ⟨(Multiplicative.ofAdd k, sr (n : ZMod 0)), (hκs _ n).trans ?_⟩
        rw [toAdd_ofAdd, ← mul_assoc, ← (hrc.zpow_right k).eq, mul_assoc, hkn, ← mul_assoc, hr,
          one_mul]
  · show χ (κ (t, DihedralGroup.r ((0 : ℤ) : ZMod 0))) = 1
    rw [hκr, map_mul, map_zpow, map_zpow, hχb, hχc, one_zpow, one_zpow, mul_one]

end LowDimensionalTopology.Chambers
