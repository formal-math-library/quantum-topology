import Canon.Lemmas.MainEquivalence.Regular.UniqueModification

/-!
# Removing the zeros of a regular nilpotent Higgs field at a point

Let a Higgs field on the disc be regular nilpotent everywhere and let a set of modifications on
which it stays regular contain, with each of them, the split one with the same zeros.  If the
trivial modification does not belong to the set, nor one with smaller zeros than `μ`, then the split
modification with zeros `μ` is the only one of the set that is bounded by `μ`.

## Main results

* `HopfAlgebra.WeightRep.one_mem_or_exists_tpow_mem`: one step in removing the zeros.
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

/-- **Removing zeros at a point.** Let `Z` be a set of modifications on which a regular nilpotent
Higgs field stays regular, stable under passage to the split modification with the same zeros. If
it contains the trivial modification as soon as it has only one member bounded by `μ`, then it
contains it or a split modification with smaller zeros. -/
theorem WeightRep.one_mem_or_exists_tpow_mem (hB : ∀ v ∈ D.borelTangent b k⸨X⸩, θ v = 0)
    {q : ι → k⟦X⟧ˣ} (hθ : ∀ j, b.height j = -1 → ∀ a : k⸨X⸩,
      θ (a • (D.isRootHom j).rootTangent k⸨X⸩) =
        (a * HahnSeries.ofPowerSeries ℤ k (q j)).coeff (-1))
    {n : ℕ} [NeZero n] (V : WeightRep D.torus n) [IsAlgClosed k] [NeZero (2 : k)] [D.P.IsReduced]
    [Module.Finite ℤ X] (hsurj : Function.Surjective D.torus) {Z : Set (LoopGroup k H k)}
    (hreg : ∀ g ∈ Z, ∀ v, θ (tangentAdjoint g (integral v)) = 0)
    (hsplit : ∀ g ∈ Z, ∀ y, g ∈ D.semiOrbit b y → D.tpow (ofAdd y) ∈ Z) {μ : Y}
    (hμ : b.IsDominantCoweight μ)
    (hH : (∀ g ∈ Z, g⁻¹ ∈ D.schubertUnion b μ →
      D.tpow (ofAdd μ) * g ∈ (ArcGroup.toLoopGroup k H k).range) → 1 ∈ Z) :
    1 ∈ Z ∨ ∃ ν, b.IsDominantCoweight ν ∧ μ - ν ∈ b.corootCone ∧ ν ≠ μ ∧
      D.tpow (ofAdd (-ν)) ∈ Z := by
  refine or_iff_not_imp_right.2 fun h => hH fun g hg hgμ => ?_
  obtain ⟨ν, hν, hle, hgν, hr⟩ :=
    V.exists_isDominantCoweight_of_forall hB hθ hsurj hμ hgμ (hreg g hg)
  exact hr (by_contra fun hne => h ⟨ν, hν, hle, hne, hsplit g hg _ hgν⟩)

end HopfAlgebra
