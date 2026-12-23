/-
Points of an orbifold with the least number of automorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle

/-!
# Points with the least number of automorphisms

Near a point where the number of automorphisms is the least in an open set, it is constant, and the
chart of the orbifold at this point is injective.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_eventually_weight_eq`
-/

open Set Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- **Points with the least number of automorphisms** in an open set: near them the number is
constant, and the chart is injective. -/
theorem IsOrbifoldAtlas.exists_eventually_weight_eq {d : ℕ} {X : Type} [TopologicalSpace X]
    {weight : X → ℕ} {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, (∀ᶠ y in 𝓝 x, weight y = weight x) ∧
      ∃ V ∈ 𝓝 (chart x).centre, InjOn (chart x).map V := by
  obtain ⟨x, hx, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ U) weight hne
  let c := chart x
  have hc : c.map c.centre = x := h.apply_zero x
  have hV : c.map ⁻¹' U ∈ 𝓝 c.centre := (hU.preimage c.map.continuous).mem_nhds
    (show c.map c.centre ∈ U from hc.symm ▸ hx)
  -- all elements of the group fix the points over the set
  have key : ∀ v ∈ c.map ⁻¹' U, MulAction.stabilizer c.G v = ⊤ ∧ weight (c.map v) = weight x := by
    intro v hv
    have h1 : weight (c.map v) = Nat.card (MulAction.stabilizer c.G v) :=
      (h.weight_eq x v v.2).trans (Nat.card_congr (Equiv.subtypeEquivRight fun γ =>
        (Subtype.ext_iff (a1 := γ • v) (a2 := v)).symm))
    have h2 : weight (c.map v) ≤ weight x := by
      rw [h1, ← h.natCard_group x]
      exact Subgroup.card_le_card_group _
    have h3 := hmin hv h2
    refine ⟨Subgroup.eq_top_of_le_card _ ?_, h2.antisymm h3⟩
    rw [← h1, h.natCard_group x]
    exact h3
  refine ⟨x, hx, ?_, _, hV, fun v hv w hw hvw => ?_⟩
  · have h4 := c.isOpenMap_map.image_mem_nhds hV
    rw [hc] at h4
    refine Filter.mem_of_superset h4 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (key v hv).2
  · obtain ⟨γ, hγ⟩ := (c.map_eq_iff v w).1 hvw
    rw [← hγ]
    exact (MulAction.mem_stabilizer_iff.1 ((key v hv).1 ▸ Subgroup.mem_top γ)).symm

end StableMappingClass.Moduli
