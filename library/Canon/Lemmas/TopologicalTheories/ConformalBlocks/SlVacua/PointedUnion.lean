/-
The vacua of a pointed curve on a disjoint union of marked surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Union

/-!
# Vacua of pointed curves on disjoint unions

The vacua of a pointed curve made of curves on two marked surfaces are the tensor product of
theirs, the value on a tensor made of two being the product of the values.

## Main results

* `FarTopology.ConformalBlocks.exists_vacua_equiv_union`: vacua of a union.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

open BordismB CFT LieAlgebra QuantumGroup

/-- The points of a curve on a disjoint union, from those of the two curves. -/
theorem exists_pointIndex_union_equiv (S T : MarkedSurface) (m₁ m₂ : ℕ) :
    ∃ u : PointIndex S m₁ ⊕ PointIndex T m₂ ≃ PointIndex (S.union T) (m₁ + m₂),
      (∀ p, u (.inl (.inl p)) = .inl (MarkedSurface.sumInl S T p)) ∧
        (∀ p, u (.inr (.inl p)) = .inl (MarkedSurface.sumInr S T p)) ∧
        (∀ k, u (.inl (.inr k)) = .inr (Fin.castAdd m₂ k)) ∧
        ∀ k, u (.inr (.inr k)) = .inr (Fin.natAdd m₁ k) := by
  have hb : Bijective (Sum.elim (MarkedSurface.sumInl S T) (MarkedSurface.sumInr S T)) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
      · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
      · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
    · rintro ⟨x | y, h⟩
      · exact ⟨.inl ⟨x, Finset.inl_mem_disjSum.1 h⟩, rfl⟩
      · exact ⟨.inr ⟨y, Finset.inr_mem_disjSum.1 h⟩, rfl⟩
  exact ⟨(Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.ofBijective _ hb).sumCongr finSumFinEquiv),
    fun p => rfl, fun p => rfl, fun k => rfl, fun k => rfl⟩

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S T : MarkedSurface} {m₁ m₂ : ℕ}

/-- **Vacua of a union.**  The vacua of a curve made of two are the tensor product of the vacua
of the two, by multiplying values. -/
theorem exists_vacua_equiv_union {c₁ : PointedCurve S m₁} {c₂ : PointedCurve T m₂}
    {c : PointedCurve (S.union T) (m₁ + m₂)} (h : PointedCurve.IsUnion c₁ c₂ c)
    (l₁ : S.points → Weight N K) (l₂ : T.points → Weight N K)
    (l : (S.union T).points → Weight N K) (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
    (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p) :
    ∃ e : vacua hN c₁ l₁ ⊗[ℂ] vacua hN c₂ l₂ ≃ₗ[ℂ] vacua hN c l,
      ∀ φ ψ (u₁ : ∀ i, slModule hN (pointWeight hN l₁ i))
        (u₂ : ∀ i, slModule hN (pointWeight hN l₂ i)) (v : ∀ i, slModule hN (pointWeight hN l i)),
        (∀ p, HEq (v (.inl (MarkedSurface.sumInl S T p))) (u₁ (.inl p))) →
          (∀ p, HEq (v (.inl (MarkedSurface.sumInr S T p))) (u₂ (.inl p))) →
          (∀ k, v (.inr (Fin.castAdd m₂ k)) = u₁ (.inr k)) →
          (∀ k, v (.inr (Fin.natAdd m₁ k)) = u₂ (.inr k)) →
            (e (φ ⊗ₜ ψ)).1 (PiTensorProduct.tprod ℂ v) =
              φ.1 (PiTensorProduct.tprod ℂ u₁) * ψ.1 (PiTensorProduct.tprod ℂ u₂) := by
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := exists_pointIndex_union_equiv S T m₁ m₂
  obtain ⟨hd₁, hd₂, hp₁, hp₂, hc₁, hc₂⟩ := h
  unfold vacua
  let := Classical.decEq (PointIndex S m₁)
  let := Classical.decEq (PointIndex T m₂)
  let := Classical.decEq (PointIndex (S.union T) (m₁ + m₂))
  let g₁ : c₁.complexStructure.Curve → c.complexStructure.Curve := fun y => Sum.inl y
  let g₂ : c₂.complexStructure.Curve → c.complexStructure.Curve := fun y => Sum.inr y
  have hpt₁ : ∀ i, g₁ (c₁.insertion.point i) = c.insertion.point (u (.inl i)) := by
    rintro (p | k)
    · rw [hu₁]
      exact (congrArg Sum.inl (c₁.point_inl p)).trans (c.point_inl
          (MarkedSurface.sumInl S T p)).symm
    · rw [hu₃]
      exact (hp₁ k).symm
  have hpt₂ : ∀ i, g₂ (c₂.insertion.point i) = c.insertion.point (u (.inr i)) := by
    rintro (p | k)
    · rw [hu₂]
      exact (congrArg Sum.inr (c₂.point_inl p)).trans (c.point_inl
          (MarkedSurface.sumInr S T p)).symm
    · rw [hu₄]
      exact (hp₂ k).symm
  have hco₁ : ∀ i, (fun y => c.insertion.coord (u (.inl i)) (g₁ y)) =ᶠ[𝓝 (c₁.insertion.point i)]
      c₁.insertion.coord i := by
    rintro (p | k)
    · rw [hu₁]; exact hc₁ (.inl p)
    · rw [hu₃]; exact hc₁ (.inr k)
  have hco₂ : ∀ i, (fun y => c.insertion.coord (u (.inr i)) (g₂ y)) =ᶠ[𝓝 (c₂.insertion.point i)]
      c₂.insertion.coord i := by
    rintro (p | k)
    · rw [hu₂]; exact hc₂ (.inl p)
    · rw [hu₄]; exact hc₂ (.inr k)
  have hw₁ : pointWeight hN l₁ = fun i => pointWeight hN l (u (.inl i)) := by
    funext i
    rcases i with p | k
    · rw [hu₁]; exact (hl₁ p).symm
    · rw [hu₃]; rfl
  have hw₂ : pointWeight hN l₂ = fun i => pointWeight hN l (u (.inr i)) := by
    funext i
    rcases i with p | k
    · rw [hu₂]; exact (hl₂ p).symm
    · rw [hu₄]; rfl
  obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_union hN c.insertion c₁.insertion c₂.insertion u
    (g₁ := g₁) (g₂ := g₂) hd₁ hd₂ Sum.inl_injective Sum.inr_injective isCompl_range_inl_range_inr
    hpt₁ hpt₂ hco₁ hco₂ (pointWeight hN l) (pointWeight hN l₁) (pointWeight hN l₂) hw₁ hw₂
  refine ⟨e, fun φ ψ u₁ u₂ v a₁ a₂ a₃ a₄ => he φ ψ u₁ u₂ v ?_ ?_⟩
  · rintro (p | k)
    · rw [hu₁]; exact a₁ p
    · rw [hu₃]; exact heq_of_eq (a₃ k)
  · rintro (p | k)
    · rw [hu₂]; exact a₂ p
    · rw [hu₄]; exact heq_of_eq (a₄ k)

end FarTopology.ConformalBlocks

end
