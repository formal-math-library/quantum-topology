/-
A flat connection of the lens space `L(4, 1)` with the value `π²`.
-/
import Canon.Lemmas.Ptolemy.LensSpace
import Canon.Lemmas.Ptolemy.RegulatorValue

/-!
# A representation of the lens space `L(4, 1)`

The point of the Ptolemy variety of the lens space with the cross-ratios `-1` is the coordinates of
a decorated representation in `SL(2, ℂ)`. By its regulator the flat connections of the
representation have the Cheeger–Chern–Simons value `π²`, for the orientation that makes the four
tetrahedra positive.

## Main results

* `Ptolemy.LensSpace.exists_isFlatConnectionValue_pi_sq`.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace Ptolemy.LensSpace

/-- The lens space has a representation with the value `π²`. -/
theorem exists_isFlatConnectionValue_pi_sq :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) Space) (x₀ : Space)
      (ρ : FundamentalGroup Space x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ),
      Gauge.IsFlatConnectionValue o ρ (QuotientAddGroup.mk ((π : ℂ) ^ 2)) := by
  obtain ⟨o, ho⟩ := exists_hasCollapseSigns_one
  obtain ⟨x₀⟩ : Nonempty Space := inferInstance
  have hcone : BoundaryCollapse.conePoints Space ⊆ triangulation '' gluing.idealVertices := by
    rw [SixteenCell.conePoints_eq_empty]
    exact Set.empty_subset _
  have hℓ : IsLogarithm gluing (fun t p => Complex.exp (logarithm (n := 2) t p)) logarithm :=
    ⟨fun _ _ => rfl, logarithm_glue⟩
  obtain ⟨d, -, -, hco⟩ := gluing.exists_isUnipotentOn_hasCoordinates triangulation hcone
    (y₀ := x₀) isOrdered (exp_logarithm_mem 2)
  have h := isFlatConnectionValue_regulatorHom gluing o isOrdered triangulation hcone 1
    ((hasSigns_complementMap_iff_hasCollapseSigns hcone).2 ⟨isOrdered, ho⟩) le_rfl
    (exp_logarithm_mem 2) hℓ d hco
  have hcard : Fintype.card (SubsimplexIndex 2) = 1 := by decide +kernel
  have hsum : ∀ α : SubsimplexIndex 2, ∑ t, ExtendedBloch.regulatorHom
      (ExtendedBloch.PreBlochGroup.mk (Finsupp.single
        (flattening gluing (exp_logarithm_mem 2) hℓ t α) 1)) = QuotientAddGroup.mk ((π : ℂ) ^ 2) :=
    fun α => sum_regulatorHom_single fun t =>
      Prod.ext (logarithm_point t α).1 (logarithm_point t α).2
  simp only [Pi.one_apply, one_zsmul, simplexElement, map_sum] at h
  rw [Finset.sum_comm, Finset.sum_congr rfl fun α _ => hsum α, Finset.sum_const, Finset.card_univ,
    hcard, one_nsmul] at h
  exact ⟨o, x₀, d.rep, h⟩

end Ptolemy.LensSpace

end
