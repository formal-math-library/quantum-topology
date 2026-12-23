import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Scalar
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve

/-!
# Residues off the first chart determine a differential

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.eq_zero_of_finsum_placeResidue`
-/

noncomputable section

universe u

open AlgebraicSet CurveField KaehlerDifferential TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

variable {k F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [IsCurveField k F] {C : TwoChartCurve k} [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **Residues off the first chart determine a differential**: if all multiples by functions on the
overlap have the sum of residues zero, the differential is zero. -/
theorem eq_zero_of_finsum_placeResidue (hψ : IsFunctionField ψ) {ω : Ω[F⁄k]}
    (h : ∀ a, ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring), placeResidue y (ψ a • ω) = 0) :
    ω = 0 := by
  classical
  by_contra hω
  obtain ⟨y₀, hy₀⟩ := exists_notMem_ring hψ.transcendental
  refine hω (eq_zero_of_forall_placeResidue y₀ fun f ↦ ?_)
  choose n hn using fun y : Place k F ↦ exists_smul_mem_regularForms_iff y hω
  let S := (finite_setOf_notMem (k := k) (ψ (C.coord k))).toFinset
  have hS (y) : y ∈ S ↔ ψ (C.coord k) ∉ y.ring := Set.Finite.mem_toFinset _
  obtain ⟨N, hN⟩ := (S.image n).exists_le
  obtain ⟨g, hg, hg'⟩ := exists_strong_approximation_ord (t := (ψ (C.coord k))⁻¹)
    (fun ha ↦ hψ.transcendental (inv_inv (ψ (C.coord k) : F) ▸ ha.inv)) S
    (fun y hy ↦ (y.ring.mem_or_inv_mem _).resolve_left ((hS y).1 hy))
    (fun y ↦ if y = y₀ then f else 0) N.toNat
  obtain ⟨a, rfl⟩ := (hψ.mem_range_iff g).2 fun y hy hy' ↦ hg' y hy' fun h ↦ (hS y).1 h hy
  have key (y) (hy : y ∈ S) : placeResidue y (ψ a • ω) =
      placeResidue y ((if y = y₀ then f else 0) • ω) := by
    rw [← sub_eq_zero, ← map_sub, ← sub_smul]
    refine placeResidue_eq_zero ((hn y _).2 (mem_ordGE.2 ((hg y hy).imp id fun h ↦ ?_)))
    exact ((hN _ (Finset.mem_image_of_mem n hy)).trans (Int.self_le_toNat N)).trans h
  have h' := h a
  rw [finsum_eq_single _ y₀ fun y hy ↦ ?_, finsum_eq_if, if_pos hy₀, key _ ((hS _).2 hy₀),
    if_pos rfl] at h'
  · exact h'
  · rw [finsum_eq_if]
    split_ifs with hy'
    · rfl
    · rw [key y ((hS y).2 hy'), if_neg hy, zero_smul, map_zero]

end ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField
