import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Stabiliser
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationPeripheral
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ParabolicCusp

/-!
# Cocompact groups have no parabolic elements

An element of a cocompact uniformizing group that is a translation in some coordinates moves
points high above its fixed point arbitrarily little; a translate of such a point in a compact set
would be moved by a conjugate, and only the identity moves points of a compact set that little.

## Main results

* `Canon.IsUniformizingGroup.exists_pos_le_dist`
* `Canon.IsUniformizingGroup.eq_one_of_eq_translationMatrix`
-/

noncomputable section

open Set Metric
open scoped MatrixGroups

namespace Canon.IsUniformizingGroup

open UpperHalfSpace3

variable {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {N : Type*} [TopologicalSpace N]

/-- In a cocompact uniformizing group there is a positive lower bound on the distance by which
the elements other than the identity move points. -/
theorem exists_pos_le_dist [CompactSpace N] (hΔ : IsUniformizingGroup Δ N) :
    ∃ c > 0, ∀ δ : Δ, δ ≠ 1 → ∀ p : UpperHalfSpace3, c ≤ dist p (δ • p) := by
  obtain ⟨K, hK, hcov⟩ := hΔ.exists_isCompact_cover
  have := hΔ.properlyDiscontinuous
  set F := {δ : Δ | ((δ • ·) '' K ∩ cthickening 1 K).Nonempty}
  have hF : F.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK.cthickening
  suffices ∀ s : Finset Δ, ∃ c, 0 < c ∧ c ≤ 1 ∧
      ∀ δ ∈ s, δ ≠ 1 → ∀ x ∈ K, c ≤ dist x (δ • x) by
    obtain ⟨c, hc, hc1, hcs⟩ := this hF.toFinset
    refine ⟨c, hc, fun δ hδ p => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov p
    have hd : dist (γ • p) ((γ * δ * γ⁻¹) • γ • p) = dist p (δ • p) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
      exact γ.1.isometry.dist_eq p (δ • p)
    have hmem : γ * δ * γ⁻¹ ∈ F := ⟨_, ⟨_, hγ, rfl⟩,
      mem_cthickening_of_dist_le _ (γ • p) 1 K hγ (by rw [dist_comm, hd]; linarith)⟩
    exact not_le.2 hlt (hd ▸ hcs _ (hF.mem_toFinset.2 hmem) (fun e => hδ (conj_eq_one_iff.1 e))
      _ hγ)
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert δ s _ ih =>
    obtain ⟨c, hc, hc1, hcs⟩ := ih
    rcases eq_or_ne δ 1 with rfl | hδ
    · refine ⟨c, hc, hc1, fun γ hγ hne => ?_⟩
      exact hcs γ ((Finset.mem_insert.1 hγ).resolve_left hne) hne
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, le_rfl, by simp [hKe]⟩
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne
      ((continuous_id.dist (δ.1.continuous)).continuousOn)
    have hpos : 0 < dist x (δ • x) :=
      dist_pos.2 fun e => hδ (hΔ.eq_one_of_smul_eq δ x e.symm)
    refine ⟨min c (dist x (δ • x)), lt_min hc hpos, (min_le_left _ _).trans hc1,
      fun γ hγ hne y hy => ?_⟩
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact (min_le_right _ _).trans (hmin hy)
    · exact (min_le_left _ _).trans (hcs γ hγ hne y hy)

/-- A cocompact uniformizing group contains no translation but the identity. -/
theorem eq_one_of_eq_translationMatrix [CompactSpace N] (hΔ : IsUniformizingGroup Δ N) {γ : Δ}
    {b : ℂ} (hγ : ∀ p : UpperHalfSpace3, γ • p = translationMatrix b • p) : γ = 1 := by
  obtain ⟨c, hc, hle⟩ := hΔ.exists_pos_le_dist
  by_contra hne
  have hs : 0 < Real.sinh (c / 2) := Real.sinh_pos_iff.2 (half_pos hc)
  set t := ‖b‖ / (2 * Real.sinh (c / 2)) + 1
  have ht : 0 < t := by positivity
  have h1 := sinh_half_dist_translation b ⟨0, t, ht⟩
  rw [← hγ] at h1
  have h2 : Real.sinh (c / 2) ≤ ‖b‖ / (2 * t) :=
    h1 ▸ Real.sinh_le_sinh.2 (by linarith [hle γ hne ⟨0, t, ht⟩])
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : ‖b‖ / (2 * Real.sinh (c / 2)) * (2 * Real.sinh (c / 2)) = ‖b‖ :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

end Canon.IsUniformizingGroup

end
