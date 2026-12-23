import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Invariance

/-!
# The volume of a truncated manifold is invariant

A horoball truncation gives a cusp cover, so every group of finite covolume uniformizing the same
orientable space has its covolume: the space has at most one hyperbolic volume.

## Main results

* `Canon.IsHoroballTruncationBy.hasHyperbolicVolume_unique`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

namespace IsHoroballTruncationBy

/-- The translations of a truncation are translations in the frames. -/
theorem translation_eq_frameTranslation (H : IsHoroballTruncationBy Γ g h a b j e) (i : ι)
    (m n : ℤ) : (H.translation i m n).1 = frameTranslation (g i) (m * a i + n * b i) :=
  IsometryEquiv.ext fun p => MulAction.injective (g i)⁻¹ <| by
    show (g i)⁻¹ • (H.translation i m n • p) = _
    rw [H.translation_smul, inv_smul_smul]
    exact (inv_smul_frameTranslation _ _ _).symm

/-- The cusp cover of a truncation. -/
def cuspCover (H : IsHoroballTruncationBy Γ g h a b j e) : CuspCover Γ ι where
  frame := g
  height := h
  first := a
  second := b
  core := H.exists_isCompact_forall_exists_smul_mem.choose
  height_pos := H.height_pos
  linearIndependent := H.linearIndependent
  translation_mem i m n := H.translation_eq_frameTranslation i m n ▸ (H.translation i m n).2
  eq_of_mem i k γ p hi hk := by
    obtain ⟨rfl, hγ⟩ := H.eq_of_mem (γ := 1) (δ := γ) (p := p)
      (by rw [one_smul]; exact mem_horoball.2 hi) (mem_horoball.2 hk)
    rw [inv_one, mul_one] at hγ
    obtain ⟨m, n, rfl⟩ := H.exists_eq_translation hγ
    exact ⟨rfl, m, n, H.translation_eq_frameTranslation i m n⟩
  isCompact_core := H.exists_isCompact_forall_exists_smul_mem.choose_spec.1
  exists_smul_mem p := by
    by_cases hp : H.proj p ∈ range j
    · obtain ⟨γ, hγ⟩ := H.exists_isCompact_forall_exists_smul_mem.choose_spec.2 p hp
      exact ⟨γ, .inl hγ⟩
    · rw [H.proj_mem_range_iff] at hp
      simp only [not_forall, not_not] at hp
      obtain ⟨i, γ, hγ⟩ := hp
      exact ⟨γ, .inr ⟨i, mem_horoball.1 hγ⟩⟩

/-- A space uniformized by the group of a truncation that preserves orientation has at most one
hyperbolic volume. -/
theorem hasHyperbolicVolume_unique [Finite ι] (H : IsHoroballTruncationBy Γ g h a b j e)
    {X : Type*} [TopologicalSpace X] (hX : IsUniformizingGroup Γ X)
    (ho : IsOrientableManifold 3 X) {v w : ℝ} (hv : HasHyperbolicVolume X v)
    (hw : HasHyperbolicVolume X w) : v = w := by
  obtain ⟨D, -, hD⟩ := hX.exists_isFundamentalDomain
  have hDf := H.hyperbolicMeasure_ne_top hD
  suffices hval : ∀ {u : ℝ}, HasHyperbolicVolume X u →
      hyperbolicMeasure D = ENNReal.ofReal u from
    (ENNReal.ofReal_eq_ofReal_iff hv.1 hw.1).1 ((hval hv).symm.trans (hval hw))
  rintro u ⟨-, Δ, hΔ, s, hs, hsu⟩
  rw [← hsu]
  exact hX.measure_eq_of_cuspCover hΔ ho H.cuspCover hD hs hDf (hsu ▸ ENNReal.ofReal_ne_top)

end IsHoroballTruncationBy

end Canon

end
