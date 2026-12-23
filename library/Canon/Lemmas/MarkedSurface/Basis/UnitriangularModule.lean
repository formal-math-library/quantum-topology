/-
Unitriangular change of a basis over any ring of scalars.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Unitriangular change of independent families

If each `G μ - F μ` is a combination of members `F ν` of smaller degree, then `G` spans what `F`
spans and is independent when `F` is.

## Main results

* `MarkedSurface.unitriangular_linearIndependent_span_eq`: both facts.
-/

namespace MarkedSurface

open Submodule

/-- **Unitriangular change of an independent family**, over any ring of scalars. -/
theorem unitriangular_linearIndependent_span_eq {K V ι : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {F G : ι → V} (w : ι → ℕ) (hF : LinearIndependent K F)
    (hGF : ∀ μ, G μ - F μ ∈ span K (F '' {ν | w ν < w μ})) :
    LinearIndependent K G ∧ span K (Set.range G) = span K (Set.range F) := by
  classical
  refine ⟨?_, le_antisymm (span_le.2 ?_) (span_le.2 ?_)⟩
  · choose r hr hlin using fun μ => Finsupp.mem_span_image_iff_linearCombination K |>.1 (hGF μ)
    have hG : ∀ μ, G μ = Finsupp.linearCombination K F (Finsupp.single μ 1 + r μ) := fun μ => by
      rw [map_add, Finsupp.linearCombination_single, one_smul, hlin, add_sub_cancel]
    rw [linearIndependent_iff]
    intro l hl
    by_contra hne
    obtain ⟨μ₀, hμ₀, hmax⟩ :=
      l.support.exists_max_image w (Finsupp.support_nonempty_iff.2 hne)
    have h0 : (l.sum fun μ c => c • (Finsupp.single μ (1 : K) + r μ)) = 0 := by
      refine linearIndependent_iff.1 hF _ ?_
      rw [map_finsuppSum, ← hl, Finsupp.linearCombination_apply]
      exact Finsupp.sum_congr fun μ _ => by rw [map_smul, ← hG]
    have h1 := DFunLike.congr_fun h0 μ₀
    rw [Finsupp.sum_apply, Finsupp.zero_apply, Finsupp.sum,
      Finset.sum_eq_single_of_mem μ₀ hμ₀] at h1
    · have : r μ₀ μ₀ = 0 :=
        Finsupp.notMem_support_iff.1 fun h => lt_irrefl (w μ₀) (hr μ₀ h)
      simp [this] at h1
      exact Finsupp.mem_support_iff.1 hμ₀ h1
    · intro μ hμ hne'
      have : r μ μ₀ = 0 :=
        Finsupp.notMem_support_iff.1 fun h => absurd (hr μ h) (not_lt.2 (hmax μ hμ))
      simp [hne', this]
  · rintro _ ⟨μ, rfl⟩
    rw [← sub_add_cancel (G μ) (F μ)]
    exact add_mem (span_mono (Set.image_subset_range _ _) (hGF μ)) (subset_span ⟨μ, rfl⟩)
  · suffices key : ∀ n μ, w μ < n → F μ ∈ span K (Set.range G) by
      rintro _ ⟨μ, rfl⟩
      exact key _ μ (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro μ h; omega
    | succ n ih =>
      intro μ hμ
      rw [← sub_sub_cancel (G μ) (F μ)]
      refine sub_mem (subset_span ⟨μ, rfl⟩) ((span_le.2 ?_) (hGF μ))
      rintro _ ⟨ν, hν, rfl⟩
      exact ih ν (lt_of_lt_of_le hν (Nat.lt_succ_iff.1 hμ))

end MarkedSurface
