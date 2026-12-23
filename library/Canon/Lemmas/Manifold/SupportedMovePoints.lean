/-
Finitely many points moved by a supported family.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Moving finitely many points by supported families

In a vector space of dimension at least two, finitely many distinct points of a connected open set
are carried to any others by one family supported in the set.

## Main results

* `Manifold.exists_isSupportedFamily_forall_apply_eq`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Moving finitely many points.**  Distinct points of a connected open set are carried to
distinct points of it by a family supported in the set. -/
theorem exists_isSupportedFamily_forall_apply_eq (hE : 1 < Module.finrank ℝ E) {U : Set E}
    (hU : IsOpen U) (hc : IsPreconnected U) {ι : Type*} [Finite ι] {x y : ι → E}
    (hx : Injective x) (hy : Injective y) (hxU : ∀ i, x i ∈ U) (hyU : ∀ i, y i ∈ U) :
    ∃ Θ, IsSupportedFamily U Θ ∧ ∀ i, Θ 1 (x i) = y i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ Θ, IsSupportedFamily U Θ ∧ ∀ i ∈ s, Θ 1 (x i) = y i by
    obtain ⟨Θ, hΘ, h⟩ := h Finset.univ
    exact ⟨Θ, hΘ, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ p => p, .refl U, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Θ, hΘ, hs⟩ := ih
    have hF : (y '' (s : Set ι)).Finite := s.finite_toSet.image y
    have h1 : Θ 1 (x a) ∈ U \ y '' (s : Set ι) := by
      refine ⟨hΘ.mapsTo 1 (hxU a), ?_⟩
      rintro ⟨i, hi, he⟩
      exact ha (hx ((hΘ.bijective 1).1 ((hs i hi).trans he)) ▸ hi)
    have h2 : y a ∈ U \ y '' (s : Set ι) := by
      refine ⟨hyU a, ?_⟩
      rintro ⟨i, hi, he⟩
      exact ha (hy he ▸ hi)
    obtain ⟨Ξ, hΞ, hap⟩ := exists_isSupportedFamily_apply_eq (hU.sdiff hF.isClosed)
      (isPreconnected_diff_finite (I := 𝓘(ℝ, E)) (Module.one_lt_rank_of_one_lt_finrank hE) hU hc
        (fun p _ => BoundarylessManifold.isInteriorPoint) hF) h1 h2
    refine ⟨fun t p => Ξ t (Θ t p), (hΞ.mono sdiff_subset).comp hΘ, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hap
    · show Ξ 1 (Θ 1 (x i)) = y i
      rw [hs i hi, hΞ.eq_of_notMem 1 fun h => h.2 ⟨i, hi, rfl⟩]

end Manifold
