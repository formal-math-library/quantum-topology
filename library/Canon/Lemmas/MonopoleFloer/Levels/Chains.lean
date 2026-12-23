/-
Homogeneous chains of complexes with levels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Basic

/-!
# Homogeneous parts of chains

The differential of a complex commutes with taking homogeneous parts, so homogeneous boundaries are
boundaries of homogeneous chains.

## Main results

* `MonopoleFloer.LevelComplex.differential_filter`: the differential of a homogeneous part.
* `MonopoleFloer.LevelComplex.exists_mem_chains_of_mem_range`: homogeneous boundaries.
-/

open Finsupp

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K : LevelComplex N R} {k : ℤ}

/-- The differential commutes with taking homogeneous parts. -/
theorem differential_filter (K : LevelComplex N R) (j : ZMod N) (x : K.Generator →₀ R) :
    K.differential (x.filter fun y => K.degree y = j) =
      (K.differential x).filter fun y => K.degree y = j - 1 := by
  induction x using Finsupp.induction_linear with
  | zero => rw [filter_zero, map_zero, filter_zero]
  | add x y hx hy => rw [filter_add, map_add, hx, hy, map_add, filter_add]
  | single x r =>
    have h1 : K.differential (single x r) ∈ supported R R {y | K.degree y = K.degree x - 1} := by
      rw [← mul_one r, ← smul_eq_mul, ← smul_single, map_smul]
      exact Submodule.smul_mem _ _ (K.differential_mem x)
    by_cases h : K.degree x = j
    · rw [filter_single_of_pos (fun y => K.degree y = j) h, (filter_eq_self_iff _ _).2]
      exact fun y hy => h ▸ h1 (mem_support_iff.2 hy)
    · rw [filter_single_of_neg (fun y => K.degree y = j) h, map_zero, eq_comm, filter_eq_zero_iff]
      intro y hy
      by_contra hy0
      have h2 : K.degree y = K.degree x - 1 := h1 (mem_support_iff.2 hy0)
      exact h (sub_left_injective (h2.symm.trans hy))

/-- Homogeneous parts are homogeneous. -/
theorem filter_mem_chains (K : LevelComplex N R) (k : ℤ) (x : K.Generator →₀ R) :
    x.filter (fun y => K.degree y = k) ∈ K.chains k := fun y hy => by
  rw [support_filter] at hy
  exact (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2

/-- The homogeneous part of a homogeneous chain. -/
theorem filter_eq_self {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
    x.filter (fun y => K.degree y = k) = x :=
  (filter_eq_self_iff _ _).2 fun _ hy => hx (mem_support_iff.2 hy)

/-- A boundary of degree `k` is the boundary of a chain of degree `k + 1`. -/
theorem exists_mem_chains_of_mem_range {x : K.Generator →₀ R} (hx : x ∈ K.chains k)
    (h : x ∈ LinearMap.range K.differential) : ∃ y ∈ K.chains (k + 1), K.differential y = x := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨_, K.filter_mem_chains (k + 1) y, ?_⟩
  rw [differential_filter]
  push_cast
  rw [add_sub_cancel_right, filter_eq_self hx]

theorem differential_mem_chains {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
    K.differential x ∈ K.chains (k - 1) := by
  have h := K.filter_mem_chains (k - 1) (K.differential x)
  rwa [Int.cast_sub, Int.cast_one, ← differential_filter, filter_eq_self hx] at h

theorem action_mem_chains {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
    K.action x ∈ K.chains (k - 2) := by
  suffices K.chains k ≤ (K.chains (k - 2)).comap K.action from this hx
  rw [chains, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have h := K.action_mem x
  rw [show K.degree x = k from hx] at h
  simpa [chains] using h

/-- The levels of a chain are bounded. -/
theorem exists_mem_chainsBelow_of_mem_chains {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
    ∃ a, x ∈ K.chainsBelow k a := by
  obtain ⟨a, ha⟩ := (x.support.image (K.level · k)).exists_le
  exact ⟨a, fun y hy => ⟨hx hy, ha _ (Finset.mem_image_of_mem _ hy)⟩⟩

end MonopoleFloer.LevelComplex
