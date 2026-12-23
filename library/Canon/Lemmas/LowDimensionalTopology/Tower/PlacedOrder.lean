/-
Placed tetrahedra: weights on their labels and new orders of their corners.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# Placed tetrahedra

Tetrahedra on labels are placed in the simplex on the labels.  A placed point has weights in that
simplex, weights on the labels of one tetrahedron are placed by it, and a new order of the corners
places the same points.

## Main results

* `LowDimensionalTopology.Tower.placeMap_mem_stdSimplex`, `LowDimensionalTopology.Tower.exists_placeMap_eq`.
* `LowDimensionalTopology.Tower.image_placeMap_comp`: new orders of the corners.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurfaces.Retriangulate

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N}

/-- A placed point of the standard simplex has weights in it. -/
theorem placeMap_mem_stdSimplex {τ : Type} {v : τ → Fin 4 → Fin N} (t : τ) {c : Fin 4 → ℝ}
    (hc : c ∈ stdSimplex ℝ (Fin 4)) :
    placeMap v t c ∈ stdSimplex ℝ (Fin N) := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [placeMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hc.1 b) (by split_ifs <;> norm_num)
  · simp [placeMap, Finset.sum_comm (γ := Fin N), Pi.single_apply, hc.2]

/-- Weights on the labels of one tetrahedron are placed by it. -/
theorem exists_placeMap_eq (hv : ∀ t, Injective (v t)) {t : Fin n} {z : Fin N → ℝ}
    (hz : z ∈ stdSimplex ℝ (Fin N)) (hsub : ∀ k, z k ≠ 0 → k ∈ range (v t)) :
    ∃ w ∈ stdSimplex ℝ (Fin 4), placeMap v t w = z := by
  classical
  refine ⟨fun b => z (v t b), ⟨fun b => hz.1 _, ?_⟩, funext fun k => ?_⟩
  · rw [← hz.2, ← Finset.sum_image (f := z) fun x _ y _ h => hv t h]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by_contra fun h => hk ?_
    obtain ⟨b, rfl⟩ := hsub k h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  · by_cases hk : k ∈ range (v t)
    · obtain ⟨b, rfl⟩ := hk
      rw [placeMap_apply_label hv]
    · rw [placeMap_apply_of_notMem _ _ fun b hb => hk ⟨b, hb⟩,
        not_not.1 fun h => hk (hsub k h)]

/-- A new order of the corners places the same tetrahedra. -/
theorem image_placeMap_comp (σ : Fin n → Equiv.Perm (Fin 4)) (t : Fin n) :
    placeMap (fun t => v t ∘ σ t) t '' stdSimplex ℝ (Fin 4) =
      placeMap v t '' stdSimplex ℝ (Fin 4) := by
  have key : ∀ y : Fin 4 → ℝ,
      placeMap (fun t => v t ∘ σ t) t y = placeMap v t (y ∘ (σ t).symm) := fun y => by
    simp only [placeMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Function.comp_apply]
    rw [← Equiv.sum_comp (σ t) fun b => y ((σ t).symm b) • (Pi.single (v t b) 1 : Fin N → ℝ)]
    simp
  refine subset_antisymm (image_subset_iff.2 fun y hy => ⟨_, ⟨fun b => hy.1 _, ?_⟩, (key y).symm⟩)
    (image_subset_iff.2 fun y hy => ⟨y ∘ σ t, ⟨fun b => hy.1 _, ?_⟩, ?_⟩)
  · exact (Equiv.sum_comp (σ t).symm y).trans hy.2
  · exact (Equiv.sum_comp (σ t) y).trans hy.2
  · rw [key, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end LowDimensionalTopology.Tower
