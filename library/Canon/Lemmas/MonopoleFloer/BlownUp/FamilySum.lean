/-
Sums of families of tame perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum

/-!
# Sums of families of perturbations

The sums of the members of two families of tame perturbations form a family with two parameters.

## Main definition

* `FurtherProofs.MonopoleKnot.TameFamily.prod`: the family of the sums.
-/

open scoped Manifold ContDiff
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.TameFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (Q : TameFamily he u E) (Q' : TameFamily he u E')

/-- The sums of the members of two families of perturbations. -/
def prod : TameFamily he u (E × E') where
  map := Q.map.coprod Q'.map
  isTame ε := isTame_add hu hu0 (Q.isTame ε.1) (Q'.isTame ε.2)
  exists_pathNormNat_le k z hz := by
    obtain ⟨C, hC⟩ := Q.exists_pathNormNat_le k z hz
    obtain ⟨C', hC'⟩ := Q'.exists_pathNormNat_le k z hz
    refine ⟨|C| + |C'|, fun ε => (pathNormNat_add_le he k
      (IsSmoothMap.isSmoothFamily (Q.isTame ε.1).smooth hz)
        (IsSmoothMap.isSmoothFamily (Q'.isTame ε.2).smooth hz)).trans ?_⟩
    rw [add_mul]
    exact add_le_add ((hC _).trans (mul_le_mul (le_abs_self C) (norm_fst_le ε) (norm_nonneg _)
      (abs_nonneg C))) ((hC' _).trans (mul_le_mul (le_abs_self C') (norm_snd_le ε) (norm_nonneg _)
        (abs_nonneg C')))

end FurtherProofs.MonopoleKnot.TameFamily
