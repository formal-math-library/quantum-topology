/-
Adding handles by the boundary sum is injective in rational cohomology in the range.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Range
import Canon.Lemmas.StableMappingClass.Gluing.Compatible
import Canon.Lemmas.StableMappingClass.Kappa.BlockSum
import Canon.Lemmas.StableMappingClass.Kappa.IntegralDual
import Canon.Lemmas.StableMappingClass.Tower.Exactness

/-!
# Stabilisation by the boundary sum

The boundary sum with the trivial element is the extension along the first handles, a composite
of inclusions of stages of the tower.  So it is bijective in integral homology and injective in
rational cohomology in the range of stability.

## Main results

* `StableMappingClass.Kappa.map_blockSum_inl_injective`.
-/

open groupCohomology CategoryTheory Surface Surface.Johnson
open StableMappingClass.GroupStability StableMappingClass.Boundaries

noncomputable section

namespace StableMappingClass.Kappa

/-- Inclusions of stages far apart are bijective in the range. -/
theorem bijective_trivialMap_stageIncl_add {q a : ℕ} (ha : Assembly.exactFrom q ≤ a) (k : ℕ) :
    Function.Bijective (trivialMap (Tower.stageIncl 0 (a.le_add_right k)) q) := by
  induction k with
  | zero =>
    rw [show Tower.stageIncl 0 (a.le_add_right 0) = MonoidHom.id _ from
      MonoidHom.ext fun θ => Subtype.ext (Tower.ext_castLE_refl θ.1)]
    exact bijective_trivialMap_mulEquiv (MulEquiv.refl _) q
  | succ k ih =>
    have h := Assembly.bijective_stageIncl_of_exact Tower.isExactInRange 0 q (a + k) (by omega)
    rw [show Tower.stageIncl 0 (a.le_add_right (k + 1)) =
      (Tower.stageIncl 0 (a + k).le_succ).comp (Tower.stageIncl 0 (a.le_add_right k)) from
        (Tower.stageIncl_trans _ _).symm, trivialMap_comp]
    simp only [CategoryTheory.hom_comp, Function.comp_def] at h ih ⊢
    exact h.comp ih

variable {a b : ℕ}

/-- The boundary sum with the trivial element is the extension along the first handles. -/
theorem blockSum_inl_eq_ext (θ : wordStabilizer a) :
    ((blockSum a b).comp (MonoidHom.inl _ (wordStabilizer b)) θ).1 =
      Handles.ext (Fin.castLEOrderEmb (Nat.le_add_right a b)) θ.1 :=
  eq_ext_castLE (fun v => blockSum_leftBlock (θ, 1) v) fun u => blockSum_rightBlock (θ, 1) u

/-- **Adding handles is injective in rational cohomology** in degree `m` with `3 * m + 3 ≤ a`. -/
theorem map_blockSum_inl_injective {m : ℕ} (h : 3 * m + 3 ≤ a) :
    Function.Injective (groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
      (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
      ((blockSum a b).comp (MonoidHom.inl _ _)) (𝟙 _) m) := by
  refine injective_map_of_surjective_trivialMap _ (Function.Bijective.surjective ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact Assembly.bijective_trivialMap_zero _
  · refine Assembly.bijective_of_stageIncl (p := 0) (a := 2 * a) (b := 2 * a + 2 * b)
      ((2 * a).le_add_right _) (Nat.le_add_right a b) _ blockSum_inl_eq_ext
      (by simp only [Tower.stageGenus]; omega) (by simp only [Tower.stageGenus]; omega)
      ((Assembly.suffixStabilizer_of_le (by omega)).trans Boundaries.protectedStabilizer_zero)
      ((Assembly.suffixStabilizer_of_le (by omega)).trans Boundaries.protectedStabilizer_zero)
      (bijective_trivialMap_stageIncl_add (by simp only [Assembly.exactFrom]; omega) (2 * b))

end StableMappingClass.Kappa
