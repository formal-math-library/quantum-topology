/-
The words of the quaternion splitting define homomorphisms of the surface group.
-/
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.Quaternion.Words

/-!
# Existence of the quaternion splitting

## Main results

* `ComparisonTheorems.Walker.Quaternion.exists_isSplitting`
-/

open Casson.IsCassonOrientation

namespace ComparisonTheorems.Walker.Quaternion

/-- The words of the quaternion splitting define homomorphisms from the group of a surface of genus
two to a free group. -/
theorem exists_isSplitting : ∃ j₁ j₂ : SurfaceGroup 2 →* FreeGroup (Fin 2),
    IsSplitting (fun i => PresentedGroup.mk {boundaryWord 2} (evenTerms FreeGroup.of i))
      (fun i => PresentedGroup.mk {boundaryWord 2} (oddTerms FreeGroup.of i)) j₁ j₂
      (FreeGroupBasis.ofFreeGroup (Fin 2)) (FreeGroupBasis.ofFreeGroup (Fin 2)) := by
  have h : ∀ w : Fin (2 * 2) → FreeGroup (Fin 2), FreeGroup.lift w (boundaryWord 2) =
      w 0 * w 1 * (w 0)⁻¹ * (w 1)⁻¹ * (w 2 * w 3 * (w 2)⁻¹ * (w 3)⁻¹) := fun w => by
    rw [boundaryWord, ← Casson.map_commutatorWord]
    simp [commutatorWord, List.ofFn_succ]
  let x : Fin 2 → FreeGroup (Fin 2) := FreeGroup.of
  refine ⟨wordHom ![x 0, 1, x 1, 1] (by rw [h]; simp),
    wordHom ![x 0, (x 0)⁻¹ * x 1 * x 1 * (x 0)⁻¹, (x 0)⁻¹ * x 1, x 1 * x 0 * (x 1)⁻¹ * x 0]
      (by rw [h]; simp; group), isStandardGenerators_surfaceGroup 2,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    exact FreeGroup.lift_apply_of

end ComparisonTheorems.Walker.Quaternion
