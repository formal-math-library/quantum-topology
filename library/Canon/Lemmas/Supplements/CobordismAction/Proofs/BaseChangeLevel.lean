import Canon.Lemmas.CobordismSingularities.LevelProduct
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChange

/-!
# The base change of products with level sets

The base change of a family over the strand region to a bordism with a picture commutes with the
product with a framed level set in further coordinates.

## Main results

* `Supplements.levelProduct_baseChange`: the base change of a product with a level set.
-/

open Function HigherBord HigherFusion CobordismSingularities CobordismSingularities.Collar

namespace Supplements

variable {l j q c : ℕ} {A : Type} {ι : ℕ → ℕ} {C : Set (Fin 3 → ℝ)} {G : Set (FramedGraph l)}
  {P : Set (PicturePoint l)}

/-- The base change of a product with a level set is the product of the base change with the level
set. -/
theorem levelProduct_baseChange (L : Fin q → ℕ) (H : (Fin q → ℝ) → Fin c → ℝ)
    (Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (3 - j)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) (U : Set (StratumGraph 3 j A l)) :
    levelProduct L H Φ (baseChange ι C U G P) = baseChange ι C (levelProduct L H Φ U) G P := by
  ext z
  constructor
  · rintro ⟨zS, ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩, s, u, hs, hu, e₁, e₂, e₃⟩
    refine ⟨zM, hM, (((zU.1.1.1 + extend L s 0, zU.1.1.2), (zU.1.2.1 + extend L u 0, zU.1.2.2)),
      ⟨PUnit.unit, Φ s (u, zU.2.snd)⟩), ⟨zU, hU, s, u, hs, hu, rfl, rfl, rfl⟩, h₁, h₂, h₃, ?_, ?_,
      ?_⟩
    · rw [e₁, h₄]
      exact Prod.ext (add_assoc _ _ _) rfl
    · rw [e₂, h₅]
      exact Prod.ext (add_assoc _ _ _) rfl
    · rw [e₃, h₆]
  · rintro ⟨zM, hM, zV, ⟨zU, hU, s, u, hs, hu, e₁, e₂, e₃⟩, h₁, h₂, h₃, h₄, h₅, h₆⟩
    have e₄ : zV.1.1.2 = zU.1.1.2 := (congrArg Prod.snd e₁ :)
    refine ⟨(((push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2), (push ι zM.1.2.1 + zU.1.2.1, zM.1.2.2)),
      zU.2), ⟨zM, hM, zU, hU, e₄ ▸ h₁, e₄ ▸ h₂, (congrArg Prod.snd e₂).symm.trans h₃, rfl, rfl,
      rfl⟩, s, u, hs, hu, ?_, ?_, h₆.trans e₃⟩
    · rw [h₄, e₁]
      exact Prod.ext (add_assoc _ _ _).symm rfl
    · rw [h₅, e₂]
      exact Prod.ext (add_assoc _ _ _).symm rfl

end Supplements
