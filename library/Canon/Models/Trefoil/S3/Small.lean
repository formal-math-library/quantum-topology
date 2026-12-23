import Canon.Models.Trefoil.S3.Statement

noncomputable section

namespace TrefoilComplement.Small

open unitInterval

/-- Two paths equal as continuous maps to two homotopic paths are homotopic. -/
theorem homotopicRel_of_eq {X : Type*} [TopologicalSpace X] {f₀ f₁ g₀ g₁ : C(I, X)}
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) (h : f₀.HomotopicRel f₁ {0, 1}) :
    g₀.HomotopicRel g₁ {0, 1} := by
  subst h₀ h₁; exact h

/-- A loop of `X` pushed into `Y` and pulled back by the inverse homeomorphism is the loop
itself, as a continuous map. -/
theorem symm_comp_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {x y : X} (γ : Path x y) :
    (e.symm : C(Y, X)).comp (γ.map e.continuous).toContinuousMap = γ.toContinuousMap := by
  ext t; simp

theorem invariance : owed_invariance := by
  intro X Y _ _ e hY x γ₁ γ₂
  obtain ⟨F⟩ := hY (e x) (γ₁.map e.continuous) (γ₂.map e.continuous)
  rw [← Path.map_trans, ← Path.map_trans] at F
  exact homotopicRel_of_eq (symm_comp_map e _) (symm_comp_map e _)
    ⟨F.compContinuousMap (e.symm : C(Y, X))⟩

end TrefoilComplement.Small
