/-
Alpha induction is linear on 2-morphisms.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Alpha

/-!
# Linearity of alpha induction

* `FarTopology.Fusion.alphaPseudo_isLinear`: the pseudofunctor is linear on 2-morphisms.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] (hlin : MB.IsLinear k)
  [LocallyLinear k (endMonad MB.toTensorAssociator μ η).Alg] [(algModule MB μ η).IsLinear k]

/-- **Alpha induction is linear on 2-morphisms.** -/
theorem alphaPseudo_isLinear :
    (alphaPseudo (μ := μ) (η := η) H k hlin).IsLinear k := by
  have h {p q : B} {f g : p ⟶ q} (θ θ' : f ⟶ g) (r : k) (y : B) :=
    hlin.map₂_add_smul_left θ θ' (𝟙 (𝟙 y)) r
  refine ⟨fun p q => ⟨fun {f g θ θ'} => ?_⟩, fun p q => ⟨fun {f g} θ r => ?_⟩⟩
  · refine InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => ?_)
    change MB.tensorHom₂ (θ + θ') (𝟙 (𝟙 m.obj)) =
      MB.tensorHom₂ θ (𝟙 (𝟙 m.obj)) + MB.tensorHom₂ θ' (𝟙 (𝟙 m.obj))
    simpa using h θ θ' 1 m.obj
  · refine InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => ?_)
    change MB.tensorHom₂ (r • θ) (𝟙 (𝟙 m.obj)) = r • MB.tensorHom₂ θ (𝟙 (𝟙 m.obj))
    have h₀ := h (f := f) (g := g) 0 0 1 m.obj
    simp only [one_smul, add_zero, left_eq_add] at h₀
    simpa [h₀] using h (f := f) (g := g) 0 θ r m.obj

end FarTopology.Fusion

end
