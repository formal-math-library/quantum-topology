/-
The images of invertible 2-morphisms under alpha induction at a point.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Alpha
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.CellTrivialised

/-!
# Alpha induction of hexagonators at a point

* `FarTopology.Fusion.cellApp_alphaPseudo_mapIso3`: the image of a hexagonator at a point.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open HigherFusion.LinearModuleEnd (cellApp)

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
variable (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] (hlin : MB.IsLinear k)

/-- An image under alpha induction of an invertible 2-morphism between composites of three is
the image under the action at a point. -/
theorem cellApp_alphaPseudo_mapIso3 {x₀ x₁ x₂ x₃ y₁ y₂ : B} {f : x₀ ⟶ x₁} {g : x₁ ⟶ x₂}
    {h : x₂ ⟶ x₃} {f' : x₀ ⟶ y₁} {g' : y₁ ⟶ y₂} {h' : y₂ ⟶ x₃} (φ : f ≫ g ≫ h ≅ f' ≫ g' ≫ h')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η) (((alphaPseudo H k hlin).mapComp₃ f g h).symm ≪≫
        (alphaPseudo H k hlin).map₂Iso φ ≪≫ (alphaPseudo H k hlin).mapComp₃ f' g' h').hom m =
      (mapIso3 ((algModule MB μ η).freePseudofunctor m) φ).hom :=
  rfl

end FarTopology.Fusion

end
