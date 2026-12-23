/-
Alpha induction as a pseudofunctor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.AugmentedHom
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.ComparisonFunctor

/-!
# Alpha induction as a pseudofunctor

For a braided monoidal 2-category `B` the assignment `x ↦ (Y ↦ x ⊗ Y)` is a pseudofunctor from
`B` to the linear module endofunctors of augmented objects. Its underlying pseudofunctor is the
curried action.

* `FarTopology.Fusion.algActCell`: the image of a 2-morphism.
* `FarTopology.Fusion.algActIdIso`, `FarTopology.Fusion.algActCompIso`: the constraints.
* `FarTopology.Fusion.alphaPseudo`: the pseudofunctor.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- The component of the unit constraint. -/
theorem curryPseudo_mapId_app (x : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((curryPseudo (algModule MB μ η).act).mapId x).hom.as.app m =
      ((algModule MB μ η).actIdIso x m).hom := by
  change (algModule MB μ η).act.map₂ (𝟙 _) ≫ _ = _
  erw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The component of the composition constraint. -/
theorem curryPseudo_mapComp_app {x x' x'' : B} (f : x ⟶ x') (g : x' ⟶ x'')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((curryPseudo (algModule MB μ η).act).mapComp f g).hom.as.app m =
      (Twist.actTransComp (algModule MB μ η) f g m).hom := rfl

/-- The image of a 2-morphism. -/
def algActCell {x x' : B} {f g : x ⟶ x'} (θ : f ⟶ g) :
    algActHom (μ := μ) (η := η) H f ⟶ algActHom H g :=
  ⟨(curryPseudo (algModule MB μ η).act).map₂ θ, fun c m =>
    Twist.comparisonCell_map₂ (ModuleTwoCategory.regular MB) β θ c m.obj⟩

/-- The unit constraint. -/
def algActIdIso (x : B) :
    algActHom (μ := μ) (η := η) H (𝟙 x) ≅ 𝟙 (algActFunctor (μ := μ) (η := η) H x) :=
  ModuleTwoFunctor.isoMk ((curryPseudo (algModule MB μ η).act).mapId x) fun c m => by
    rw [curryPseudo_mapId_app, curryPseudo_mapId_app]
    exact Twist.comparisonCell_id (ModuleTwoCategory.regular MB) β x c m.obj

/-- The composition constraint. -/
def algActCompIso {x x' x'' : B} (f : x ⟶ x') (g : x' ⟶ x'') :
    algActHom (μ := μ) (η := η) H (f ≫ g) ≅ algActHom H f ≫ algActHom H g :=
  ModuleTwoFunctor.isoMk ((curryPseudo (algModule MB μ η).act).mapComp f g) fun c m => by
    rw [curryPseudo_mapComp_app, curryPseudo_mapComp_app,
      show ((algActHom (μ := μ) (η := η) H f ≫ algActHom H g).comparison c m).hom = _ from
        Transformation.compComparison_hom (algActHom (μ := μ) (η := η) H f) (algActHom H g) c m]
    exact Twist.comparisonCell_comp (ModuleTwoCategory.regular MB) β f g c m.obj

variable (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] (hlin : MB.IsLinear k)

/-- **Alpha induction as a pseudofunctor.** -/
def alphaPseudo : B ⥤ᵖ LinearModuleEnd k (algModule MB μ η) where
  obj x := algActEnd H k hlin x
  map f := InducedBicategory.mkHom (algActHom H f)
  map₂ θ := InducedBicategory.mkHom₂ (algActCell H θ)
  map₂_id f := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_id f))
  map₂_comp θ θ' := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_comp θ θ'))
  mapId x := InducedBicategory.isoMk (algActIdIso H x)
  mapComp f g := InducedBicategory.isoMk (algActCompIso H f g)
  map₂_whisker_left f _ _ θ := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_whisker_left f θ))
  map₂_whisker_right θ h := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_whisker_right θ h))
  map₂_associator f g h := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_associator f g h))
  map₂_left_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_left_unitor f))
  map₂_right_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo (algModule MB μ η).act).map₂_right_unitor f))

end FarTopology.Fusion

end
