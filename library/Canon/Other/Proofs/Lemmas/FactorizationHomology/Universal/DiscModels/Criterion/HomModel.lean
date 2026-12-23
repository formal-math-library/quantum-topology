import Canon.Other.Proofs.Lemmas.Category.Linear.YonedaOp
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# The models of the maps out of the values of a cocone

Composed with the maps into an object, a cocone becomes one with values in the opposite of the
category of modules, functorially in the object.

## Main definitions

* `Canon.DiscCocone.homModel`: the cocones of maps out of the values.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace Canon

universe w v u uD uM

attribute [local instance] ModuleActions.linearOpposite

namespace DiscCocone

variable (k : Type w) [CommRing k] {D : Type uD} [Category.{v} D] [Preadditive D] [Linear k D]

variable {k} {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] [Preadditive A] [Linear k A] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} (σ : DiscCocone k A D o)

section Postcomp

universe uE vE

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E] {Φ Ψ : D ⥤ E}
  [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]
  [Ψ.Additive] [Ψ.Linear k] [PreservesColimitsOfSize.{v, v} Ψ]

/-- A transformation of functors on the composites with a cocone. -/
def postcompNatTrans (η : Φ ⟶ Ψ) : (σ.postcomp Φ).Transformation (σ.postcomp Ψ) where
  app r := Functor.whiskerLeft (σ.value r) ((Functor.whiskeringRight _ _ _).map η)
  relabel_comm τ := by ext e X; exact η.naturality _
  fuse_comm r := by ext e X; exact η.naturality _
  unit_comm r := by ext e X; exact η.naturality _

end Postcomp

variable (k) in
/-- The cocones of maps out of the values of `σ`, functorially in the target. -/
def homModel : D ⥤ (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ where
  obj y := op ⟨σ.postcomp ((linearYonedaOp k D).obj (op y))⟩
  map g := (show (⟨σ.postcomp ((linearYonedaOp k D).obj (op _))⟩ :
      DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o) ⟶ ⟨σ.postcomp ((linearYonedaOp k D).obj (op _))⟩ from
    σ.postcompNatTrans ((linearYonedaOp k D).map g.op)).op
  map_id y := Quiver.Hom.unop_inj (DiscCocone.Transformation.ext (funext fun r => by
    ext e X
    exact Quiver.Hom.unop_inj (by ext h; exact Category.comp_id _)))
  map_comp f g := Quiver.Hom.unop_inj (DiscCocone.Transformation.ext (funext fun r => by
    ext e X
    exact Quiver.Hom.unop_inj (by ext h; exact (Category.assoc _ _ _).symm)))

/-- The component of a map between cocones of maps out of values. -/
abbrev modelApp {Y Y' : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ} (t : Y ⟶ Y') {r : ℕ}
    (e : DiscEmbeddings o r) (X : Fin r → A) :
    (Y.unop.cocone.value.obj e X).unop →ₗ[k] (Y'.unop.cocone.value.obj e X).unop :=
  (((t.unop.app r).app ⟨e⟩).app X).unop.hom

/-- Maps between cocones of maps out of values agree if their components do. -/
theorem modelApp_ext {Y Y' : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ} {t t' : Y ⟶ Y'}
    (h : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A), modelApp t e X = modelApp t' e X) :
    t = t' :=
  Quiver.Hom.unop_inj (DiscCocone.Transformation.ext (funext fun r => by
    ext e X
    exact Quiver.Hom.unop_inj (ModuleCat.hom_ext (h e.as X))))

end DiscCocone

end Canon

end
