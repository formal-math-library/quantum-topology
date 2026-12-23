/-
The Drinfeld centre as the category of module endofunctors for the two-sided action.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingEnd
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv

/-!
# The module endofunctors of a category for its two-sided action

A monoidal category `C` acts on itself from both sides, that is `C × Cᴹᵒᵖ` acts on `C` from the
left.  A module endofunctor for this action is tensoring with its value at the unit object, and
the module structure is a half-braiding of that object.

* `TensorCat.BimoduleCategory.isoTensorLeft`: the endofunctor from its value at the unit object.
* `TensorCat.BimoduleCategory.nonempty_equivalence_leftModuleEndofunctor`: the category of these
  module endofunctors is the Drinfeld centre.
-/

universe w v u

namespace TensorCat.BimoduleCategory

open CategoryTheory Limits MonoidalCategory MonoidalOpposite MonoidalLeftAction
  Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

attribute [local instance] prodAction

/-- A right exact linear module endofunctor as a module endofunctor. -/
def toLeft : ModuleEnd k (C × Cᴹᵒᵖ) C ⥤ LeftModuleEndofunctor (C × Cᴹᵒᵖ) C where
  obj F := ⟨F.toFunctor⟩
  map f := ⟨ModuleEnd.natTrans f, fun c m => ModuleEnd.natTrans_μₗ f c m⟩

/-- The morphisms of the two kinds of module endofunctors are the same. -/
def fullyFaithfulToLeft : (toLeft k C).FullyFaithful where
  preimage {F G} f := ⟨f.1, fun c m => by
    have h := f.2 c m
    change c ⊴ₗ f.1.app m ≫ μₗ G.toFunctor c m =
      μₗ F.toFunctor c m ≫ f.1.app (c ⊙ₗ m) at h
    rw [← cancel_mono (μₗ G.toFunctor c m), Category.assoc, Category.assoc, δₗ_comp_μₗ,
      Category.comp_id, ← cancel_epi (μₗ F.toFunctor c m), μₗ_comp_δₗ_assoc]
    exact h⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

variable {C} in
/-- A module endofunctor for the two-sided action is tensoring with its value at the unit
object. -/
def isoTensorLeft (F : LeftModuleEndofunctor (C × Cᴹᵒᵖ) C) :
    tensorLeft (F.toFunctor.obj (𝟙_ C)) ≅ F.toFunctor :=
  NatIso.ofComponents (fun m => (λ_ (F.toFunctor.obj (𝟙_ C) ⊗ m)).symm ≪≫
    Functor.LeftLinear.μₗIso F.toFunctor ((𝟙_ C, mop m) : C × Cᴹᵒᵖ) (𝟙_ C) ≪≫
      F.toFunctor.mapIso (λ_ (𝟙_ C ⊗ m) ≪≫ λ_ m)) fun {m m'} f => by
    have e (X : C) : (Prod.mkHom (𝟙 (𝟙_ C)) f.mop :
        ((𝟙_ C, mop m) : C × Cᴹᵒᵖ) ⟶ (𝟙_ C, mop m')) ⊵ₗ X = 𝟙_ C ◁ X ◁ f := by
      change 𝟙 (𝟙_ C) ▷ (X ⊗ m) ≫ 𝟙_ C ◁ X ◁ f = _
      rw [id_whiskerRight, Category.id_comp]
    have h : 𝟙_ C ◁ F.toFunctor.obj (𝟙_ C) ◁ f ≫
          μₗ F.toFunctor ((𝟙_ C, mop m') : C × Cᴹᵒᵖ) (𝟙_ C) =
        μₗ F.toFunctor ((𝟙_ C, mop m) : C × Cᴹᵒᵖ) (𝟙_ C) ≫
          F.toFunctor.map (𝟙_ C ◁ 𝟙_ C ◁ f) :=
      (congrArg (· ≫ _) (e _).symm).trans ((μₗ_naturality_left F.toFunctor _ (𝟙_ C)).trans
        (congrArg (fun t => _ ≫ F.toFunctor.map t) (e _)))
    change F.toFunctor.obj (𝟙_ C) ◁ f ≫ (λ_ (F.toFunctor.obj (𝟙_ C) ⊗ m')).inv ≫
        μₗ F.toFunctor ((𝟙_ C, mop m') : C × Cᴹᵒᵖ) (𝟙_ C) ≫
          F.toFunctor.map ((λ_ (𝟙_ C ⊗ m')).hom ≫ (λ_ m').hom) =
      ((λ_ (F.toFunctor.obj (𝟙_ C) ⊗ m)).inv ≫
        μₗ F.toFunctor ((𝟙_ C, mop m) : C × Cᴹᵒᵖ) (𝟙_ C) ≫
          F.toFunctor.map ((λ_ (𝟙_ C ⊗ m)).hom ≫ (λ_ m).hom)) ≫ F.toFunctor.map f
    rw [leftUnitor_inv_naturality_assoc, reassoc_of% h, ← F.toFunctor.map_comp]
    simp only [Category.assoc, ← F.toFunctor.map_comp]
    simp

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

/-- Every module endofunctor for the two-sided action is linear and right exact. -/
instance : (toLeft k C).EssSurj where
  mem_essImage F :=
    ⟨{ toFunctor := F.toFunctor
       additive := Functor.additive_of_iso (isoTensorLeft F)
       linear := Functor.linear_of_iso k (isoTensorLeft F)
       preservesFiniteColimits := preservesFiniteColimits_of_natIso (isoTensorLeft F)
       leftLinear := F.leftLinear }, ⟨Iso.refl _⟩⟩

include k in
/-- The Drinfeld centre is the category of module endofunctors for the two-sided action. -/
theorem nonempty_equivalence_leftModuleEndofunctor :
    Nonempty (DrinfeldCenter C ≌ LeftModuleEndofunctor (C × Cᴹᵒᵖ) C) := by
  have := (fullyFaithfulToLeft k C).full
  have := (fullyFaithfulToLeft k C).faithful
  have : (toLeft k C).IsEquivalence := { }
  have := isEquivalence_ofModuleEnd (k := k) (C := C) (D := C) (M := C)
  exact ⟨(RegularEnd.equivalence (k := k)).trans
    ((ofModuleEnd k C C C).asEquivalence.symm.trans (toLeft k C).asEquivalence)⟩

end TensorCat.BimoduleCategory
