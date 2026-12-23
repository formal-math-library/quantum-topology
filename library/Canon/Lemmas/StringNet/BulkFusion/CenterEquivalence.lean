/-
The bulk excitations are the Drinfeld centre.
-/
import Canon.Lemmas.StringNet.BulkFusion.CenterFusion
import Canon.Lemmas.StringNet.BulkFusion.Representing
import Canon.StringNet.BulkFusion

/-!
# Bulk excitations with fusion and braiding

* `StringNet.BulkFusion.nonempty_bulkFusionEquivalence`: over an algebraically closed field the
  Drinfeld centre of a multifusion category is braided equivalent to the excitations on its
  trivial domain wall.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k]

/-- **The bulk excitations with fusion and braiding are the Drinfeld centre.** -/
theorem nonempty_bulkFusionEquivalence [IsMultifusion k C] :
    Nonempty (BulkFusionEquivalence (k := k) (C := C) (DrinfeldCenter C)) := by
  obtain ⟨_⟩ := IsMultitensor.rigid k (C := C)
  have : (centerExcitationFunctor C k).IsEquivalence := { }
  refine ⟨{
    fusionEquivalence :=
      { equiv := (centerExcitationFunctor C k).asEquivalence
        fusion := centerFusion k
        unitIso := centerUnitIso C k
        map_add_smul := fun {F G} f g r a b x => ?_
        fusion_natural := fun {F F' G G'} f g a b c x y => ?_
        fusion_assoc := fun F G H a b c d x y z => ?_
        unit_fusion := fun G a b c x y => ?_
        fusion_unit := fun F a b c x y => ?_ }
    map_braiding := fun F G {p u q v} e e' => centerFusion_braiding k F G p u q v e e' }⟩
  · change CategoryStruct.comp (obj := C) x (b ◁ (DrinfeldCenter.forget C).map (r • f + g)) =
      r • CategoryStruct.comp (obj := C) x (b ◁ (DrinfeldCenter.forget C).map f) +
        CategoryStruct.comp (obj := C) x (b ◁ (DrinfeldCenter.forget C).map g)
    rw [DrinfeldCenter.forget_map_add, DrinfeldCenter.forget_map_smul,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
    exact (Preadditive.comp_add _ _ _ x _ _).trans
      (congrArg (· + _) (Linear.comp_smul _ _ _ x r _))
  · have key : ∀ {X X' Y Y' : C} (p : X ⟶ X') (q : Y ⟶ Y') (x : b ⟶ c ⊗ X) (y : a ⟶ b ⊗ Y),
        (y ≫ x ▷ Y ≫ (α_ c X Y).hom) ≫ c ◁ (p ⊗ₘ q) =
          (y ≫ b ◁ q) ≫ (x ≫ c ◁ p) ▷ Y' ≫ (α_ c X' Y').hom := by
      intro X X' Y Y' p q x y
      rw [Category.assoc y (b ◁ q), ← Category.assoc (b ◁ q), whisker_exchange]
      simp [MonoidalCategory.tensorHom_def]
    exact key ((DrinfeldCenter.forget C).map f) ((DrinfeldCenter.forget C).map g) x y
  · have key : ∀ {X Y Z : C} (x : c ⟶ d ⊗ X) (y : b ⟶ c ⊗ Y) (z : a ⟶ b ⊗ Z),
        (z ≫ (y ≫ x ▷ Y ≫ (α_ d X Y).hom) ▷ Z ≫ (α_ d (X ⊗ Y) Z).hom) ≫ d ◁ (α_ X Y Z).hom =
          (z ≫ y ▷ Z ≫ (α_ c Y Z).hom) ≫ x ▷ (Y ⊗ Z) ≫ (α_ d X (Y ⊗ Z)).hom := by
      intro X Y Z x y z
      monoidal
    exact key x y z
  · have key : ∀ {Y : C} (x : b ⟶ c ⊗ 𝟙_ C) (y : a ⟶ b ⊗ Y),
        (y ≫ x ▷ Y ≫ (α_ c (𝟙_ C) Y).hom) ≫ c ◁ (λ_ Y).hom = y ≫ (x ≫ (ρ_ c).hom) ▷ Y := by
      intro Y x y
      monoidal
    exact key x y
  · have key : ∀ {X : C} (x : b ⟶ c ⊗ X) (y : a ⟶ b ⊗ 𝟙_ C),
        (y ≫ x ▷ 𝟙_ C ≫ (α_ c X (𝟙_ C)).hom) ≫ c ◁ (ρ_ X).hom = (y ≫ (ρ_ b).hom) ≫ x := by
      intro X x y
      monoidal
    exact key x y

end StringNet.BulkFusion
