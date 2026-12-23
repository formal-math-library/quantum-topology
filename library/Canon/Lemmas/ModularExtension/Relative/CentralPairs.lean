import Canon.Lemmas.ModularExtension.Relative.MonoidalIso
import Canon.TensorCat.DrinfeldCenter

/-!
# Pairs of functors to the Drinfeld centre that agree after forgetting

Let `S : B ⥤ Z(F)` be a braided functor to the Drinfeld centre of a monoidal category `F` and
`K : B ⥤ Z(F)` a monoidal functor with the same underlying functor. Then the functor
`(x, y) ↦ K x ⊗ S y` from `B × B` to `F` is `(x, y) ↦ S (x ⊗ y)`, as a monoidal functor:
`TensorCat.DrinfeldCenter.monoidallyIso_prod_tensor`.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor (MonoidallyIso)

universe v v₁ u u₁

namespace TensorCat.DrinfeldCenter

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

/-- The exchange of the middle factors in the centre. -/
theorem forget_map_tensorμ (X V Y W : DrinfeldCenter F) : (forget F).map (tensorμ X V Y W) =
    (α_ ((forget F).obj X) ((forget F).obj V) ((forget F).obj Y ⊗ (forget F).obj W)).hom ≫
      (forget F).obj X ◁ (α_ ((forget F).obj V) ((forget F).obj Y) ((forget F).obj W)).inv ≫
      (forget F).obj X ◁ (halfBraiding V ((forget F).obj Y)).hom ▷ (forget F).obj W ≫
      (forget F).obj X ◁ (α_ ((forget F).obj Y) ((forget F).obj V) ((forget F).obj W)).hom ≫
      (α_ ((forget F).obj X) ((forget F).obj Y) ((forget F).obj V ⊗ (forget F).obj W)).inv := by
  let X' : Center F := X
  let Y' : Center F := Y
  let V' : Center F := V
  let W' : Center F := W
  change (tensorμ X' V' Y' W').f = _
  simp only [tensorμ, Center.comp_f, Center.associator_hom_f, Center.associator_inv_f,
    Center.whiskerLeft_f, Center.whiskerRight_f, Center.tensor_fst]
  rfl

/-- The exchange of the middle factors in the centre is natural for morphisms in `F` of the first
and the third factor. -/
theorem tensorHom_comp_forget_map_tensorμ {X X' Y Y' : DrinfeldCenter F} (V W : DrinfeldCenter F)
    (f : (forget F).obj X ⟶ (forget F).obj X') (g : (forget F).obj Y ⟶ (forget F).obj Y') :
    (f ▷ (forget F).obj V ⊗ₘ g ▷ (forget F).obj W) ≫ (forget F).map (tensorμ X' V Y' W) =
      (forget F).map (tensorμ X V Y W) ≫ ((f ⊗ₘ g) ▷ ((forget F).obj V ⊗ (forget F).obj W)) := by
  have key {x x' y y' v w : F} (f : x ⟶ x') (g : y ⟶ y') (b : v ⊗ y ⟶ y ⊗ v)
      (b' : v ⊗ y' ⟶ y' ⊗ v) (h : v ◁ g ≫ b' = b ≫ g ▷ v) :
      (f ▷ v ⊗ₘ g ▷ w) ≫ (α_ x' v (y' ⊗ w)).hom ≫ x' ◁ (α_ v y' w).inv ≫ x' ◁ b' ▷ w ≫
        x' ◁ (α_ y' v w).hom ≫ (α_ x' y' (v ⊗ w)).inv =
      ((α_ x v (y ⊗ w)).hom ≫ x ◁ (α_ v y w).inv ≫ x ◁ b ▷ w ≫ x ◁ (α_ y v w).hom ≫
        (α_ x y (v ⊗ w)).inv) ≫ ((f ⊗ₘ g) ▷ (v ⊗ w)) := by
    calc _ = 𝟙 _ ⊗≫ f ▷ v ▷ y ▷ w ⊗≫ x' ◁ (v ◁ g ≫ b') ▷ w ⊗≫ 𝟙 _ := by
          rw [tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ (f ▷ (v ⊗ y) ≫ x' ◁ b) ▷ w ⊗≫ x' ◁ g ▷ v ▷ w ⊗≫ 𝟙 _ := by
          rw [h]
          monoidal
      _ = _ := by
          rw [← whisker_exchange, tensorHom_def]
          monoidal
  rw [forget_map_tensorμ, forget_map_tensorμ]
  exact key f g _ _ (halfBraiding_naturality V g)

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- Pairs of composites are composites of pairs, as monoidal functors. -/
theorem _root_.CategoryTheory.Functor.MonoidallyIso.prod_comp {C₁ C₂ D₁ D₂ E₁ E₂ : Type*}
    [Category* C₁] [MonoidalCategory C₁] [Category* C₂] [MonoidalCategory C₂]
    [Category* D₁] [MonoidalCategory D₁] [Category* D₂] [MonoidalCategory D₂]
    [Category* E₁] [MonoidalCategory E₁] [Category* E₂] [MonoidalCategory E₂]
    (G₁ : C₁ ⥤ D₁) [G₁.Monoidal] (G₂ : C₂ ⥤ D₂) [G₂.Monoidal] (H₁ : D₁ ⥤ E₁) [H₁.Monoidal]
    (H₂ : D₂ ⥤ E₂) [H₂.Monoidal] :
    MonoidallyIso (G₁.prod G₂ ⋙ H₁.prod H₂) ((G₁ ⋙ H₁).prod (G₂ ⋙ H₂)) :=
  ⟨Iso.refl _, { unit := Category.comp_id _
                 tensor := fun _ _ => (Category.comp_id _).trans
                  ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)) }⟩

/-- A braided functor commutes with the tensor product, as a monoidal functor of two variables. -/
theorem _root_.CategoryTheory.Functor.MonoidallyIso.prod_tensor {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] (S : B ⥤ C) [S.Braided] :
    MonoidallyIso (S.prod S ⋙ tensor C) (tensor B ⋙ S) := by
  refine ⟨NatIso.ofComponents (fun p => Functor.Monoidal.μIso S p.1 p.2) fun f =>
    μ_natural S f.1 f.2, ?_, fun p q => ?_⟩
  · change ((λ_ (𝟙_ C)).inv ≫ (ε S ⊗ₘ ε S)) ≫ μ S (𝟙_ B) (𝟙_ B) = ε S ≫ S.map (λ_ (𝟙_ B)).inv
    rw [← cancel_mono (S.map (λ_ (𝟙_ B)).hom), tensorHom_def']
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.left_unitality]
    simp [← Functor.map_comp]
  · exact (Category.assoc _ _ _).trans (tensorμ_comp_μ_tensorHom_μ_comp_μ S p.1 p.2 q.1 q.2)

/-- Let `K` and `S` be functors to the centre with the same underlying monoidal functor, and `S`
braided. Then `(x, y) ↦ K x ⊗ S y` and `(x, y) ↦ S (x ⊗ y)` have the same underlying monoidal
functor. -/
theorem monoidallyIso_prod_tensor (K S : B ⥤ DrinfeldCenter F) [K.Monoidal] [S.Braided]
    (h : MonoidallyIso (K ⋙ forget F) (S ⋙ forget F)) :
    MonoidallyIso ((K.prod S ⋙ tensor (DrinfeldCenter F)) ⋙ forget F)
      ((tensor B ⋙ S) ⋙ forget F) := by
  refine MonoidallyIso.trans ?_ ((MonoidallyIso.prod_tensor S).comp_right (forget F))
  obtain ⟨σ, hσ⟩ := h
  refine ⟨NatIso.ofComponents (fun p => whiskerRightIso (σ.app p.1) ((S ⋙ forget F).obj p.2))
    fun {p q} f => ?_, ?_, fun p q => ?_⟩
  · change ((K ⋙ forget F).map f.1 ⊗ₘ (S ⋙ forget F).map f.2) ≫ σ.hom.app q.1 ▷ _ =
      σ.hom.app p.1 ▷ _ ≫ ((S ⋙ forget F).map f.1 ⊗ₘ (S ⋙ forget F).map f.2)
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, σ.hom.naturality]
  · have h : (forget F).map (ε K) ≫ σ.hom.app (𝟙_ B) = (forget F).map (ε S) :=
      (congrArg (· ≫ _) (Category.id_comp _).symm).trans (hσ.unit.trans (Category.id_comp _))
    have h' (K : B ⥤ DrinfeldCenter F) [K.Monoidal] :
        ε ((K.prod S ⋙ tensor (DrinfeldCenter F)) ⋙ forget F) =
        (forget F).map (λ_ (𝟙_ (DrinfeldCenter F))).inv ≫
          ((forget F).map (ε K) ⊗ₘ (forget F).map (ε S)) :=
      (Category.id_comp _).trans ((forget F).map_comp _ _)
    rw [h', h', ← h]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_comp_whiskerRight _ _ _))
  · have h (x y : B) : (forget F).map (μ K x y) ≫ σ.hom.app (x ⊗ y) =
        (σ.hom.app x ⊗ₘ σ.hom.app y) ≫ (forget F).map (μ S x y) :=
      (congrArg (· ≫ _) (Category.id_comp _).symm).trans ((hσ.tensor x y).trans
        (congrArg (_ ≫ ·) (Category.id_comp _)))
    have h' (K : B ⥤ DrinfeldCenter F) [K.Monoidal] :
        μ ((K.prod S ⋙ tensor (DrinfeldCenter F)) ⋙ forget F) p q =
        (forget F).map (tensorμ (K.obj p.1) (S.obj p.2) (K.obj q.1) (S.obj q.2)) ≫
          ((forget F).map (μ K p.1 q.1) ⊗ₘ (forget F).map (μ S p.2 q.2)) :=
      (Category.id_comp _).trans ((forget F).map_comp _ _)
    rw [h', h']
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (tensorHom_comp_whiskerRight _ _ _)).trans
        ((congrArg (fun f => _ ≫ (f ⊗ₘ _)) (h p.1 q.1)).trans ?_))
    refine Eq.trans ?_ ((congrArg (· ≫ _)
      (tensorHom_comp_forget_map_tensorμ (S.obj p.2) (S.obj q.2) _ _).symm).trans
        (Category.assoc _ _ _))
    exact (congrArg (_ ≫ ·) (whiskerRight_comp_tensorHom _ _ _).symm).trans
      (Category.assoc _ _ _).symm

end TensorCat.DrinfeldCenter
