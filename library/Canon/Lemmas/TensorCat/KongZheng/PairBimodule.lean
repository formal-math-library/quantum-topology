/-
Bimodule categories from actions of a product with a monoidal opposite.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.PrTensor.Central
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# A left action of `C × Dᴹᵒᵖ` as a bimodule category

Let `C × Dᴹᵒᵖ` act on `M` from the left. Then `C` acts from the left through `c ↦ (c, 1)` and
`D` from the right through `d ↦ (1, d)`, and the two actions form a bimodule category: the
middle associator is the interchange of the two factors.

* `TensorCat.BimoduleCategory.ofPairAction`: this bimodule category.
-/

namespace TensorCat.BimoduleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable (C D : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] (M : Type u) [Category.{v} M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

open MonoidalLeftAction in
/-- The action of `C` through `c ↦ (c, 1)`. -/
@[reducible]
def ofPairLeftAction : MonoidalLeftAction C M :=
  actionOfMonoidalFunctorToEndofunctorMop
    (Prod.sectL C (𝟙_ Dᴹᵒᵖ) ⋙ curriedActionMop (C × Dᴹᵒᵖ) M)

open MonoidalLeftAction in
/-- The action of `Dᴹᵒᵖ` through `d ↦ (1, d)`. -/
@[reducible]
def ofPairOppositeAction : MonoidalLeftAction Dᴹᵒᵖ M :=
  actionOfMonoidalFunctorToEndofunctorMop
    (Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙ curriedActionMop (C × Dᴹᵒᵖ) M)

/-- The action of `D` from the right through `d ↦ (1, d)`. -/
@[reducible]
def ofPairRightAction : MonoidalRightAction D M :=
  letI := ofPairOppositeAction C D M
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M

variable {C D M}

section Swap

variable {X : Type*} [Category X] [MonoidalCategory X] [MonoidalLeftAction X M] {a a' b b' c : X}

/-- An isomorphism `b ⊗ a ≅ a ⊗ b`, acting. -/
def swapAct (s : b ⊗ a ≅ a ⊗ b) (m : M) : b ⊙ₗ a ⊙ₗ m ≅ a ⊙ₗ b ⊙ₗ m :=
  (αₗ b a m).symm ≪≫
    { hom := s.hom ⊵ₗ m
      inv := s.inv ⊵ₗ m
      hom_inv_id := by rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalLeftAction.id_actionHomLeft]
      inv_hom_id := by rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft] } ≪≫
    αₗ a b m

/-- The exchange of two actions is `s` between the associators. -/
theorem swapAct_hom (s : b ⊗ a ≅ a ⊗ b) (m : M) :
    (swapAct s m).hom = (αₗ b a m).inv ≫ s.hom ⊵ₗ m ≫ (αₗ a b m).hom :=
  rfl

/-- The image of an associator under the action of a third object, expanded. -/
private theorem actionHomRight_assoc_hom (x y z : X) (m : M) :
    x ⊴ₗ (αₗ y z m).hom = (αₗ x (y ⊗ z) m).inv ≫ (α_ x y z).inv ⊵ₗ m ≫
      (αₗ (x ⊗ y) z m).hom ≫ (αₗ x y (z ⊙ₗ m)).hom := by
  rw [← MonoidalLeftAction.associator_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft_assoc,
    Iso.inv_hom_id_assoc]

/-- The image of an inverse associator under the action of a third object, expanded. -/
private theorem actionHomRight_assoc_inv (x y z : X) (m : M) :
    x ⊴ₗ (αₗ y z m).inv = (αₗ x y (z ⊙ₗ m)).inv ≫ (αₗ (x ⊗ y) z m).inv ≫
      (α_ x y z).hom ⊵ₗ m ≫ (αₗ x (y ⊗ z) m).hom := by
  rw [← cancel_mono (x ⊴ₗ (αₗ y z m).hom), ← MonoidalLeftAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, actionHomRight_assoc_hom]
  simp

/-- The exchange of two actions is natural. -/
theorem swapAct_natural (s : b ⊗ a ≅ a ⊗ b) (s' : b' ⊗ a' ≅ a' ⊗ b') {f : a ⟶ a'} {h : b ⟶ b'}
    (e : (h ⊗ₘ f) ≫ s'.hom = s.hom ≫ (f ⊗ₘ h)) {m m' : M} (g : m ⟶ m') :
    (h ⊙ₗₘ (f ⊙ₗₘ g)) ≫ (swapAct s' m').hom = (swapAct s m).hom ≫ (f ⊙ₗₘ (h ⊙ₗₘ g)) := by
  rw [← cancel_epi (αₗ b a m).hom]
  simp only [swapAct_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (MonoidalLeftAction.actionAssocIso_hom_naturality h f g),
    Iso.hom_inv_id_assoc, ← MonoidalLeftAction.actionAssocIso_hom_naturality f h g]
  simp only [← MonoidalLeftAction.actionHom_id, ← MonoidalLeftAction.actionHom_comp_assoc,
    Category.comp_id, e]
  simp

/-- The exchange is compatible with a product in the acting object on the right of `s`. -/
theorem swapAct_tensor_left (s : b ⊗ a ≅ a ⊗ b) (s' : b ⊗ a' ≅ a' ⊗ b) (s'' : b ⊗ c ≅ c ⊗ b)
    {δ : c ⟶ a ⊗ a'}
    (e : b ◁ δ ≫ (α_ b a a').inv ≫ s.hom ▷ a' ≫ (α_ a b a').hom ≫ a ◁ s'.hom =
      s''.hom ≫ δ ▷ b ≫ (α_ a a' b).hom) (m : M) :
    b ⊴ₗ (δ ⊵ₗ m ≫ (αₗ a a' m).hom) ≫ (swapAct s (a' ⊙ₗ m)).hom ≫
        a ⊴ₗ (swapAct s' m).hom =
      (swapAct s'' m).hom ≫ δ ⊵ₗ (b ⊙ₗ m) ≫ (αₗ a a' (b ⊙ₗ m)).hom := by
  replace e := congrArg (fun x => x ⊵ₗ m) e
  simp at e
  simp [swapAct_hom, actionHomRight_assoc_hom, actionHomRight_assoc_inv]
  rw [Iso.eq_inv_comp, reassoc_of% e]
  simp

/-- The exchange is compatible with a product in the acting object on the left of `s`. -/
theorem swapAct_tensor_right (s : b ⊗ a ≅ a ⊗ b) (s' : b' ⊗ a ≅ a ⊗ b') (s'' : c ⊗ a ≅ a ⊗ c)
    {δ : c ⟶ b ⊗ b'}
    (e : s''.hom ≫ a ◁ δ = δ ▷ a ≫ (α_ b b' a).hom ≫ b ◁ s'.hom ≫ (α_ b a b').inv ≫
      s.hom ▷ b' ≫ (α_ a b b').hom) (m : M) :
    (swapAct s'' m).hom ≫ a ⊴ₗ (δ ⊵ₗ m ≫ (αₗ b b' m).hom) =
      (δ ⊵ₗ (a ⊙ₗ m) ≫ (αₗ b b' (a ⊙ₗ m)).hom) ≫ b ⊴ₗ (swapAct s' m).hom ≫
        (swapAct s (b' ⊙ₗ m)).hom := by
  replace e := congrArg (fun x => x ⊵ₗ m) e
  simp at e
  simp [swapAct_hom, actionHomRight_assoc_hom, actionHomRight_assoc_inv]
  rw [reassoc_of% e]
  simp

/-- Exchanging with a unit in the inner place gives the unitor. -/
theorem swapAct_unit_left (s : b ⊗ 𝟙_ X ≅ 𝟙_ X ⊗ b) (e : s.hom ≫ (λ_ b).hom = (ρ_ b).hom)
    (m : M) : (swapAct s m).hom ≫ (λₗ (b ⊙ₗ m)).hom = b ⊴ₗ (λₗ m).hom := by
  replace e := congrArg (fun x => x ⊵ₗ m) e
  simp at e
  rw [swapAct_hom, Category.assoc, Category.assoc, Iso.inv_comp_eq]
  exact e

/-- Exchanging with a unit in the outer place gives the unitor. -/
theorem swapAct_unit_right (s : 𝟙_ X ⊗ a ≅ a ⊗ 𝟙_ X) (e : s.hom ≫ (ρ_ a).hom = (λ_ a).hom)
    (m : M) : (swapAct s m).hom ≫ a ⊴ₗ (λₗ m).hom = (λₗ (a ⊙ₗ m)).hom := by
  replace e := congrArg (fun x => x ⊵ₗ m) e
  simp at e
  rw [swapAct_hom, Category.assoc, Category.assoc, Iso.inv_comp_eq]
  exact e

/-- An isomorphism `a ⊗ b ≅ x`, acting. -/
def mergeAct {x : X} (t : a ⊗ b ≅ x) (m : M) : a ⊙ₗ b ⊙ₗ m ≅ x ⊙ₗ m :=
  (αₗ a b m).symm ≪≫
    { hom := t.hom ⊵ₗ m
      inv := t.inv ⊵ₗ m
      hom_inv_id := by rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalLeftAction.id_actionHomLeft]
      inv_hom_id := by rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft] }

/-- The merging of two actions is `t` after the inverse associator. -/
theorem mergeAct_hom {x : X} (t : a ⊗ b ≅ x) (m : M) :
    (mergeAct t m).hom = (αₗ a b m).inv ≫ t.hom ⊵ₗ m :=
  rfl

/-- The merging of two actions is natural in the acting objects. -/
theorem mergeAct_natural {x x' : X} (t : a ⊗ b ≅ x) (t' : a' ⊗ b' ≅ x') {f : a ⟶ a'}
    {h : b ⟶ b'} {g : x ⟶ x'} (e : (f ⊗ₘ h) ≫ t'.hom = t.hom ≫ g) (m : M) :
    (f ⊵ₗ (b ⊙ₗ m) ≫ a' ⊴ₗ (h ⊵ₗ m)) ≫ (mergeAct t' m).hom =
      (mergeAct t m).hom ≫ g ⊵ₗ m := by
  replace e := congrArg (fun x => x ⊵ₗ m) e
  simp [MonoidalCategory.tensorHom_def] at e
  simp [mergeAct_hom]
  exact e

/-- The merging of two actions is natural in the object acted on. -/
theorem mergeAct_natural_right {x : X} (t : a ⊗ b ≅ x) {m m' : M} (g : m ⟶ m') :
    a ⊴ₗ b ⊴ₗ g ≫ (mergeAct t m').hom = (mergeAct t m).hom ≫ x ⊴ₗ g := by
  rw [mergeAct_hom, mergeAct_hom, Category.assoc, ← MonoidalLeftAction.action_exchange,
    MonoidalLeftAction.tensor_actionHomRight]
  simp

/-- Merging two units agrees with the unitors. -/
theorem mergeAct_unit (t : 𝟙_ X ⊗ 𝟙_ X ≅ 𝟙_ X) (e : t.hom = (λ_ (𝟙_ X)).hom) (m : M) :
    (mergeAct t m).hom ≫ (λₗ m).hom = (λₗ (𝟙_ X ⊙ₗ m)).hom ≫ (λₗ m).hom := by
  simp [mergeAct_hom, e]

/-- The merging of two actions is compatible with products, through the exchange. -/
theorem mergeAct_tensor {a'' b'' x x' : X} (s : b ⊗ a' ≅ a' ⊗ b) (t : a ⊗ b ≅ x)
    (t' : a' ⊗ b' ≅ x') (t'' : a'' ⊗ b'' ≅ x ⊗ x') {δa : a'' ⟶ a ⊗ a'} {δb : b'' ⟶ b ⊗ b'}
    (e : t''.hom = δa ▷ b'' ≫ (a ⊗ a') ◁ δb ≫ (α_ a a' (b ⊗ b')).hom ≫
      a ◁ (α_ a' b b').inv ≫ a ◁ (s.inv ▷ b') ≫ a ◁ (α_ b a' b').hom ≫
        (α_ a b (a' ⊗ b')).inv ≫ t.hom ▷ (a' ⊗ b') ≫ x ◁ t'.hom) (m : M) :
    (mergeAct t'' m).hom ≫ (αₗ x x' m).hom =
      ((δa ⊵ₗ (b'' ⊙ₗ m) ≫ (αₗ a a' (b'' ⊙ₗ m)).hom) ≫
        a ⊴ₗ a' ⊴ₗ (δb ⊵ₗ m ≫ (αₗ b b' m).hom) ≫ a ⊴ₗ (swapAct s (b' ⊙ₗ m)).inv) ≫
        (mergeAct t (a' ⊙ₗ b' ⊙ₗ m)).hom ≫ x ⊴ₗ (mergeAct t' m).hom := by
  have hs : (swapAct s (b' ⊙ₗ m)).inv = (αₗ a' b (b' ⊙ₗ m)).inv ≫ s.inv ⊵ₗ (b' ⊙ₗ m) ≫
      (αₗ b a' (b' ⊙ₗ m)).hom := by simp [swapAct]
  replace e := congrArg (fun x => x ⊵ₗ m) e
  simp at e
  simp [mergeAct_hom, hs, e, actionHomRight_assoc_hom, actionHomRight_assoc_inv]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc (((α_ a a' b).inv ▷ b')),
    MonoidalCategory.inv_hom_whiskerRight, MonoidalLeftAction.id_actionHomLeft]
  simp

end Swap

/-- The interchange `(1, d) ⊗ (c, 1) ≅ (c, 1) ⊗ (1, d)`. -/
def interchange (c : C) (d : Dᴹᵒᵖ) :
    ((𝟙_ C, d) : C × Dᴹᵒᵖ) ⊗ (c, 𝟙_ Dᴹᵒᵖ) ≅ ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊗ (𝟙_ C, d) :=
  Iso.prod (λ_ c ≪≫ (ρ_ c).symm) (ρ_ d ≪≫ (λ_ d).symm)

/-- The interchange is natural. -/
theorem interchange_natural {c c' : C} (f : c ⟶ c') {d d' : Dᴹᵒᵖ} (h : d ⟶ d') :
    (Prod.mkHom (𝟙 (𝟙_ C)) h ⊗ₘ Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ))) ≫ (interchange c' d').hom =
      (interchange c d).hom ≫ (Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ)) ⊗ₘ Prod.mkHom (𝟙 (𝟙_ C)) h) := by
  ext <;> simp [interchange]

/-- The interchange at a tensor product in `C`. -/
theorem interchange_tensor_left (c c' : C) (d : Dᴹᵒᵖ) :
    ((𝟙_ C, d) : C × Dᴹᵒᵖ) ◁ (Prod.mkHom (𝟙 (c ⊗ c')) (λ_ (𝟙_ Dᴹᵒᵖ)).inv :
          ((c ⊗ c', 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⟶ (c, 𝟙_ Dᴹᵒᵖ) ⊗ (c', 𝟙_ Dᴹᵒᵖ)) ≫
        (α_ _ _ _).inv ≫ (interchange c d).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (interchange c' d).hom =
      (interchange (c ⊗ c') d).hom ≫ (Prod.mkHom (𝟙 (c ⊗ c')) (λ_ (𝟙_ Dᴹᵒᵖ)).inv :
          ((c ⊗ c', 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⟶ (c, 𝟙_ Dᴹᵒᵖ) ⊗ (c', 𝟙_ Dᴹᵒᵖ)) ▷ _ ≫
        (α_ _ _ _).hom := by
  ext <;> simp [interchange]

/-- The interchange at a tensor product in `Dᴹᵒᵖ`. -/
theorem interchange_tensor_right (c : C) (d d' : Dᴹᵒᵖ) :
    (interchange c (d ⊗ d')).hom ≫ ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ◁
        (Prod.mkHom (λ_ (𝟙_ C)).inv (𝟙 (d ⊗ d')) :
          ((𝟙_ C, d ⊗ d') : C × Dᴹᵒᵖ) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, d')) =
      (Prod.mkHom (λ_ (𝟙_ C)).inv (𝟙 (d ⊗ d')) :
          ((𝟙_ C, d ⊗ d') : C × Dᴹᵒᵖ) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, d')) ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (interchange c d').hom ≫ (α_ _ _ _).inv ≫ (interchange c d).hom ▷ _ ≫
          (α_ _ _ _).hom := by
  ext <;> simp [interchange]; monoidal

/-- The interchange at the unit of `C`. -/
theorem interchange_unit_left (d : Dᴹᵒᵖ) :
    (interchange (𝟙_ C) d).hom ≫ (λ_ ((𝟙_ C, d) : C × Dᴹᵒᵖ)).hom =
      (ρ_ ((𝟙_ C, d) : C × Dᴹᵒᵖ)).hom := by
  ext <;> simp [interchange]; monoidal

/-- The interchange at the unit of `Dᴹᵒᵖ`. -/
theorem interchange_unit_right (c : C) :
    (interchange c (𝟙_ Dᴹᵒᵖ)).hom ≫ (ρ_ ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ)).hom =
      (λ_ ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ)).hom := by
  ext <;> simp [interchange]; monoidal

variable (C D M)

/-- The bimodule category of a left action of `C × Dᴹᵒᵖ`. -/
@[reducible]
def ofPairAction :
    @BimoduleCategory C _ _ D _ _ M _ (ofPairLeftAction C D M) (ofPairRightAction C D M) :=
  letI := ofPairLeftAction C D M
  letI := ofPairRightAction C D M
  { middleAssocIso := fun c m d => swapAct (interchange c (mop d)) m
    middleAssocIso_hom_naturality := fun f g h => by
      have e := swapAct_natural _ _ (interchange_natural f h.mop) g
      simp only [MonoidalLeftAction.actionHom_def] at e ⊢
      simp only [MonoidalRightAction.actionHom_def'] at e ⊢
      exact e
    pentagon_left := fun c c' m d =>
      swapAct_tensor_left _ _ _ (interchange_tensor_left c c' (mop d)) m
    pentagon_right := fun c m d d' =>
      swapAct_tensor_right _ _ _ (interchange_tensor_right c (mop d') (mop d)) m
    triangle_left := fun m d => by
      change (swapAct (interchange (𝟙_ C) (mop d)) m).hom ≫
          ((𝟙 (𝟙_ (C × Dᴹᵒᵖ))) ⊵ₗ _ ≫ (λₗ[C × Dᴹᵒᵖ] (((𝟙_ C, mop d) : C × Dᴹᵒᵖ) ⊙ₗ m)).hom) =
        ((𝟙_ C, mop d) : C × Dᴹᵒᵖ) ⊴ₗ ((𝟙 (𝟙_ (C × Dᴹᵒᵖ))) ⊵ₗ m ≫ (λₗ[C × Dᴹᵒᵖ] m).hom)
      rw [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft]
      erw [Category.id_comp, Category.id_comp]
      exact swapAct_unit_left _ (interchange_unit_left (mop d)) m
    triangle_right := fun c m => by
      change (swapAct (interchange c (𝟙_ Dᴹᵒᵖ)) m).hom ≫
          ((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊴ₗ ((𝟙 (𝟙_ (C × Dᴹᵒᵖ))) ⊵ₗ m ≫ (λₗ[C × Dᴹᵒᵖ] m).hom) =
        (𝟙 (𝟙_ (C × Dᴹᵒᵖ))) ⊵ₗ _ ≫
          (λₗ[C × Dᴹᵒᵖ] (((c, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊙ₗ m)).hom
      rw [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft]
      erw [Category.id_comp, Category.id_comp]
      exact swapAct_unit_right _ (interchange_unit_right c) m }

variable {C D M}

/-- The isomorphism `(c, 1) ⊗ (1, d) ≅ (c, d)`. -/
def merge (x : C × Dᴹᵒᵖ) :
    ((x.1, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⊗ (𝟙_ C, x.2) ≅ x :=
  Iso.prod (ρ_ x.1) (λ_ x.2)

/-- `merge` is natural. -/
theorem merge_natural {x y : C × Dᴹᵒᵖ} (f : x ⟶ y) :
    (Prod.mkHom f.1 (𝟙 (𝟙_ Dᴹᵒᵖ)) ⊗ₘ Prod.mkHom (𝟙 (𝟙_ C)) f.2) ≫ (merge y).hom =
      (merge x).hom ≫ f := by
  ext <;> simp [merge]

/-- `merge` at a tensor product. -/
theorem merge_tensor (x y : C × Dᴹᵒᵖ) :
    (merge (x ⊗ y)).hom =
      (Prod.mkHom (𝟙 (x.1 ⊗ y.1)) (λ_ (𝟙_ Dᴹᵒᵖ)).inv :
          ((x.1 ⊗ y.1, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ) ⟶ (x.1, 𝟙_ Dᴹᵒᵖ) ⊗ (y.1, 𝟙_ Dᴹᵒᵖ)) ▷ _ ≫
        _ ◁ (Prod.mkHom (λ_ (𝟙_ C)).inv (𝟙 (x.2 ⊗ y.2)) :
          ((𝟙_ C, x.2 ⊗ y.2) : C × Dᴹᵒᵖ) ⟶ (𝟙_ C, x.2) ⊗ (𝟙_ C, y.2)) ≫
        (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ _ ◁ ((interchange y.1 x.2).inv ▷ _) ≫
          _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (merge x).hom ▷ _ ≫ _ ◁ (merge y).hom := by
  ext <;> simp [merge, interchange]; monoidal

/-- `merge` at the unit. -/
theorem merge_unit : (merge (𝟙_ (C × Dᴹᵒᵖ))).hom = (λ_ (𝟙_ (C × Dᴹᵒᵖ))).hom := by
  ext <;> simp [merge, unitors_equal]

variable (C D M)

/-- The action `c ⊙ₗ (m ⊙ᵣ d)` of the bimodule category of a left action of `C × Dᴹᵒᵖ` is that
action at `(c, d)`: the identity functor commutes with the two actions. -/
def ofPairLinearOver :
    @LeftLinearOver (C × Dᴹᵒᵖ) _ _ (C × Dᴹᵒᵖ) _ _ M _ M _
      (@prodAction C D _ _ _ _ M _ (ofPairLeftAction C D M) (ofPairRightAction C D M)
        (ofPairAction C D M))
      inferInstance (𝟭 _) _ (𝟭 M) := by
  refine @LeftLinearOver.mk (C × Dᴹᵒᵖ) _ _ (C × Dᴹᵒᵖ) _ _ M _ M _
      (@prodAction C D _ _ _ _ M _ (ofPairLeftAction C D M) (ofPairRightAction C D M)
        (ofPairAction C D M))
      inferInstance (𝟭 _) _ (𝟭 M) (fun x m => mergeAct (merge x) m) ?_ ?_ ?_ ?_
  · intro x y f m
    exact mergeAct_natural _ _ (merge_natural f) m
  · intro x m m' g
    exact mergeAct_natural_right _ g
  · intro x y m
    change (mergeAct (merge (x ⊗ y)) m).hom ≫ 𝟙 (x ⊗ y) ⊵ₗ m ≫ (αₗ x y m).hom = _
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
    exact (mergeAct_tensor (interchange y.1 x.2) (merge x) (merge y) _ (merge_tensor x y) m)
  · intro m
    change (mergeAct (merge (𝟙_ (C × Dᴹᵒᵖ))) m).hom ≫ 𝟙 (𝟙_ (C × Dᴹᵒᵖ)) ⊵ₗ m ≫
      (λₗ[C × Dᴹᵒᵖ] m).hom = _
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      mergeAct_unit _ merge_unit]
    change _ = (𝟙 (𝟙_ (C × Dᴹᵒᵖ)) ⊵ₗ _ ≫ (λₗ[C × Dᴹᵒᵖ] _).hom) ≫
      (𝟙 (𝟙_ (C × Dᴹᵒᵖ)) ⊵ₗ m ≫ (λₗ[C × Dᴹᵒᵖ] m).hom)
    rw [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft]
    erw [Category.id_comp, Category.id_comp]

end TensorCat.BimoduleCategory
