/-
Composition and transport of functors that are linear over a monoidal functor.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData

/-!
# Composition of functors linear over monoidal functors

A functor `V : Y ⥤ M` between categories acted on by monoidal categories `X` and `W` is
linear over a monoidal functor `U : X ⥤ W` when it commutes with the actions through `U`
(`TensorCat.LeftLinearOver`, `TensorCat.RightLinearOver`). This file gives the two ways
in which such structures are combined:

* `TensorCat.LeftLinearOver.comp`, `TensorCat.RightLinearOver.comp`: a functor linear over
  `U₁` followed by a functor linear over `U₂` is linear over `U₁ ⋙ U₂`;
* `TensorCat.LeftLinearOver.ofIso`, `TensorCat.RightLinearOver.ofIso`: a functor linear over
  `U` is linear over every monoidal functor that is isomorphic to `U` by a monoidal natural
  isomorphism;
* `TensorCat.IsBilinearOver.comp`, `TensorCat.IsBilinearOver.ofIso_left`,
  `TensorCat.IsBilinearOver.ofIso_right`, `TensorCat.IsBilinearOver.ofIso`: these operations
  preserve the compatibility of a left and a right linear structure.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

section Comp

variable {X₁ : Type u₁} [Category.{v₁} X₁] [MonoidalCategory X₁]
  {X₂ : Type u₂} [Category.{v₂} X₂] [MonoidalCategory X₂]
  {X₃ : Type u₃} [Category.{v₃} X₃] [MonoidalCategory X₃]
  {Y₁ : Type u₄} [Category.{v₄} Y₁] {Y₂ : Type u₅} [Category.{v₅} Y₂]
  {Y₃ : Type u₆} [Category.{v₆} Y₃]
  {U₁ : X₁ ⥤ X₂} [U₁.Monoidal] {U₂ : X₂ ⥤ X₃} [U₂.Monoidal] {V₁ : Y₁ ⥤ Y₂} {V₂ : Y₂ ⥤ Y₃}

/-- A functor that commutes with left actions through `U₁`, followed by one that commutes
with left actions through `U₂`, commutes with left actions through `U₁ ⋙ U₂`. -/
def LeftLinearOver.comp [MonoidalLeftAction X₁ Y₁] [MonoidalLeftAction X₂ Y₂]
    [MonoidalLeftAction X₃ Y₃] (l₁ : LeftLinearOver U₁ V₁) (l₂ : LeftLinearOver U₂ V₂) :
    LeftLinearOver (U₁ ⋙ U₂) (V₁ ⋙ V₂) where
  iso x y := V₂.mapIso (l₁.iso x y) ≪≫ l₂.iso (U₁.obj x) (V₁.obj y)
  naturality_left f y := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← V₂.map_comp_assoc, l₁.naturality_left, V₂.map_comp_assoc, l₂.naturality_left]
  naturality_right x _ _ g := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← V₂.map_comp_assoc, l₁.naturality_right, V₂.map_comp_assoc, l₂.naturality_right]
  associativity x x' y := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_δ, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp]
    rw [← reassoc_of% (l₂.naturality_left (δ U₁ x x') (V₁.obj y)), l₂.associativity,
      ← V₂.map_comp_assoc, ← V₂.map_comp_assoc, Category.assoc, l₁.associativity,
      ← reassoc_of% (l₂.naturality_right (U₁.obj x) (l₁.iso x' y).hom)]
    simp only [Functor.map_comp, Category.assoc]
  unitality y := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_η, MonoidalLeftAction.comp_actionHomLeft]
    rw [← reassoc_of% (l₂.naturality_left (η U₁) (V₁.obj y)), l₂.unitality,
      ← V₂.map_comp, ← V₂.map_comp, l₁.unitality]

/-- A functor that commutes with right actions through `U₁`, followed by one that commutes
with right actions through `U₂`, commutes with right actions through `U₁ ⋙ U₂`. -/
def RightLinearOver.comp [MonoidalRightAction X₁ Y₁] [MonoidalRightAction X₂ Y₂]
    [MonoidalRightAction X₃ Y₃] (r₁ : RightLinearOver U₁ V₁) (r₂ : RightLinearOver U₂ V₂) :
    RightLinearOver (U₁ ⋙ U₂) (V₁ ⋙ V₂) where
  iso y x := V₂.mapIso (r₁.iso y x) ≪≫ r₂.iso (V₁.obj y) (U₁.obj x)
  naturality_left g x := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← V₂.map_comp_assoc, r₁.naturality_left, V₂.map_comp_assoc, r₂.naturality_left]
  naturality_right y _ _ f := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← V₂.map_comp_assoc, r₁.naturality_right, V₂.map_comp_assoc, r₂.naturality_right]
  associativity y x x' := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_δ, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.actionHomRight_comp]
    rw [← reassoc_of% (r₂.naturality_right (V₁.obj y) (δ U₁ x x')), r₂.associativity,
      ← V₂.map_comp_assoc, ← V₂.map_comp_assoc, Category.assoc, r₁.associativity,
      ← reassoc_of% (r₂.naturality_left (r₁.iso y x).hom (U₁.obj x'))]
    simp only [Functor.map_comp, Category.assoc]
  unitality y := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_η, MonoidalRightAction.actionHomRight_comp]
    rw [← reassoc_of% (r₂.naturality_right (V₁.obj y) (η U₁)), r₂.unitality,
      ← V₂.map_comp, ← V₂.map_comp, r₁.unitality]

end Comp

section OfIso

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]
  {U U' : X ⥤ W} [U.Monoidal] [U'.Monoidal] {V : Y ⥤ M}

/-- A monoidal natural isomorphism commutes with the comultiplications of the functors. -/
private theorem app_tensor_comp_δ (e : U ≅ U') [NatTrans.IsMonoidal e.hom] (x x' : X) :
    e.hom.app (x ⊗ x') ≫ δ U' x x' = δ U x x' ≫ (e.hom.app x ⊗ₘ e.hom.app x') := by
  rw [← cancel_epi (μ U x x'), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal natural isomorphism commutes with the counits of the functors. -/
private theorem app_unit_comp_η (e : U ≅ U') [NatTrans.IsMonoidal e.hom] :
    e.hom.app (𝟙_ X) ≫ η U' = η U := by
  rw [← cancel_epi (ε U), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

/-- A functor that commutes with left actions through `U` commutes with left actions
through every monoidal functor isomorphic to `U` by a monoidal natural isomorphism. -/
def LeftLinearOver.ofIso [MonoidalLeftAction X Y] [MonoidalLeftAction W M]
    (l : LeftLinearOver U V) (e : U ≅ U') [NatTrans.IsMonoidal e.hom] :
    LeftLinearOver U' V where
  iso x y := l.iso x y ≪≫
    { hom := e.hom.app x ⊵ₗ V.obj y
      inv := e.inv.app x ⊵ₗ V.obj y
      hom_inv_id := by
        rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id_app,
          MonoidalLeftAction.id_actionHomLeft]
      inv_hom_id := by
        rw [← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id_app,
          MonoidalLeftAction.id_actionHomLeft] }
  naturality_left f y := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (l.naturality_left f y), ← MonoidalLeftAction.comp_actionHomLeft,
      ← MonoidalLeftAction.comp_actionHomLeft, e.hom.naturality]
  naturality_right x _ _ g := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (l.naturality_right x g), MonoidalLeftAction.action_exchange]
  associativity x x' y := by
    simp only [Iso.trans_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    have key := MonoidalLeftAction.actionAssocIso_hom_naturality (e.hom.app x) (e.hom.app x')
      (𝟙 (V.obj y))
    simp only [MonoidalLeftAction.actionHom_id] at key
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, app_tensor_comp_δ,
      MonoidalLeftAction.comp_actionHomLeft_assoc, key, reassoc_of% (l.associativity x x' y),
      MonoidalLeftAction.actionHom_def, MonoidalLeftAction.action_exchange_assoc]
  unitality y := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, app_unit_comp_η, l.unitality]

/-- A functor that commutes with right actions through `U` commutes with right actions
through every monoidal functor isomorphic to `U` by a monoidal natural isomorphism. -/
def RightLinearOver.ofIso [MonoidalRightAction X Y] [MonoidalRightAction W M]
    (r : RightLinearOver U V) (e : U ≅ U') [NatTrans.IsMonoidal e.hom] :
    RightLinearOver U' V where
  iso y x := r.iso y x ≪≫
    { hom := V.obj y ⊴ᵣ e.hom.app x
      inv := V.obj y ⊴ᵣ e.inv.app x
      hom_inv_id := by
        rw [← MonoidalRightAction.actionHomRight_comp, Iso.hom_inv_id_app,
          MonoidalRightAction.actionHomRight_id]
      inv_hom_id := by
        rw [← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id_app,
          MonoidalRightAction.actionHomRight_id] }
  naturality_left g x := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (r.naturality_left g x), ← MonoidalRightAction.action_exchange]
  naturality_right y _ _ f := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (r.naturality_right y f), ← MonoidalRightAction.actionHomRight_comp,
      ← MonoidalRightAction.actionHomRight_comp, e.hom.naturality]
  associativity y x x' := by
    simp only [Iso.trans_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    have key := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 (V.obj y)) (e.hom.app x)
      (e.hom.app x')
    simp only [MonoidalRightAction.id_actionHom] at key
    rw [← MonoidalRightAction.actionHomRight_comp_assoc, app_tensor_comp_δ,
      MonoidalRightAction.actionHomRight_comp_assoc, key, reassoc_of% (r.associativity y x x'),
      MonoidalRightAction.actionHom_def', MonoidalRightAction.action_exchange_assoc]
  unitality y := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [← MonoidalRightAction.actionHomRight_comp_assoc, app_unit_comp_η, r.unitality]

end OfIso

section Bilinear

variable {A₁ A₂ A₃ B₁ B₂ B₃ Z₁ Z₂ Z₃ : Type u₁}
  [Category.{v₁} A₁] [MonoidalCategory A₁] [Category.{v₁} A₂] [MonoidalCategory A₂]
  [Category.{v₁} A₃] [MonoidalCategory A₃] [Category.{v₁} B₁] [MonoidalCategory B₁]
  [Category.{v₁} B₂] [MonoidalCategory B₂] [Category.{v₁} B₃] [MonoidalCategory B₃]
  [Category.{v₁} Z₁] [Category.{v₁} Z₂] [Category.{v₁} Z₃]
  [MonoidalLeftAction A₁ Z₁] [MonoidalRightAction B₁ Z₁] [BimoduleCategory A₁ B₁ Z₁]
  [MonoidalLeftAction A₂ Z₂] [MonoidalRightAction B₂ Z₂] [BimoduleCategory A₂ B₂ Z₂]
  [MonoidalLeftAction A₃ Z₃] [MonoidalRightAction B₃ Z₃] [BimoduleCategory A₃ B₃ Z₃]

/-- Compatible left and right linear structures on two composable functors between bimodule
categories compose to compatible structures. -/
theorem IsBilinearOver.comp {G : A₁ ⥤ A₂} [G.Monoidal] {G' : B₁ ⥤ B₂} [G'.Monoidal]
    {U : A₂ ⥤ A₃} [U.Monoidal] {U' : B₂ ⥤ B₃} [U'.Monoidal] {K : Z₁ ⥤ Z₂} {V : Z₂ ⥤ Z₃}
    {l₁ : LeftLinearOver G K} {r₁ : RightLinearOver G' K} {l₂ : LeftLinearOver U V}
    {r₂ : RightLinearOver U' V} (h₁ : IsBilinearOver l₁ r₁) (h₂ : IsBilinearOver l₂ r₂) :
    IsBilinearOver (l₁.comp l₂) (r₁.comp r₂) := by
  intro a z x
  simp only [LeftLinearOver.comp, RightLinearOver.comp, Functor.comp_obj, Functor.comp_map,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft]
  rw [← reassoc_of% (l₂.naturality_right (G.obj a) (r₁.iso z x).hom), ← V.map_comp_assoc,
    ← V.map_comp_assoc, Category.assoc, h₁ a z x]
  simp only [Functor.map_comp, Category.assoc]
  rw [h₂ (G.obj a) (K.obj z) (G'.obj x),
    reassoc_of% (r₂.naturality_left (l₁.iso a z).hom (G'.obj x))]

/-- Compatible left and right linear structures stay compatible when the functor of the left
action is replaced along a monoidal natural isomorphism. -/
theorem IsBilinearOver.ofIso_left {U U' : A₁ ⥤ A₂} [U.Monoidal] [U'.Monoidal] {T : B₁ ⥤ B₂}
    [T.Monoidal] {F : Z₁ ⥤ Z₂} {l : LeftLinearOver U F} {r : RightLinearOver T F}
    (h : IsBilinearOver l r) (e : U ≅ U') [NatTrans.IsMonoidal e.hom] :
    IsBilinearOver (l.ofIso e) r := by
  intro a z x
  have key := BimoduleCategory.middleAssocIso_hom_naturality (e.hom.app a) (𝟙 (F.obj z))
    (𝟙 (T.obj x))
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at key
  simp only [LeftLinearOver.ofIso, Iso.trans_hom, Category.assoc,
    MonoidalRightAction.comp_actionHomLeft]
  rw [← MonoidalLeftAction.action_exchange (e.hom.app a) (r.iso z x).hom,
    reassoc_of% (h a z x), key]

/-- Compatible left and right linear structures stay compatible when the functor of the
right action is replaced along a monoidal natural isomorphism. -/
theorem IsBilinearOver.ofIso_right {U : A₁ ⥤ A₂} [U.Monoidal] {T T' : B₁ ⥤ B₂} [T.Monoidal]
    [T'.Monoidal] {F : Z₁ ⥤ Z₂} {l : LeftLinearOver U F} {r : RightLinearOver T F}
    (h : IsBilinearOver l r) (e' : T ≅ T') [NatTrans.IsMonoidal e'.hom] :
    IsBilinearOver l (r.ofIso e') := by
  intro a z x
  have key := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (U.obj a)) (𝟙 (F.obj z))
    (e'.hom.app x)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
    MonoidalRightAction.id_actionHom, MonoidalLeftAction.id_actionHom] at key
  simp only [RightLinearOver.ofIso, Iso.trans_hom, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% (h a z x), ← key,
    ← MonoidalRightAction.action_exchange_assoc (l.iso a z).hom (e'.hom.app x)]

/-- Compatible left and right linear structures stay compatible when the two acting functors
are replaced along monoidal natural isomorphisms. -/
theorem IsBilinearOver.ofIso {U U' : A₁ ⥤ A₂} [U.Monoidal] [U'.Monoidal] {T T' : B₁ ⥤ B₂}
    [T.Monoidal] [T'.Monoidal] {F : Z₁ ⥤ Z₂} {l : LeftLinearOver U F}
    {r : RightLinearOver T F} (h : IsBilinearOver l r) (e : U ≅ U')
    [NatTrans.IsMonoidal e.hom] (e' : T ≅ T') [NatTrans.IsMonoidal e'.hom] :
    IsBilinearOver (l.ofIso e) (r.ofIso e') :=
  (h.ofIso_left e).ofIso_right e'

end Bilinear

end TensorCat
