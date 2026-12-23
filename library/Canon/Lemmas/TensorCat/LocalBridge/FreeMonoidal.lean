/-
The identification of the free local modules with the free modules is monoidal.
-/
import Canon.Lemmas.TensorCat.LocalBridge.Free

/-!
# The free local modules are the free modules, monoidally

Let `A` be a separable commutative algebra of a braided monoidal category `C` with
coequalizers preserved by the tensor product, and let the functor
`TensorCat.LocalMod.toProjMod hA` from the local `A`-modules to the retracts of free
`A`-modules carry a monoidal structure whose tensorators and unit morphism correspond, under
`TensorCat.LocalMod.ev`, to the projections `M ⊗ N ⟶ M ⊗_A N` and to the unit of `A`.  Then
the natural isomorphism `TensorCat.LocalMod.freeFunctorToProjModIso G h hA` between the free
local module functor along a monoidal functor `G`, followed by `toProjMod hA`, and the free
module functor on the values of `G` is monoidal
(`TensorCat.LocalMod.isMonoidal_freeFunctorToProjModIso_hom`).
-/

universe v v₁ u u₁

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- The morphism of free modules from the free module on `X` to the free module on a module
`M` given by a morphism `g : X ⟶ M` of `C` followed by the section of the action. -/
noncomputable def ofFreeHom (hA : IsSeparableAlgebra A) (M : LocalMod A) {X : C}
    (g : X ⟶ M.X) : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of M.X :=
  ⟨g ≫ sec hA M⟩

/-- The morphism of `C` of `ofFreeHom hA M g` is `g` followed by the section of the action. -/
@[simp] theorem ofFreeHom_hom (hA : IsSeparableAlgebra A) (M : LocalMod A) {X : C}
    (g : X ⟶ M.X) : (ofFreeHom hA M g).hom = g ≫ sec hA M := rfl

variable [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Moving a factor `A` to the right past a local module `N` and letting it act on `M ⊗_A N`
is letting it act on `M`. -/
theorem slide_tensorπ_act (M N : LocalMod A) :
    FreeMod.slide A M.X N.X ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act = M.act ▷ N.X ≫ tensorπ M N := by
  rw [tensorπ_act, tensorπ_condition, lact_eq_inv, FreeMod.slide]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- A composite of morphisms of free modules with values in the free module on `M ⊗ N`,
followed by the projection to `M ⊗_A N` and the action. -/
theorem comp_hom_tensorπ_act (M N : LocalMod A) {V W : FreeMod A} (ψ : V ⟶ W)
    (φ : W ⟶ FreeMod.of (M.X ⊗ N.X)) :
    (ψ ≫ φ).hom ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act =
      ψ.hom ≫ (φ.hom ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act) ▷ A ≫ (M ⊗ N).act := by
  have h := comp_hom_act (M ⊗ N) ψ (φ ≫ (FreeMod.inc (tensorπ M N) :
    (FreeMod.of (M.X ⊗ N.X) : FreeMod A) ⟶ FreeMod.of (M ⊗ N).X))
  rw [← Category.assoc ψ,
    FreeMod.comp_inc_hom (W := FreeMod.of (M.X ⊗ N.X)) (U := FreeMod.of (M ⊗ N).X) (ψ ≫ φ)
      (tensorπ M N),
    FreeMod.comp_inc_hom (W := FreeMod.of (M.X ⊗ N.X)) (U := FreeMod.of (M ⊗ N).X) φ
      (tensorπ M N)] at h
  simpa only [Category.assoc] using h

/-- The tensor product of the morphisms of free modules given by `g : X ⟶ M` and
`g' : Y ⟶ N`, followed by the projection to `M ⊗_A N` and the action, is `g ⊗ g'` followed by
the projection. -/
theorem tensorHom_ofFreeHom_hom_tensorπ_act (hA : IsSeparableAlgebra A) (M N : LocalMod A)
    {X Y : C} (g : X ⟶ M.X) (g' : Y ⟶ N.X) :
    (ofFreeHom hA M g ⊗ₘ ofFreeHom hA N g').hom ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act =
      (g ⊗ₘ g') ≫ tensorπ M N := by
  have h1 : ((FreeMod.of M.X : FreeMod A) ◁ ofFreeHom hA N g').hom ≫
      tensorπ M N ▷ A ≫ (M ⊗ N).act = M.X ◁ g' ≫ tensorπ M N := by
    rw [FreeMod.whiskerLeft_hom, ofFreeHom_hom, Category.assoc, tensorπ_act,
      Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Category.assoc, sec_act,
      Category.comp_id]
  have h2 : FreeMod.slide A M.X Y ≫ (M.X ◁ g' ≫ tensorπ M N) ▷ A ≫ (M ⊗ N).act =
      (M.X ⊗ A) ◁ g' ≫ M.act ▷ N.X ≫ tensorπ M N := by
    rw [comp_whiskerRight, Category.assoc, ← FreeMod.whiskerLeft_slide_assoc, slide_tensorπ_act]
  rw [FreeMod.tensorHom_eq, comp_hom_tensorπ_act, h1, FreeMod.whiskerRight_hom, ofFreeHom_hom]
  dsimp only
  rw [Category.assoc, h2, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    sec_act, Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc]

section Monoidal

variable (hA : IsSeparableAlgebra A) [(toProjMod hA).Monoidal]

/-- The tensor product of the morphisms from free modules given by `g : X ⟶ M` and
`g' : Y ⟶ N`, followed by the tensorator of `toProjMod hA`, corresponds to `g ⊗ g'` followed by
the projection to `M ⊗_A N`. -/
theorem ev_tensorHom_ofFree_comp_μ
    (hμ : ∀ M N : LocalMod A, ev hA (μ (toProjMod hA) M N) = tensorπ M N) (M N : LocalMod A)
    {X Y : C} (g : X ⟶ M.X) (g' : Y ⟶ N.X) :
    ev hA ((ofFree hA M g ⊗ₘ ofFree hA N g') ≫ μ (toProjMod hA) M N) =
      (g ⊗ₘ g') ≫ tensorπ M N := by
  rw [ev_comp, hμ]
  exact tensorHom_ofFreeHom_hom_tensorπ_act hA M N g g'

end Monoidal

section Functor

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (G : D ⥤ C) [G.Monoidal]
  (h : ∀ d, Centralize (G.obj d) A)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The tensorator of the free module functor on the values of `G` is that of `G`. -/
theorem μ_comp_free_f (X Y : D) :
    (μ (G ⋙ ProjMod.free A) X Y).f =
      (FreeMod.inc (μ G X Y) :
        (FreeMod.of (G.obj X ⊗ G.obj Y) : FreeMod A) ⟶ FreeMod.of (G.obj (X ⊗ Y))) := by
  change (𝟙 (FreeMod.of (G.obj X ⊗ G.obj Y) : FreeMod A) ≫ 𝟙 _) ≫ FreeMod.inc (μ G X Y) = _
  rw [Category.id_comp, Category.id_comp]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The unit morphism of the free module functor on the values of `G` is that of `G`. -/
theorem ε_comp_free_f :
    (ε (G ⋙ ProjMod.free A)).f =
      (FreeMod.inc (ε G) : (FreeMod.of (𝟙_ C) : FreeMod A) ⟶ FreeMod.of (G.obj (𝟙_ D))) := by
  change (𝟙 (FreeMod.of (𝟙_ C) : FreeMod A) ≫ 𝟙 _) ≫ FreeMod.inc (ε G) = _
  rw [Category.id_comp, Category.id_comp]

variable (hA : IsSeparableAlgebra A) [(toProjMod hA).Monoidal]

/-- **The free local modules are the free modules, monoidally.**  If the tensorators and the
unit morphism of a monoidal structure on `toProjMod hA` correspond to the projections
`M ⊗ N ⟶ M ⊗_A N` and to the unit of `A`, the natural isomorphism between the free local
module functor along a monoidal functor `G` followed by `toProjMod hA` and the free module
functor on the values of `G` is monoidal. -/
theorem isMonoidal_freeFunctorToProjModIso_hom
    (hμ : ∀ M N : LocalMod A, ev hA (μ (toProjMod hA) M N) = tensorπ M N)
    (hε : ev hA (ε (toProjMod hA)) = unitGen A) :
    NatTrans.IsMonoidal (freeFunctorToProjModIso G h hA).hom := by
  -- the two laws for the inverse isomorphism
  have hunit : ε (freeFunctor G h ⋙ toProjMod hA) =
      ε (G ⋙ ProjMod.free A) ≫ (freeFunctorToProjModIso G h hA).inv.app (𝟙_ D) := by
    apply toProjMod_hom_ext hA
    have hL : ev hA (ε (freeFunctor G h ⋙ toProjMod hA)) =
        unitGen A ≫ (ε (freeFunctor G h)).1 := by
      rw [Functor.LaxMonoidal.comp_ε, ev_comp_map, hε]
    have hR : ev hA (ε (G ⋙ ProjMod.free A) ≫
        (freeFunctorToProjModIso G h hA).inv.app (𝟙_ D)) =
        ε G ≫ freeFunctorGen G h (𝟙_ D) := by
      rw [ev_comp, ε_comp_free_f, FreeMod.inc_hom, freeFunctorToProjModIso_inv_app, ev_ofFree]
      exact (Category.assoc _ _ _).trans
        (congrArg (ε G ≫ ·) (unit_whiskerRight_act _ (freeFunctorGen G h (𝟙_ D))))
    rw [hL, hR]
    exact (NatTrans.IsMonoidal.unit (τ := freeUnit G h)).symm
  have htensor : ∀ X Y : D,
      ((freeFunctorToProjModIso G h hA).inv.app X ⊗ₘ
          (freeFunctorToProjModIso G h hA).inv.app Y) ≫
        μ (freeFunctor G h ⋙ toProjMod hA) X Y =
      μ (G ⋙ ProjMod.free A) X Y ≫ (freeFunctorToProjModIso G h hA).inv.app (X ⊗ Y) := by
    intro X Y
    apply toProjMod_hom_ext hA
    have hL : ev hA (((freeFunctorToProjModIso G h hA).inv.app X ⊗ₘ
          (freeFunctorToProjModIso G h hA).inv.app Y) ≫
        μ (freeFunctor G h ⋙ toProjMod hA) X Y) =
        ((freeFunctorGen G h X ⊗ₘ freeFunctorGen G h Y) ≫
          tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y)) ≫
            (μ (freeFunctor G h) X Y).1 := by
      rw [Functor.LaxMonoidal.comp_μ, ← Category.assoc, ev_comp_map]
      exact congrArg (· ≫ (μ (freeFunctor G h) X Y).1)
        (ev_tensorHom_ofFree_comp_μ hA hμ _ _ _ _)
    have hR : ev hA (μ (G ⋙ ProjMod.free A) X Y ≫
        (freeFunctorToProjModIso G h hA).inv.app (X ⊗ Y)) =
        μ G X Y ≫ freeFunctorGen G h (X ⊗ Y) := by
      rw [ev_comp, μ_comp_free_f, FreeMod.inc_hom, freeFunctorToProjModIso_inv_app, ev_ofFree]
      exact (Category.assoc _ _ _).trans
        (congrArg (μ G X Y ≫ ·) (unit_whiskerRight_act _ (freeFunctorGen G h (X ⊗ Y))))
    rw [hL, hR]
    exact (Category.assoc _ _ _).trans
      (NatTrans.IsMonoidal.tensor (τ := freeUnit G h) X Y).symm
  refine ⟨?_, fun X Y => ?_⟩
  · rw [hunit, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · have h1 : ((freeFunctorToProjModIso G h hA).hom.app X ⊗ₘ
          (freeFunctorToProjModIso G h hA).hom.app Y) ≫
        ((freeFunctorToProjModIso G h hA).inv.app X ⊗ₘ
          (freeFunctorToProjModIso G h hA).inv.app Y) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app, id_tensorHom_id]
    calc μ (freeFunctor G h ⋙ toProjMod hA) X Y ≫
          (freeFunctorToProjModIso G h hA).hom.app (X ⊗ Y)
        = (((freeFunctorToProjModIso G h hA).hom.app X ⊗ₘ
              (freeFunctorToProjModIso G h hA).hom.app Y) ≫
            ((freeFunctorToProjModIso G h hA).inv.app X ⊗ₘ
              (freeFunctorToProjModIso G h hA).inv.app Y)) ≫
            μ (freeFunctor G h ⋙ toProjMod hA) X Y ≫
              (freeFunctorToProjModIso G h hA).hom.app (X ⊗ Y) := by
          rw [h1, Category.id_comp]
      _ = ((freeFunctorToProjModIso G h hA).hom.app X ⊗ₘ
            (freeFunctorToProjModIso G h hA).hom.app Y) ≫ μ (G ⋙ ProjMod.free A) X Y := by
          rw [Category.assoc, reassoc_of% htensor X Y, Iso.inv_hom_id_app]
          exact congrArg (_ ≫ ·) (Category.comp_id _)

end Functor

end LocalMod

end TensorCat
