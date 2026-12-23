import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition
import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Transport
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Linear functors: composites and horizontal composites of bimodules

Linearity along monoidal functors composes and passes along monoidal natural isomorphisms. The
pairing of a horizontal composite of centred bimodules is linear, pairs acting componentwise.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u u₁ u₂ u₃ u₄ u₅ u₆ u₇

/-- A monoidal isomorphism respects the comparisons of tensor products, read backwards. -/
theorem monoidalIso_δ {W : Type u₁} [Category.{v} W] [MonoidalCategory W]
    {T : Type u₂} [Category.{u₇} T] [MonoidalCategory T] {F G : W ⥤ T} [F.Monoidal] [G.Monoidal]
    (σ : F ≅ G) [NatTrans.IsMonoidal σ.hom] (x y : W) :
    σ.hom.app (x ⊗ y) ≫ δ G x y = δ F x y ≫ (σ.hom.app x ⊗ₘ σ.hom.app y) := by
  rw [← cancel_epi (μ F x y), ← Category.assoc, NatTrans.IsMonoidal.tensor]
  simp

namespace BimoduleMapAlong

variable {W₁ : Type u₁} [Category.{v} W₁] [MonoidalCategory W₁]
  {T₁ : Type u₂} [Category.{v} T₁] [MonoidalCategory T₁]
  {W₂ : Type u₃} [Category.{v} W₂] [MonoidalCategory W₂]
  {T₂ : Type u₄} [Category.{v} T₂] [MonoidalCategory T₂]
  {Ψ : W₁ ⥤ T₁} [Ψ.Monoidal] {Φ : W₂ ⥤ T₂} [Φ.Monoidal]
  {X : Type u₅} [Category.{v} X] [MonoidalLeftAction W₁ X] [MonoidalRightAction W₂ X]
  {M : Type u₆} [Category.{v} M] [MonoidalLeftAction T₁ M] [MonoidalRightAction T₂ M]
  {J : X ⥤ M} {χ : ∀ (x : W₁) (c : X) (w : W₂), (x ⊙ₗ c) ⊙ᵣ w ≅ x ⊙ₗ (c ⊙ᵣ w)}
  {χ' : ∀ (x : T₁) (m : M) (t : T₂), (x ⊙ₗ m) ⊙ᵣ t ≅ x ⊙ₗ (m ⊙ᵣ t)}

/-- Linear functors compose. -/
def comp {V₁ : Type u} [Category.{v} V₁] [MonoidalCategory V₁]
    {V₂ : Type u₇} [Category.{v} V₂] [MonoidalCategory V₂]
    {Ψ₀ : V₁ ⥤ W₁} [Ψ₀.Monoidal] {Φ₀ : V₂ ⥤ W₂} [Φ₀.Monoidal]
    {X₀ : Type u₅} [Category.{v} X₀] [MonoidalLeftAction V₁ X₀] [MonoidalRightAction V₂ X₀]
    {J₀ : X₀ ⥤ X} {χ₀ : ∀ (x : V₁) (c : X₀) (w : V₂), (x ⊙ₗ c) ⊙ᵣ w ≅ x ⊙ₗ (c ⊙ᵣ w)}
    (I₀ : BimoduleMapAlong Ψ₀ Φ₀ J₀ χ₀ χ) (I : BimoduleMapAlong Ψ Φ J χ χ') :
    BimoduleMapAlong (Ψ₀ ⋙ Ψ) (Φ₀ ⋙ Φ) (J₀ ⋙ J) χ₀ χ' where
  left x c := I.left (Ψ₀.obj x) (J₀.obj c) ≪≫ J.mapIso (I₀.left x c)
  right c w := I.right (J₀.obj c) (Φ₀.obj w) ≪≫ J.mapIso (I₀.right c w)
  left_natural_left f c := by
    simp [reassoc_of% (I.left_natural_left (Ψ₀.map f) (J₀.obj c)), ← Functor.map_comp,
      I₀.left_natural_left]
  left_natural_right x _ _ g := by
    simp [reassoc_of% (I.left_natural_right (Ψ₀.obj x) (J₀.map g)), ← Functor.map_comp,
      I₀.left_natural_right]
  right_natural_right c _ _ f := by
    simp [reassoc_of% (I.right_natural_right (J₀.obj c) (Φ₀.map f)), ← Functor.map_comp,
      I₀.right_natural_right]
  right_natural_left g w := by
    simp [reassoc_of% (I.right_natural_left (J₀.map g) (Φ₀.obj w)), ← Functor.map_comp,
      I₀.right_natural_left]
  left_assoc x x' c := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_obj, Functor.comp_map,
      Functor.OplaxMonoidal.comp_δ, Category.assoc, ← Functor.map_comp, I₀.left_assoc,
      MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp]
    simp only [Functor.map_comp]
    rw [← reassoc_of% (I.left_natural_left (δ Ψ₀ x x') (J₀.obj c)),
      reassoc_of% (I.left_assoc (Ψ₀.obj x) (Ψ₀.obj x') (J₀.obj c)),
      reassoc_of% (I.left_natural_right (Ψ₀.obj x) (I₀.left x' c).hom)]
  right_assoc c w w' := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_obj, Functor.comp_map,
      Functor.OplaxMonoidal.comp_δ, Category.assoc, ← Functor.map_comp, I₀.right_assoc,
      MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp]
    simp only [Functor.map_comp]
    rw [← reassoc_of% (I.right_natural_right (J₀.obj c) (δ Φ₀ w w')),
      reassoc_of% (I.right_assoc (J₀.obj c) (Φ₀.obj w) (Φ₀.obj w')),
      reassoc_of% (I.right_natural_left (I₀.right c w).hom (Φ₀.obj w'))]
  left_right x c w := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_obj, Functor.comp_map,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [reassoc_of% (I.right_natural_left (I₀.left x c).hom (Φ₀.obj w)),
      reassoc_of% (I.left_natural_right (Ψ₀.obj x) (I₀.right c w).hom), ← Functor.map_comp,
      ← Functor.map_comp, I₀.left_right, Functor.map_comp,
      reassoc_of% (I.left_right (Ψ₀.obj x) (J₀.obj c) (Φ₀.obj w))]
    simp

/-- Linearity passes along monoidal isomorphisms of the functors. -/
def ofIso {k : Type w} [CommRing k] [Preadditive T₁] [Linear k T₁] [Preadditive T₂] [Linear k T₂]
    [Preadditive M] [Linear k M] [BimoduleCategory k T₁ T₂ M]
    (I : BimoduleMapAlong Ψ Φ J χ (BimoduleCategory.middle k)) {Ψ' : W₁ ⥤ T₁} [Ψ'.Monoidal]
        {Φ' : W₂ ⥤ T₂} [Φ'.Monoidal]
    (σ : Ψ' ≅ Ψ) [NatTrans.IsMonoidal σ.hom] (τ : Φ' ≅ Φ) [NatTrans.IsMonoidal τ.hom] :
    BimoduleMapAlong Ψ' Φ' J χ (BimoduleCategory.middle k) where
  left x c := (MonoidalLeftAction.actionRight T₁ (J.obj c)).mapIso (σ.app x) ≪≫ I.left x c
  right c w := (MonoidalRightAction.actionLeft T₂ (J.obj c)).mapIso (τ.app w) ≪≫ I.right c w
  left_natural_left {x x'} f c := by
    change Ψ'.map f ⊵ₗ J.obj c ≫ σ.hom.app x' ⊵ₗ J.obj c ≫ (I.left x' c).hom =
      (σ.hom.app x ⊵ₗ J.obj c ≫ (I.left x c).hom) ≫ J.map (f ⊵ₗ c)
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, σ.hom.naturality,
      MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, I.left_natural_left]
  left_natural_right x {c c'} g := by
    change Ψ'.obj x ⊴ₗ J.map g ≫ σ.hom.app x ⊵ₗ J.obj c' ≫ (I.left x c').hom =
      (σ.hom.app x ⊵ₗ J.obj c ≫ (I.left x c).hom) ≫ J.map (x ⊴ₗ g)
    rw [MonoidalLeftAction.action_exchange_assoc, Category.assoc, I.left_natural_right]
  right_natural_right c {w w'} f := by
    change J.obj c ⊴ᵣ Φ'.map f ≫ J.obj c ⊴ᵣ τ.hom.app w' ≫ (I.right c w').hom =
      (J.obj c ⊴ᵣ τ.hom.app w ≫ (I.right c w).hom) ≫ J.map (c ⊴ᵣ f)
    rw [← MonoidalRightAction.actionHomRight_comp_assoc, τ.hom.naturality,
      MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc, I.right_natural_right]
  right_natural_left {c c'} g w := by
    change J.map g ⊵ᵣ Φ'.obj w ≫ J.obj c' ⊴ᵣ τ.hom.app w ≫ (I.right c' w).hom =
      (J.obj c ⊴ᵣ τ.hom.app w ≫ (I.right c w).hom) ≫ J.map (g ⊵ᵣ w)
    rw [← MonoidalRightAction.action_exchange_assoc, Category.assoc, I.right_natural_left]
  left_assoc x x' c := by
    change (σ.hom.app (x ⊗ x') ⊵ₗ J.obj c ≫ (I.left (x ⊗ x') c).hom) ≫ J.map (αₗ x x' c).hom =
      δ Ψ' x x' ⊵ₗ J.obj c ≫ (αₗ (Ψ'.obj x) (Ψ'.obj x') (J.obj c)).hom ≫
        Ψ'.obj x ⊴ₗ (σ.hom.app x' ⊵ₗ J.obj c ≫ (I.left x' c).hom) ≫
          σ.hom.app x ⊵ₗ J.obj (x' ⊙ₗ c) ≫ (I.left x (x' ⊙ₗ c)).hom
    rw [Category.assoc, I.left_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      monoidalIso_δ σ, MonoidalLeftAction.comp_actionHomLeft_assoc, tensorHom_def,
      MonoidalLeftAction.comp_actionHomLeft_assoc,
      MonoidalLeftAction.whiskerLeft_actionHomLeft_assoc,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← MonoidalLeftAction.action_exchange_assoc, ← MonoidalLeftAction.action_exchange_assoc]
  right_assoc c w w' := by
    change (J.obj c ⊴ᵣ τ.hom.app (w ⊗ w') ≫ (I.right c (w ⊗ w')).hom) ≫ J.map (αᵣ c w w').hom =
      J.obj c ⊴ᵣ δ Φ' w w' ≫ (αᵣ (J.obj c) (Φ'.obj w) (Φ'.obj w')).hom ≫
        (J.obj c ⊴ᵣ τ.hom.app w ≫ (I.right c w).hom) ⊵ᵣ Φ'.obj w' ≫
          J.obj (c ⊙ᵣ w) ⊴ᵣ τ.hom.app w' ≫ (I.right (c ⊙ᵣ w) w').hom
    rw [Category.assoc, I.right_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
      monoidalIso_δ τ, MonoidalRightAction.actionHomRight_comp_assoc, tensorHom_def,
      MonoidalRightAction.actionHomRight_comp_assoc,
      MonoidalRightAction.actionHomRight_whiskerRight_assoc,
      MonoidalRightAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [MonoidalRightAction.action_exchange_assoc]
  left_right x c w := by
    change (σ.hom.app x ⊵ₗ J.obj c ≫ (I.left x c).hom) ⊵ᵣ Φ'.obj w ≫
        (J.obj (x ⊙ₗ c) ⊴ᵣ τ.hom.app w ≫ (I.right (x ⊙ₗ c) w).hom) ≫ J.map (χ x c w).hom =
      (BimoduleCategory.middle k (Ψ'.obj x) (J.obj c) (Φ'.obj w)).hom ≫
        Ψ'.obj x ⊴ₗ (J.obj c ⊴ᵣ τ.hom.app w ≫ (I.right c w).hom) ≫
          σ.hom.app x ⊵ₗ J.obj (c ⊙ᵣ w) ≫ (I.left x (c ⊙ᵣ w)).hom
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [← MonoidalRightAction.action_exchange_assoc, ← MonoidalRightAction.action_exchange_assoc,
      I.left_right, reassoc_of% (BimoduleCategory.middle_naturality_left (k := k)
        (σ.hom.app x) (J.obj c) (Φ.obj w)),
      reassoc_of% (BimoduleCategory.middle_naturality_right (k := k) (Ψ'.obj x) (J.obj c)
        (τ.hom.app w)),
      reassoc_of% (MonoidalLeftAction.action_exchange (σ.hom.app x) (I.right c w).hom)]

end BimoduleMapAlong

section

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}

/-- The pairing of a horizontal composite is linear, pairs acting componentwise. -/
noncomputable def HorizontalComposition.linearAlong (n : HorizontalComposition γ γ' M N Z) :
    letI := prodLeftAction C₁.carrier C₂.carrier M.carrier N.carrier
    letI : MonoidalRightAction (D₁.carrier × D₂.carrier) (M.carrier × N.carrier) :=
      prodRightAction D₁.carrier D₂.carrier
    BimoduleMapAlong γ.proj γ'.proj (Functor.uncurry.obj n.toFunctor)
      (fun p m q ↦ Iso.prod (BimoduleCategory.middle k p.1 m.1 q.1)
        (BimoduleCategory.middle k p.2 m.2 q.2))
      (BimoduleCategory.middle k) :=
  letI := prodLeftAction C₁.carrier C₂.carrier M.carrier N.carrier
  letI : MonoidalRightAction (D₁.carrier × D₂.carrier) (M.carrier × N.carrier) :=
    prodRightAction D₁.carrier D₂.carrier
  { left := fun p m ↦ n.leftIso p m.1 m.2
    right := fun m q ↦ n.rightIso m.1 m.2 q
    left_natural_left := fun {p p'} f m ↦ by
      have h := n.leftIso_naturality f (𝟙 m.1) (𝟙 m.2)
      simp at h ⊢
      exact h
    left_natural_right := fun p {m m'} g ↦ by
      have h := n.leftIso_naturality (𝟙 p) g.1 g.2
      simp at h ⊢
      exact h
    right_natural_right := fun m {q q'} f ↦ by
      have h := n.rightIso_naturality (𝟙 m.1) (𝟙 m.2) f
      simp at h ⊢
      exact h
    right_natural_left := fun {m m'} g q ↦ by
      have h := n.rightIso_naturality g.1 g.2 (𝟙 q)
      simp at h ⊢
      exact h
    left_assoc := fun p p' m ↦ n.leftIso_assoc p p' m.1 m.2
    right_assoc := fun m q q' ↦ n.rightIso_assoc m.1 m.2 q q'
    left_right := fun p m q ↦ n.actions_commute p m.1 m.2 q }

end

end Canon
