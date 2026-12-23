import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Descent
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors into the Drinfeld centre given along a monoidal functor

In the setting of `Canon.ExtendsAlong`, a monoidal functor from `X` to the Drinfeld centre of `E`
whose underlying functor extends to a member of `S` extends to a monoidal functor from `P` to the
centre: the half-braidings extend as they are isomorphisms between members of `S`. It is braided
as soon as it is so along `box`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v₁ v₂ u u₁ u₂

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  {box : X ⥤ P} [box.Monoidal] {F : X ⥤ DrinfeldCenter E} [F.Monoidal]
  {W : ∀ ⦃x y : X⦄, (box.obj x ⟶ box.obj y) → Prop} {S : ObjectProperty (P ⥤ E)}

section

variable {A A' B B' : E}

/-- A half-braiding transported along an isomorphism. -/
def conjHalfBraiding (s : B ≅ A) (h : HalfBraiding A) : HalfBraiding B where
  β U := whiskerRightIso s U ≪≫ h.β U ≪≫ whiskerLeftIso U s.symm
  monoidal U U' := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, h.monoidal,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc U
      (s.inv ▷ U'), ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, associator_inv_naturality_left_assoc,
      associator_inv_naturality_right]
  naturality {U U'} f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [whisker_exchange_assoc, h.naturality_assoc, whisker_exchange]

/-- Morphisms crossing two half-braidings cross the transported ones. -/
theorem conjHalfBraiding_comm (s : B ≅ A) (s' : B' ≅ A') (h : HalfBraiding A)
    (h' : HalfBraiding A') {f : A ⟶ A'} {g : B ⟶ B'} (hg : g ≫ s'.hom = s.hom ≫ f) (U : E)
    (hf : f ▷ U ≫ (h'.β U).hom = (h.β U).hom ≫ U ◁ f) :
    g ▷ U ≫ ((conjHalfBraiding s' h').β U).hom = ((conjHalfBraiding s h).β U).hom ≫ U ◁ g := by
  have hg' : f ≫ s'.inv = s.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc]
  simp only [conjHalfBraiding, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hg, comp_whiskerRight_assoc, reassoc_of% hf,
    ← MonoidalCategory.whiskerLeft_comp, hg', MonoidalCategory.whiskerLeft_comp]

/-- The isomorphism crosses the transported half-braiding. -/
theorem conjHalfBraiding_hom (s : B ≅ A) (h : HalfBraiding A) (U : E) :
    ((conjHalfBraiding s h).β U).hom ≫ U ◁ s.hom = s.hom ▷ U ≫ (h.β U).hom := by
  simp [conjHalfBraiding, ← MonoidalCategory.whiskerLeft_comp]

/-- The inverse isomorphism crosses the transported half-braiding. -/
theorem conjHalfBraiding_inv (s : B ≅ A) (h : HalfBraiding A) (U : E) :
    s.inv ▷ U ≫ ((conjHalfBraiding s h).β U).hom = (h.β U).hom ≫ U ◁ s.inv := by
  simp [conjHalfBraiding, ← comp_whiskerRight_assoc]

omit [MonoidalCategory E] in
/-- A morphism followed by two isomorphisms is recovered from the composite. -/
private theorem eq_comp_inv_inv {C : E} {g : A ⟶ B} (s : B ≅ C) (t : C ≅ A') {m : A ⟶ A'}
    (h : g ≫ s.hom ≫ t.hom = m) : g = m ≫ t.inv ≫ s.inv := by
  simp [← h]

/-- Crossing a half-braiding and then applying natural morphisms is natural. -/
private theorem crossing_naturality {g : A ⟶ A'} {g' : B ⟶ B'} {U : E} {b : A ⊗ U ⟶ U ⊗ A}
    {b' : A' ⊗ U ⟶ U ⊗ A'} {m : A ⟶ B} {m' : A' ⟶ B'} (hc : g ▷ U ≫ b' = b ≫ U ◁ g)
    (hm : g ≫ m' = m ≫ g') : g ▷ U ≫ b' ≫ U ◁ m' = (b ≫ U ◁ m) ≫ U ◁ g' := by
  rw [reassoc_of% hc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hm,
    MonoidalCategory.whiskerLeft_comp]

end

/-- A monoidal functor into the centre whose underlying functor extends along `box` extends. -/
theorem ExtendsAlong.exists_centerFunctor (hS : ExtendsAlong box W S) {G : P ⥤ E} (hG : S G)
    (a : box ⋙ G ≅ F ⋙ DrinfeldCenter.forget E)
    (hW₁ : ∀ ⦃x x'⦄ (f : box.obj x ⟶ box.obj x') (y : X), W f →
      G.map (δ box x y ≫ f ▷ box.obj y ≫ μ box x' y) ≫ a.hom.app (x' ⊗ y) =
        a.hom.app (x ⊗ y) ≫ δ (F ⋙ DrinfeldCenter.forget E) x y ≫
          (a.inv.app x ≫ G.map f ≫ a.hom.app x') ▷ (F.obj y).1 ≫
            μ (F ⋙ DrinfeldCenter.forget E) x' y)
    (hW₂ : ∀ ⦃x x'⦄ (f : box.obj x ⟶ box.obj x') (y : X), W f →
      G.map (δ box y x ≫ box.obj y ◁ f ≫ μ box y x') ≫ a.hom.app (y ⊗ x') =
        a.hom.app (y ⊗ x) ≫ δ (F ⋙ DrinfeldCenter.forget E) y x ≫
          (F.obj y).1 ◁ (a.inv.app x ≫ G.map f ≫ a.hom.app x') ≫
            μ (F ⋙ DrinfeldCenter.forget E) y x')
    (hW₃ : ∀ ⦃x x'⦄ (f : box.obj x ⟶ box.obj x') (U : E), W f →
      (a.inv.app x ≫ G.map f ≫ a.hom.app x') ▷ U ≫ ((F.obj x').2.β U).hom =
        ((F.obj x).2.β U).hom ≫ U ◁ (a.inv.app x ≫ G.map f ≫ a.hom.app x')) :
    ∃ (H : P ⥤ DrinfeldCenter E) (_ : H.Monoidal) (θ : box ⋙ H ≅ F),
      NatTrans.IsMonoidal θ.hom ∧ S (H ⋙ DrinfeldCenter.forget E) := by
  have ha : ∀ {x y : X} (f : x ⟶ y),
      G.map (box.map f) ≫ a.hom.app y = a.hom.app x ≫ (F.map f).f := fun f ↦ a.hom.naturality f
  let Y : ∀ x, HalfBraiding (G.obj (box.obj x)) := fun x ↦
    conjHalfBraiding (a.app x) (F.obj x).2
  choose h hh using fun U ↦ hS.exists_natIso (hS.comp_tensorRight U hG) (hS.comp_tensorLeft U hG)
    (NatIso.ofComponents (fun x ↦ (Y x).β U) fun {x y} f ↦
      conjHalfBraiding_comm (a.app x) (a.app y) _ _ (ha f) U ((F.map f).comm U))
    (fun x x' f hf ↦ conjHalfBraiding_comm (a.app x) (a.app x') _ _
      (show G.map f ≫ a.hom.app x' = a.hom.app x ≫ a.inv.app x ≫ G.map f ≫ a.hom.app x' from
        (a.hom_inv_id_app_assoc x _).symm)
      U (hW₃ f U hf))
  have hb : ∀ U x, (h U).hom.app (box.obj x) = ((Y x).β U).hom := hh
  have hnat : ∀ U {p q : P} (u : p ⟶ q),
      G.map u ▷ U ≫ (h U).hom.app q = (h U).hom.app p ≫ U ◁ G.map u :=
    fun U _ _ u ↦ (h U).hom.naturality u
  let Z : P → DrinfeldCenter E := fun p ↦ ⟨G.obj p,
    { β := fun U ↦ (h U).app p
      monoidal := fun U U' ↦ hS.app_eq (hS.comp_tensorRight (U ⊗ U') hG)
        (hS.comp_tensorLeft (U ⊗ U') hG) (fun p ↦ (h (U ⊗ U')).hom.app p)
        (fun p ↦ (α_ _ _ _).inv ≫ (h U).hom.app p ▷ U' ≫ (α_ _ _ _).hom ≫
          U ◁ (h U').hom.app p ≫ (α_ _ _ _).inv)
        (fun u ↦ (h (U ⊗ U')).hom.naturality u)
        (fun {p q} u ↦ by
          change G.map u ▷ (U ⊗ U') ≫ (α_ _ _ _).inv ≫ _ = _ ≫ (U ⊗ U') ◁ G.map u
          simp only [Category.assoc]
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hnat,
            comp_whiskerRight_assoc, associator_naturality_middle_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, hnat,
            MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right])
        (fun x ↦ by
          rw [hb, hb, hb]
          exact (Y x).monoidal U U') p
      naturality := fun {U U'} f ↦ hS.app_eq (hS.comp_tensorRight U hG)
        (hS.comp_tensorLeft U' hG) (fun p ↦ G.obj p ◁ f ≫ (h U').hom.app p)
        (fun p ↦ (h U).hom.app p ≫ f ▷ G.obj p)
        (fun {p q} u ↦ by
          change G.map u ▷ U ≫ _ ≫ _ = (_ ≫ _) ≫ U' ◁ G.map u
          rw [← whisker_exchange_assoc, hnat, Category.assoc])
        (fun {p q} u ↦ by
          change G.map u ▷ U ≫ _ ≫ _ = (_ ≫ _) ≫ U' ◁ G.map u
          rw [reassoc_of% hnat, Category.assoc, whisker_exchange])
        (fun x ↦ by
          rw [hb, hb]
          exact (Y x).naturality f) p }⟩
  let H : P ⥤ DrinfeldCenter E :=
    { obj := Z
      map := fun u ↦ ⟨G.map u, fun U ↦ hnat U u⟩
      map_id := fun p ↦ DrinfeldCenter.hom_ext (G.map_id p)
      map_comp := fun u v ↦ DrinfeldCenter.hom_ext (G.map_comp u v) }
  let θ : box ⋙ H ≅ F := NatIso.ofComponents
    (fun x ↦
      { hom := ⟨a.hom.app x, fun U ↦ (show a.hom.app x ▷ U ≫ ((F.obj x).2.β U).hom =
            (h U).hom.app (box.obj x) ≫ U ◁ a.hom.app x by
          rw [hb]
          exact (conjHalfBraiding_hom (a.app x) (F.obj x).2 U).symm)⟩
        inv := ⟨a.inv.app x, fun U ↦ (show a.inv.app x ▷ U ≫ (h U).hom.app (box.obj x) =
            ((F.obj x).2.β U).hom ≫ U ◁ a.inv.app x by
          rw [hb]
          exact conjHalfBraiding_inv (a.app x) (F.obj x).2 U)⟩
        hom_inv_id := DrinfeldCenter.hom_ext (a.hom_inv_id_app x)
        inv_hom_id := DrinfeldCenter.hom_ext (a.inv_hom_id_app x) })
    fun f ↦ DrinfeldCenter.hom_ext (ha f)
  obtain ⟨_, hμ₀, hε₀⟩ := hS.exists_monoidal hG a hW₁ hW₂
  have hμ : ∀ x y, μ G (box.obj x) (box.obj y) ≫ G.map (μ box x y) ≫ a.hom.app (x ⊗ y) =
      (a.hom.app x ⊗ₘ a.hom.app y) ≫ (μ F x y).f := fun x y ↦
    (hμ₀ x y).trans (congrArg _ (Category.id_comp _))
  have hε : ε G ≫ G.map (ε box) ≫ a.hom.app (𝟙_ X) = (ε F).f :=
    hε₀.trans (Category.id_comp _)
  have hμ' : ∀ x y, μ G (box.obj x) (box.obj y) =
      (((θ.hom.app x ⊗ₘ θ.hom.app y) ≫ μ F x y ≫ θ.inv.app (x ⊗ y) ≫
        H.map (δ box x y) :) : H.obj (box.obj x) ⊗ H.obj (box.obj y) ⟶
          H.obj (box.obj x ⊗ box.obj y)).f := fun x y ↦ by
    exact (eq_comp_inv_inv (G.mapIso (Functor.Monoidal.μIso box x y)) (a.app (x ⊗ y))
      (hμ x y)).trans (Category.assoc _ _ _)
  have μcomm : ∀ p q U, μ G p q ▷ U ≫ (h U).hom.app (p ⊗ q) =
      ((H.obj p ⊗ H.obj q).2.β U).hom ≫ U ◁ μ G p q := by
    have e₁ : ∀ p y U, μ G p (box.obj y) ▷ U ≫ (h U).hom.app (p ⊗ box.obj y) =
        ((H.obj p ⊗ H.obj (box.obj y)).2.β U).hom ≫ U ◁ μ G p (box.obj y) := fun p y U ↦
      hS.app_eq (hS.comp_tensorRight U (hS.comp_tensorRight (G.obj (box.obj y)) hG))
        (hS.tensorRight_comp (box.obj y) (hS.comp_tensorLeft U hG))
        (fun p ↦ μ G p (box.obj y) ▷ U ≫ (h U).hom.app (p ⊗ box.obj y))
        (fun p ↦ ((H.obj p ⊗ H.obj (box.obj y)).2.β U).hom ≫ U ◁ μ G p (box.obj y))
        (fun {p q} u ↦ by
          change (G.map u ▷ _) ▷ U ≫ _ ≫ _ = (_ ≫ _) ≫ U ◁ G.map (u ▷ _)
          rw [← comp_whiskerRight_assoc, μ_natural_left, comp_whiskerRight_assoc, hnat,
            Category.assoc])
        (fun {p q} u ↦ by
          change (G.map u ▷ _) ▷ U ≫ _ ≫ _ = (_ ≫ _) ≫ U ◁ G.map (u ▷ _)
          exact crossing_naturality ((H.map u ▷ H.obj (box.obj y)).comm U)
            (μ_natural_left G u (box.obj y)))
        (fun x ↦ by
          change μ G (box.obj x) (box.obj y) ▷ U ≫ _ = _ ≫ U ◁ μ G (box.obj x) (box.obj y)
          rw [hμ']
          exact Center.Hom.comm _ U) p
    exact fun p q U ↦
      hS.app_eq (hS.comp_tensorRight U (hS.comp_tensorLeft (G.obj p) hG))
        (hS.tensorLeft_comp p (hS.comp_tensorLeft U hG))
        (fun q ↦ μ G p q ▷ U ≫ (h U).hom.app (p ⊗ q))
        (fun q ↦ ((H.obj p ⊗ H.obj q).2.β U).hom ≫ U ◁ μ G p q)
        (fun {q q'} u ↦ by
          change (_ ◁ G.map u) ▷ U ≫ _ ≫ _ = (_ ≫ _) ≫ U ◁ G.map (_ ◁ u)
          rw [← comp_whiskerRight_assoc, μ_natural_right, comp_whiskerRight_assoc, hnat,
            Category.assoc])
        (fun {q q'} u ↦ by
          change (_ ◁ G.map u) ▷ U ≫ _ ≫ _ = (_ ≫ _) ≫ U ◁ G.map (_ ◁ u)
          exact crossing_naturality ((H.obj p ◁ H.map u).comm U) (μ_natural_right G p u))
        (fun y ↦ e₁ p y U) q
  have εcomm : ∀ U, ε G ▷ U ≫ (h U).hom.app (𝟙_ P) =
      ((𝟙_ (DrinfeldCenter E)).2.β U).hom ≫ U ◁ ε G := fun U ↦ by
    have e : ε G =
        ((ε F ≫ θ.inv.app (𝟙_ X) ≫ H.map (η box) :) : 𝟙_ _ ⟶ H.obj (𝟙_ P)).f := by
      exact eq_comp_inv_inv (G.mapIso (Functor.Monoidal.εIso box)) (a.app (𝟙_ X)) hε
    rw [e]
    exact Center.Hom.comm _ U
  let μH : ∀ p q, H.obj p ⊗ H.obj q ⟶ H.obj (p ⊗ q) := fun p q ↦ ⟨μ G p q, μcomm p q⟩
  let εH : 𝟙_ _ ⟶ H.obj (𝟙_ P) := ⟨ε G, εcomm⟩
  have : ∀ p q, IsIso (μH p q) := fun p q ↦
    have : IsIso ((DrinfeldCenter.forget E).map (μH p q)) :=
      inferInstanceAs (IsIso (μ G p q))
    isIso_of_reflects_iso _ (DrinfeldCenter.forget E)
  have : IsIso εH :=
    have : IsIso ((DrinfeldCenter.forget E).map εH) := inferInstanceAs (IsIso (ε G))
    isIso_of_reflects_iso _ (DrinfeldCenter.forget E)
  let core : H.CoreMonoidal :=
    { εIso := asIso εH
      μIso := fun p q ↦ asIso (μH p q)
      μIso_hom_natural_left := fun u q ↦ DrinfeldCenter.hom_ext (μ_natural_left G u q)
      μIso_hom_natural_right := fun p u ↦ DrinfeldCenter.hom_ext (μ_natural_right G p u)
      associativity := fun p q r ↦ DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.associativity G p q r)
      left_unitality := fun p ↦ DrinfeldCenter.hom_ext (Functor.LaxMonoidal.left_unitality G p)
      right_unitality := fun p ↦ DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.right_unitality G p) }
  let _ : H.Monoidal := core.toMonoidal
  refine ⟨H, inferInstance, θ, ⟨?_, fun x y ↦ ?_⟩, hG⟩
  · apply DrinfeldCenter.hom_ext
    exact (Category.assoc _ _ _).trans hε
  · apply DrinfeldCenter.hom_ext
    exact (Category.assoc _ _ _).trans (hμ x y)

/-- A monoidal functor into the centre is braided if it is so along `box`. -/
theorem ExtendsAlong.map_braiding (hS : ExtendsAlong box W S) [BraidedCategory P]
    (c : ∀ x y : X, x ⊗ y ⟶ y ⊗ x)
    (hbox : ∀ x y, μ box x y ≫ box.map (c x y) = (β_ (box.obj x) (box.obj y)).hom ≫ μ box y x)
    (hF : ∀ x y, μ F x y ≫ F.map (c x y) = (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x)
    {H : P ⥤ DrinfeldCenter E} [H.Monoidal] (θ : box ⋙ H ≅ F) [NatTrans.IsMonoidal θ.hom]
    (hH : S (H ⋙ DrinfeldCenter.forget E)) (p q : P) :
    μ H p q ≫ H.map (β_ p q).hom = (β_ (H.obj p) (H.obj q)).hom ≫ μ H q p := by
  have hθ : ∀ x y, μ H (box.obj x) (box.obj y) ≫ H.map (μ box x y) ≫ θ.hom.app (x ⊗ y) =
      (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ μ F x y := fun x y ↦
    (Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.tensor (τ := θ.hom) x y)
  have base : ∀ x y, μ H (box.obj x) (box.obj y) ≫ H.map (β_ (box.obj x) (box.obj y)).hom =
      (β_ (H.obj (box.obj x)) (H.obj (box.obj y))).hom ≫ μ H (box.obj y) (box.obj x) :=
    fun x y ↦ by
    rw [← cancel_mono (H.map (μ box y x) ≫ θ.hom.app (y ⊗ x))]
    simp only [Category.assoc]
    rw [← H.map_comp_assoc, ← hbox, H.map_comp_assoc, hθ,
      ← BraidedCategory.braiding_naturality_assoc, ← hF,
      show H.map (box.map (c x y)) ≫ θ.hom.app (y ⊗ x) = θ.hom.app (x ⊗ y) ≫ F.map (c x y) from
        θ.hom.naturality (c x y), reassoc_of% hθ]
  let K := H ⋙ DrinfeldCenter.forget E
  have e₁ : ∀ p y, μ H p (box.obj y) ≫ H.map (β_ p (box.obj y)).hom =
      (β_ (H.obj p) (H.obj (box.obj y))).hom ≫ μ H (box.obj y) p := fun p y ↦
    DrinfeldCenter.hom_ext <| hS.app_eq (hS.comp_tensorRight (K.obj (box.obj y)) hH)
      (hS.tensorLeft_comp (box.obj y) hH)
      (fun p ↦ (μ H p (box.obj y) ≫ H.map (β_ p (box.obj y)).hom).f)
      (fun p ↦ ((β_ (H.obj p) (H.obj (box.obj y))).hom ≫ μ H (box.obj y) p).f)
      (fun {p p'} u ↦ congrArg (fun m ↦ m.f)
          (show H.map u ▷ H.obj (box.obj y) ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (box.obj y ◁ u) by
        rw [μ_natural_left_assoc, ← H.map_comp, BraidedCategory.braiding_naturality_left,
          H.map_comp, Category.assoc]))
      (fun {p p'} u ↦ congrArg (fun m ↦ m.f)
          (show H.map u ▷ H.obj (box.obj y) ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (box.obj y ◁ u) by
        rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc]))
      (fun x ↦ congrArg (fun m ↦ m.f) (base x y)) p
  exact DrinfeldCenter.hom_ext <| hS.app_eq (hS.comp_tensorLeft (K.obj p) hH)
    (hS.tensorRight_comp p hH)
    (fun q ↦ (μ H p q ≫ H.map (β_ p q).hom).f)
    (fun q ↦ ((β_ (H.obj p) (H.obj q)).hom ≫ μ H q p).f)
    (fun {q q'} u ↦ congrArg (fun m ↦ m.f)
        (show H.obj p ◁ H.map u ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (u ▷ p) by
      rw [μ_natural_right_assoc, ← H.map_comp, BraidedCategory.braiding_naturality_right,
        H.map_comp, Category.assoc]))
    (fun {q q'} u ↦ congrArg (fun m ↦ m.f)
        (show H.obj p ◁ H.map u ≫ _ ≫ _ = (_ ≫ _) ≫ H.map (u ▷ p) by
      rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc]))
    (fun y ↦ congrArg (fun m ↦ m.f) (e₁ p y)) q

end Canon
