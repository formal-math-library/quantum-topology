import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Monoidal structures on functors given along a monoidal functor

Let `box : X ⥤ P` be a monoidal functor and `S` a class of functors `P ⥤ E`, closed under
tensoring in either variable, in which transformations are determined by their restrictions along
`box` and isomorphisms exist for those restrictions that respect a family `W` of morphisms between
values of `box`, such as balancings. A functor in `S` which restricts to a monoidal functor, and
treats the tensor products of `W` with values of `box` accordingly, is then monoidal.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v₁ v₂ u u₁ u₂

variable {X : Type u} [Category.{v} X]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]

/-- The class `S` of functors out of `P` is closed under tensoring in either variable, and
natural families and isomorphisms between its members are given along `box`, the latter by
families respecting `W`. -/
structure ExtendsAlong (box : X ⥤ P) (W : ∀ ⦃x y : X⦄, (box.obj x ⟶ box.obj y) → Prop)
    (S : ObjectProperty (P ⥤ E)) : Prop where
  /-- An isomorphism along `box` respecting `W` extends. -/
  exists_natIso {G G' : P ⥤ E} (hG : S G) (hG' : S G') (θ : box ⋙ G ≅ box ⋙ G')
      (hθ : ∀ ⦃x y⦄ (f : box.obj x ⟶ box.obj y), W f →
        G.map f ≫ θ.hom.app y = θ.hom.app x ≫ G'.map f) :
    ∃ η : G ≅ G', ∀ x, η.hom.app (box.obj x) = θ.hom.app x
  /-- Natural families are determined along `box`. -/
  app_eq {G G' : P ⥤ E} (hG : S G) (hG' : S G') (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ f p' = f p ≫ G'.map u)
    (hg : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ g p' = g p ≫ G'.map u)
    (hfg : ∀ x, f (box.obj x) = g (box.obj x)) (p : P) : f p = g p
  comp_tensorLeft (e : E) {G : P ⥤ E} (hG : S G) : S (G ⋙ tensorLeft e)
  comp_tensorRight (e : E) {G : P ⥤ E} (hG : S G) : S (G ⋙ tensorRight e)
  tensorLeft_comp (p : P) {G : P ⥤ E} (hG : S G) : S (tensorLeft p ⋙ G)
  tensorRight_comp (p : P) {G : P ⥤ E} (hG : S G) : S (tensorRight p ⋙ G)

variable [MonoidalCategory X] {box : X ⥤ P} [box.Monoidal] {F : X ⥤ E} [F.Monoidal]
  {W : ∀ ⦃x y : X⦄, (box.obj x ⟶ box.obj y) → Prop} {S : ObjectProperty (P ⥤ E)}

/-- A functor that restricts to a monoidal functor along `box` is monoidal, compatibly with the
restriction. -/
theorem ExtendsAlong.exists_monoidal (hS : ExtendsAlong box W S) {G : P ⥤ E} (hG : S G)
    (α : box ⋙ G ≅ F)
    (hW₁ : ∀ ⦃x x'⦄ (f : box.obj x ⟶ box.obj x') (y : X), W f →
      G.map (δ box x y ≫ f ▷ box.obj y ≫ μ box x' y) ≫ α.hom.app (x' ⊗ y) =
        α.hom.app (x ⊗ y) ≫ δ F x y ≫
          (α.inv.app x ≫ G.map f ≫ α.hom.app x') ▷ F.obj y ≫ μ F x' y)
    (hW₂ : ∀ ⦃x x'⦄ (f : box.obj x ⟶ box.obj x') (y : X), W f →
      G.map (δ box y x ≫ box.obj y ◁ f ≫ μ box y x') ≫ α.hom.app (y ⊗ x') =
        α.hom.app (y ⊗ x) ≫ δ F y x ≫
          F.obj y ◁ (α.inv.app x ≫ G.map f ≫ α.hom.app x') ≫ μ F y x') :
    ∃ _ : G.Monoidal,
      (∀ x y, μ G (box.obj x) (box.obj y) ≫ G.map (μ box x y) ≫ α.hom.app (x ⊗ y) =
        (α.hom.app x ⊗ₘ α.hom.app y) ≫ μ F x y) ∧
      ε G ≫ G.map (ε box) ≫ α.hom.app (𝟙_ X) = ε F := by
  let a : ∀ x, G.obj (box.obj x) ≅ F.obj x := α.app
  have ha : ∀ {x y} (f : x ⟶ y), G.map (box.map f) ≫ (a y).hom = (a x).hom ≫ F.map f :=
    fun f => α.hom.naturality f
  have ha' : ∀ {x y} (f : x ⟶ y), F.map f ≫ (a y).inv = (a x).inv ≫ G.map (box.map f) :=
    fun f => α.inv.naturality f
  let base : ∀ x y, G.obj (box.obj x) ⊗ G.obj (box.obj y) ≅ G.obj (box.obj x ⊗ box.obj y) :=
    fun x y => tensorIso (a x) (a y) ≪≫ Functor.Monoidal.μIso F x y ≪≫ (a (x ⊗ y)).symm ≪≫
      G.mapIso (Functor.Monoidal.μIso box x y).symm
  have base_left : ∀ {x x'} (f : x ⟶ x') y, G.map (box.map f) ▷ G.obj (box.obj y) ≫
      (base x' y).hom = (base x y).hom ≫ G.map (box.map f ▷ box.obj y) := fun {x x'} f y => by
    simp only [base, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc, ← G.map_comp]
    rw [Functor.OplaxMonoidal.δ_natural_left, G.map_comp, ← reassoc_of% ha', ← μ_natural_left_assoc,
      tensorHom_def, tensorHom_def, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, ha,
      comp_whiskerRight_assoc, ← whisker_exchange_assoc]
  have base_right : ∀ x {y y'} (g : y ⟶ y'), G.obj (box.obj x) ◁ G.map (box.map g) ≫
      (base x y').hom = (base x y).hom ≫ G.map (box.obj x ◁ box.map g) := fun x {y y'} g => by
    simp only [base, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc, ← G.map_comp]
    rw [Functor.OplaxMonoidal.δ_natural_right, G.map_comp, ← reassoc_of% ha',
      ← μ_natural_right_assoc, tensorHom_def', tensorHom_def', Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ha, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc]
  have base_W₁ : ∀ {x x'} (f : box.obj x ⟶ box.obj x') y, W f →
      G.map f ▷ G.obj (box.obj y) ≫ (base x' y).hom =
        (base x y).hom ≫ G.map (f ▷ box.obj y) := fun {x x'} f y hf => by
    have h := hW₁ f y hf
    have e₁ : G.map (δ box x y ≫ f ▷ box.obj y) =
        (a (x ⊗ y)).hom ≫ δ F x y ≫ ((a x).inv ≫ G.map f ≫ (a x').hom) ▷ F.obj y ≫
          μ F x' y ≫ (a (x' ⊗ y)).inv ≫ G.map (δ box x' y) := by
      simp only [a, Iso.app_hom, Iso.app_inv]
      rw [← reassoc_of% h]
      simp [← Functor.map_comp]
    simp only [base, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc, ← G.map_comp, e₁]
    simp [tensorHom_def, ← whisker_exchange_assoc]
  have base_W₂ : ∀ {y y'} (g : box.obj y ⟶ box.obj y') x, W g →
      G.obj (box.obj x) ◁ G.map g ≫ (base x y').hom =
        (base x y).hom ≫ G.map (box.obj x ◁ g) := fun {y y'} g x hg => by
    have h := hW₂ g x hg
    have e₁ : G.map (δ box x y ≫ box.obj x ◁ g) =
        (a (x ⊗ y)).hom ≫ δ F x y ≫ F.obj x ◁ ((a y).inv ≫ G.map g ≫ (a y').hom) ≫
          μ F x y' ≫ (a (x ⊗ y')).inv ≫ G.map (δ box x y') := by
      simp only [a, Iso.app_hom, Iso.app_inv]
      rw [← reassoc_of% h]
      simp [← Functor.map_comp]
    simp only [base, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc, ← G.map_comp, e₁]
    simp [tensorHom_def', whisker_exchange_assoc]
  choose η hη using fun y => hS.exists_natIso
    (hS.comp_tensorRight (G.obj (box.obj y)) hG) (hS.tensorRight_comp (box.obj y) hG)
    (NatIso.ofComponents (fun x => base x y) fun f => base_left f y)
    (fun _ _ f hf => base_W₁ f y hf)
  have hη_nat : ∀ {y y'} (g : box.obj y ⟶ box.obj y'), (∀ x, G.obj (box.obj x) ◁ G.map g ≫
      (base x y').hom = (base x y).hom ≫ G.map (box.obj x ◁ g)) → ∀ p,
      G.obj p ◁ G.map g ≫ (η y').hom.app p =
      (η y).hom.app p ≫ G.map (p ◁ g) := fun {y y'} g hg p => by
    refine hS.app_eq (hS.comp_tensorRight (G.obj (box.obj y)) hG)
      (hS.tensorRight_comp (box.obj y') hG)
      (fun p => G.obj p ◁ G.map g ≫ (η y').hom.app p)
      (fun p => (η y).hom.app p ≫ G.map (p ◁ g))
      (fun u => ?_) (fun u => ?_) (fun x => ?_) p
    · change G.map u ▷ _ ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (u ▷ _)
      have hn := (η y').hom.naturality u
      dsimp at hn
      rw [← whisker_exchange_assoc, hn, Category.assoc]
    · change G.map u ▷ _ ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (u ▷ _)
      have hn := (η y).hom.naturality u
      dsimp at hn
      rw [reassoc_of% hn, Category.assoc, ← G.map_comp, ← G.map_comp, whisker_exchange]
    · rw [hη, hη]
      exact hg x
  choose m hm using fun p => hS.exists_natIso
    (hS.comp_tensorLeft (G.obj p) hG) (hS.tensorLeft_comp p hG)
    (NatIso.ofComponents (fun y => (η y).app p) fun g =>
      hη_nat (box.map g) (fun x => base_right x g) p)
    (fun _ _ g hg => hη_nat g (fun x => base_W₂ g x hg) p)
  have hm_F : ∀ x y, (m (box.obj x)).hom.app (box.obj y) = (base x y).hom := fun x y =>
    (hm _ y).trans (hη y x)
  have m_right : ∀ p {q q'} (v : q ⟶ q'),
      G.obj p ◁ G.map v ≫ (m p).hom.app q' = (m p).hom.app q ≫ G.map (p ◁ v) :=
    fun p {q q'} v => (m p).hom.naturality v
  have m_left : ∀ {p p'} (u : p ⟶ p') q,
      G.map u ▷ G.obj q ≫ (m p').hom.app q = (m p).hom.app q ≫ G.map (u ▷ q) := fun {p p'} u q => by
    refine hS.app_eq (hS.comp_tensorLeft (G.obj p) hG) (hS.tensorLeft_comp p' hG)
      (fun q => G.map u ▷ G.obj q ≫ (m p').hom.app q)
      (fun q => (m p).hom.app q ≫ G.map (u ▷ q))
      (fun v => ?_) (fun v => ?_) (fun y => ?_) q
    · change G.obj p ◁ G.map v ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (p' ◁ v)
      rw [whisker_exchange_assoc, m_right, Category.assoc]
    · change G.obj p ◁ G.map v ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (p' ◁ v)
      rw [reassoc_of% m_right p v, Category.assoc, ← G.map_comp, ← G.map_comp, whisker_exchange]
    · rw [hm, hm]
      exact (η y).hom.naturality u
  obtain ⟨μG, hμ, m_left, m_right⟩ : ∃ μG : ∀ p q, G.obj p ⊗ G.obj q ≅ G.obj (p ⊗ q),
      (∀ x y, (μG (box.obj x) (box.obj y)).hom = (base x y).hom) ∧
      (∀ {p p'} (u : p ⟶ p') q,
        G.map u ▷ G.obj q ≫ (μG p' q).hom = (μG p q).hom ≫ G.map (u ▷ q)) ∧
      ∀ p {q q'} (v : q ⟶ q'),
        G.obj p ◁ G.map v ≫ (μG p q').hom = (μG p q).hom ≫ G.map (p ◁ v) :=
    ⟨fun p q => (m p).app q, hm_F, m_left, m_right⟩
  let e : 𝟙_ E ≅ G.obj (𝟙_ P) :=
    Functor.Monoidal.εIso F ≪≫ (a (𝟙_ _)).symm ≪≫
      G.mapIso (Functor.Monoidal.εIso box).symm
  have hbase : ∀ x y, (base x y).hom ≫ G.map (μ box x y) ≫ (a (x ⊗ y)).hom =
      ((a x).hom ⊗ₘ (a y).hom) ≫ μ F x y := fun x y => by
    simp [base, ← Functor.map_comp_assoc]
  have hpair : ∀ x y z, (μG (box.obj x ⊗ box.obj y) (box.obj z)).hom =
      G.map (μ box x y) ▷ G.obj (box.obj z) ≫ (base (x ⊗ y) z).hom ≫
        G.map (δ box x y ▷ box.obj z) := fun x y z => by
    rw [← hμ, ← m_left, ← comp_whiskerRight_assoc, ← G.map_comp, Functor.Monoidal.μ_δ,
      G.map_id, id_whiskerRight, Category.id_comp]
  have hpair' : ∀ x y z, (μG (box.obj x) (box.obj y ⊗ box.obj z)).hom =
      G.obj (box.obj x) ◁ G.map (μ box y z) ≫ (base x (y ⊗ z)).hom ≫
        G.map (box.obj x ◁ δ box y z) := fun x y z => by
    rw [← hμ, ← m_right, ← MonoidalCategory.whiskerLeft_comp_assoc, ← G.map_comp,
      Functor.Monoidal.μ_δ, G.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hbase' : ∀ x y, (base x y).hom ≫ G.map (μ box x y) =
      ((a x).hom ⊗ₘ (a y).hom) ≫ μ F x y ≫ (a (x ⊗ y)).inv := fun x y => by
    simp [base, ← Functor.map_comp]
  have assoc₀ : ∀ x y z, (μG (box.obj x) (box.obj y)).hom ▷ G.obj (box.obj z) ≫
      (μG (box.obj x ⊗ box.obj y) (box.obj z)).hom ≫ G.map (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ G.obj (box.obj x) ◁ (μG (box.obj y) (box.obj z)).hom ≫
        (μG (box.obj x) (box.obj y ⊗ box.obj z)).hom := fun x y z => by
    rw [hpair, hpair', hμ, hμ]
    have h₁ : (α_ (box.obj x) (box.obj y) (box.obj z)).hom =
        μ box x y ▷ box.obj z ≫ μ box (x ⊗ y) z ≫ box.map (α_ x y z).hom ≫
          δ box x (y ⊗ z) ≫ box.obj x ◁ δ box y z := by
      rw [Functor.LaxMonoidal.associativity_assoc, Functor.Monoidal.μ_δ_assoc,
        ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hbase', hbase']
    simp only [base, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc, ← G.map_comp]
    rw [h₁]
    simp only [Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc]
    rw [G.map_comp (box.map _), ← reassoc_of% ha']
    simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [inv_hom_whiskerRight_assoc, ← whisker_exchange_assoc (μ F x y),
      Functor.LaxMonoidal.associativity_assoc, whisker_exchange_assoc (a x).hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj x), Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
    simp only [Category.id_comp, MonoidalCategory.associator_naturality_middle_assoc,
      MonoidalCategory.associator_naturality_right_assoc]
    rw [whisker_exchange_assoc (a x).hom (μ F y z), whisker_exchange_assoc (a x).hom,
      whisker_exchange_assoc (a x).hom, associator_naturality_left_assoc]
  have hε : e.hom ≫ G.map (ε box) = ε F ≫ (a (𝟙_ _)).inv := by
    simp [e, ← Functor.map_comp]
  have lunit : ∀ y, (λ_ (G.obj (box.obj y))).hom = e.hom ▷ G.obj (box.obj y) ≫
      (μG (𝟙_ P) (box.obj y)).hom ≫ G.map (λ_ (box.obj y)).hom := fun y => by
    have hn : G.map (ε box) ▷ G.obj (box.obj y) ≫ (μG (box.obj (𝟙_ _)) (box.obj y)).hom =
        (μG (𝟙_ _) (box.obj y)).hom ≫ G.map (ε box ▷ box.obj y) := m_left _ _
    rw [Functor.LaxMonoidal.left_unitality box y, G.map_comp, G.map_comp, ← reassoc_of% hn,
      ← comp_whiskerRight_assoc, hε, hμ, reassoc_of% hbase', ← ha']
    simp [tensorHom_def', ← whisker_exchange_assoc, ← F.map_comp_assoc]
  have runit : ∀ x, (ρ_ (G.obj (box.obj x))).hom = G.obj (box.obj x) ◁ e.hom ≫
      (μG (box.obj x) (𝟙_ P)).hom ≫ G.map (ρ_ (box.obj x)).hom := fun x => by
    have hn : G.obj (box.obj x) ◁ G.map (ε box) ≫ (μG (box.obj x) (box.obj (𝟙_ _))).hom =
        (μG (box.obj x) (𝟙_ _)).hom ≫ G.map (box.obj x ◁ ε box) := m_right _ _
    rw [Functor.LaxMonoidal.right_unitality box x, G.map_comp, G.map_comp, ← reassoc_of% hn,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hε, hμ, reassoc_of% hbase', ← ha']
    simp [tensorHom_def, whisker_exchange_assoc, ← F.map_comp_assoc]
  have hassoc : ∀ p q r, (μG p q).hom ▷ G.obj r ≫ (μG (p ⊗ q) r).hom ≫
      G.map (α_ p q r).hom =
      (α_ (G.obj p) (G.obj q) (G.obj r)).hom ≫ G.obj p ◁ (μG q r).hom ≫
        (μG p (q ⊗ r)).hom := by
    let lhs := fun p q r => (μG p q).hom ▷ G.obj r ≫ (μG (p ⊗ q) r).hom ≫
      G.map (α_ p q r).hom
    let rhs := fun p q r => (α_ (G.obj p) (G.obj q) (G.obj r)).hom ≫ G.obj p ◁ (μG q r).hom ≫
      (μG p (q ⊗ r)).hom
    have h₁ : ∀ p y z, lhs p (box.obj y) (box.obj z) = rhs p (box.obj y) (box.obj z) :=
      fun p y z => hS.app_eq
        (hS.comp_tensorRight (G.obj (box.obj z)) (hS.comp_tensorRight (G.obj (box.obj y)) hG))
        (hS.tensorRight_comp (box.obj y ⊗ box.obj z) hG)
        (fun p => lhs p (box.obj y) (box.obj z)) (fun p => rhs p (box.obj y) (box.obj z))
        (fun {p p'} u => by
          change (G.map u ▷ _) ▷ _ ≫ lhs p' _ _ = lhs p _ _ ≫ G.map (u ▷ _)
          simp only [lhs, Category.assoc, ← G.map_comp, ← associator_naturality_left]
          rw [G.map_comp, ← comp_whiskerRight_assoc, m_left, comp_whiskerRight_assoc,
            reassoc_of% (m_left (u ▷ box.obj y))])
        (fun {p p'} u => by
          change (G.map u ▷ _) ▷ _ ≫ rhs p' _ _ = rhs p _ _ ≫ G.map (u ▷ _)
          simp only [rhs, Category.assoc]
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, m_left])
        (fun x => assoc₀ x y z) p
    have h₂ : ∀ p q z, lhs p q (box.obj z) = rhs p q (box.obj z) :=
      fun p q z => hS.app_eq
        (hS.comp_tensorRight (G.obj (box.obj z)) (hS.comp_tensorLeft (G.obj p) hG))
        (hS.tensorRight_comp (box.obj z) (hS.tensorLeft_comp p hG))
        (fun q => lhs p q (box.obj z)) (fun q => rhs p q (box.obj z))
        (fun {q q'} u => by
          change (G.obj p ◁ G.map u) ▷ _ ≫ lhs p q' _ = lhs p q _ ≫ G.map (p ◁ u ▷ _)
          simp only [lhs, Category.assoc, ← G.map_comp, ← associator_naturality_middle]
          rw [G.map_comp, ← comp_whiskerRight_assoc, m_right, comp_whiskerRight_assoc,
            reassoc_of% (m_left (p ◁ u))])
        (fun {q q'} u => by
          change (G.obj p ◁ G.map u) ▷ _ ≫ rhs p q' _ = rhs p q _ ≫ G.map (p ◁ u ▷ _)
          simp only [rhs, Category.assoc]
          rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            m_left, MonoidalCategory.whiskerLeft_comp_assoc, m_right])
        (fun y => h₁ p y z) q
    exact fun p q r => hS.app_eq
      (hS.comp_tensorLeft (G.obj p ⊗ G.obj q) hG) (hS.tensorLeft_comp q (hS.tensorLeft_comp p hG))
      (fun r => lhs p q r) (fun r => rhs p q r)
      (fun {r r'} u => by
        change (G.obj p ⊗ G.obj q) ◁ G.map u ≫ lhs p q r' = lhs p q r ≫ G.map (p ◁ q ◁ u)
        simp only [lhs, Category.assoc, ← G.map_comp, ← associator_naturality_right]
        rw [G.map_comp, whisker_exchange_assoc, reassoc_of% (m_right (p ⊗ q) u)])
      (fun {r r'} u => by
        change (G.obj p ⊗ G.obj q) ◁ G.map u ≫ rhs p q r' = rhs p q r ≫ G.map (p ◁ q ◁ u)
        simp only [rhs, Category.assoc]
        rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          m_right, MonoidalCategory.whiskerLeft_comp_assoc, m_right])
      (fun z => h₂ p q z) r
  have hleft : ∀ p, (λ_ (G.obj p)).hom =
      e.hom ▷ G.obj p ≫ (μG (𝟙_ _) p).hom ≫ G.map (λ_ p).hom := fun p =>
    hS.app_eq (hS.comp_tensorLeft (𝟙_ E) hG) hG
      (fun p => (λ_ (G.obj p)).hom)
      (fun p => e.hom ▷ G.obj p ≫ (μG (𝟙_ _) p).hom ≫ G.map (λ_ p).hom)
      (fun u => leftUnitor_naturality _)
      (fun {p p'} u => by
        change 𝟙_ _ ◁ G.map u ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ G.map u
        rw [whisker_exchange_assoc, reassoc_of% (m_right (𝟙_ _) u), ← G.map_comp,
          leftUnitor_naturality, G.map_comp, Category.assoc, Category.assoc])
      lunit p
  have hright : ∀ p, (ρ_ (G.obj p)).hom =
      G.obj p ◁ e.hom ≫ (μG p (𝟙_ _)).hom ≫ G.map (ρ_ p).hom := fun p =>
    hS.app_eq (hS.comp_tensorRight (𝟙_ E) hG) hG
      (fun p => (ρ_ (G.obj p)).hom)
      (fun p => G.obj p ◁ e.hom ≫ (μG p (𝟙_ _)).hom ≫ G.map (ρ_ p).hom)
      (fun u => rightUnitor_naturality _)
      (fun {p p'} u => by
        change G.map u ▷ 𝟙_ _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ G.map u
        rw [← whisker_exchange_assoc, reassoc_of% (m_left u (𝟙_ _)), ← G.map_comp,
          rightUnitor_naturality, G.map_comp, Category.assoc, Category.assoc])
      runit p
  let core : G.CoreMonoidal :=
    { εIso := e
      μIso := μG
      μIso_hom_natural_left := fun u q => m_left u q
      μIso_hom_natural_right := fun p u => m_right p u
      associativity := fun p q r => hassoc p q r
      left_unitality := fun p => hleft p
      right_unitality := fun p => hright p }
  refine ⟨core.toMonoidal, fun x y => ?_, ?_⟩
  · change (μG (box.obj x) (box.obj y)).hom ≫ _ = _
    rw [hμ]
    exact hbase x y
  · change e.hom ≫ G.map (ε box) ≫ (a _).hom = ε F
    simp [e, ← Functor.map_comp_assoc]

end Canon
