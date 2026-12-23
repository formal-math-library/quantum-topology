/-
Composites of central algebras with the sides exchanged.
-/
import Canon.Lemmas.MixedLemmas.PrTensor.FlipBalanced

/-!
# Exchanging the sides of a composite

The exchange of the two sides of central algebras reverses composition: if `E` is a composite of
the `A₁`–`A₂`-central algebra `C` and the `A₂`–`A₃`-central algebra `D`, then `E` with the sides
exchanged is a composite of `D` and `C` with the sides exchanged
(`MixedLemmas.PrTensor.CentralAlg.Composite.flip`). The universal functor is `(d, c) ↦ c ⊠ d`.
-/

namespace MixedLemmas.PrTensor

open CategoryTheory MonoidalCategory _root_.PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v v₁ u u₁

attribute [local instance] TensorCat.monoidalProdSwap

/-- The inverse half-braiding with a tensor product. -/
theorem halfBraiding_inv_tensor {C : Type*} [Category* C] [MonoidalCategory C] {x : C}
    (b : HalfBraiding x) (c c' : C) :
    (b.β (c ⊗ c')).inv = (α_ c c' x).hom ≫ c ◁ (b.β c').inv ≫ (α_ c x c').inv ≫
      (b.β c).inv ▷ c' ≫ (α_ x c c').hom := by
  rw [← cancel_epi (b.β (c ⊗ c')).hom, Iso.hom_inv_id, b.monoidal]
  simp [-HalfBraiding.monoidal]

section Uncurry

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {E : Type*} [Category* E]
  (B : C ⥤ D ⥤ E)

/-- A functor of two variables with the variables exchanged, in uncurried form. -/
def uncurryFlipIso :
    CategoryTheory.Prod.swap D C ⋙ Functor.uncurry.obj B ≅ Functor.uncurry.obj B.flip :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp

/-- The functor with the variables exchanged, at a pair of morphisms. -/
theorem uncurry_flip_map {p q : D × C} (f : p ⟶ q) :
    (Functor.uncurry.obj B.flip).map f = (Functor.uncurry.obj B).map (Prod.mkHom f.2 f.1) := by
  simp

/-- A functor on pairs, at a morphism of the first variable. -/
theorem uncurry_map_left {c c' : C} (f : c ⟶ c') (d : D) :
    (Functor.uncurry.obj B).map (Prod.mkHom f (𝟙 d)) = (B.map f).app d := by
  simp

/-- A functor on pairs, at a morphism of the second variable. -/
theorem uncurry_map_right (c : C) {d d' : D} (g : d ⟶ d') :
    (Functor.uncurry.obj B).map (Prod.mkHom (𝟙 c) g) = (B.obj c).map g := by
  simp

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- The unit constraint of a functor of two variables with the variables exchanged is that of the
functor. -/
theorem swap_comp_ε (T : C × D ⥤ E) [T.Monoidal] :
    ε (CategoryTheory.Prod.swap D C ⋙ T) = ε T :=
  (congrArg (fun t => ε T ≫ t) (T.map_id _)).trans (Category.comp_id _)

variable [(Functor.uncurry.obj B).Monoidal]

/-- A monoidal functor of two variables is monoidal with the variables exchanged. -/
@[instance_reducible]
def monoidalUncurryFlip : (Functor.uncurry.obj B.flip).Monoidal :=
  Functor.Monoidal.transport (uncurryFlipIso B)

attribute [local instance] monoidalUncurryFlip

/-- The tensorator of a functor with the variables exchanged is that of the functor. -/
theorem uncurry_flip_μ (p q : D × C) :
    μ (Functor.uncurry.obj B.flip) p q = μ (Functor.uncurry.obj B) p.swap q.swap := by
  refine (Functor.Monoidal.transport_μ (uncurryFlipIso B) p q).trans ?_
  rw [swap_comp_μ]
  simp [uncurryFlipIso]

/-- The inverse tensorator of a functor with the variables exchanged is that of the functor. -/
theorem uncurry_flip_δ (p q : D × C) :
    δ (Functor.uncurry.obj B.flip) p q = δ (Functor.uncurry.obj B) p.swap q.swap := by
  refine (Functor.Monoidal.transport_δ (uncurryFlipIso B) p q).trans ?_
  rw [swap_comp_δ]
  simp [uncurryFlipIso]

/-- The unit constraint of a functor with the variables exchanged is that of the functor. -/
theorem uncurry_flip_ε : ε (Functor.uncurry.obj B.flip) = ε (Functor.uncurry.obj B) :=
  (Functor.Monoidal.transport_ε (uncurryFlipIso B)).trans
    ((Category.comp_id _).trans (swap_comp_ε (Functor.uncurry.obj B)))

/-- The tensorator of a monoidal functor of two variables. -/
abbrev tensorator (c₁ : C) (d₁ : D) (c₂ : C) (d₂ : D) :
    (B.obj c₁).obj d₁ ⊗ (B.obj c₂).obj d₂ ⟶ (B.obj (c₁ ⊗ c₂)).obj (d₁ ⊗ d₂) :=
  μ (Functor.uncurry.obj B) (c₁, d₁) (c₂, d₂)

/-- The tensorator is natural in the first variable of the first factor. -/
theorem map_app_whiskerRight_tensorator {c c' : C} (f : c ⟶ c') (d : D) (c₂ : C) (d₂ : D) :
    (B.map f).app d ▷ (B.obj c₂).obj d₂ ≫ tensorator B c' d c₂ d₂ =
      tensorator B c d c₂ d₂ ≫ (B.map (f ▷ c₂)).app (d ⊗ d₂) := by
  have h := μ_natural_left (Functor.uncurry.obj B) (Prod.mkHom f (𝟙 d)) (c₂, d₂)
  rw [uncurry_map_left] at h
  refine h.trans (congrArg (fun t => tensorator B c d c₂ d₂ ≫ t) ?_)
  refine Eq.trans ?_ (uncurry_map_left B (f ▷ c₂) (d ⊗ d₂))
  exact congrArg (Functor.uncurry.obj B).map (Prod.ext rfl (id_whiskerRight _ _))

/-- The tensorator is natural in the second variable of the first factor. -/
theorem map_whiskerRight_tensorator (c : C) {d d' : D} (g : d ⟶ d') (c₂ : C) (d₂ : D) :
    (B.obj c).map g ▷ (B.obj c₂).obj d₂ ≫ tensorator B c d' c₂ d₂ =
      tensorator B c d c₂ d₂ ≫ (B.obj (c ⊗ c₂)).map (g ▷ d₂) := by
  have h := μ_natural_left (Functor.uncurry.obj B) (Prod.mkHom (𝟙 c) g) (c₂, d₂)
  rw [uncurry_map_right] at h
  refine h.trans (congrArg (fun t => tensorator B c d c₂ d₂ ≫ t) ?_)
  refine Eq.trans ?_ (uncurry_map_right B (c ⊗ c₂) (g ▷ d₂))
  exact congrArg (Functor.uncurry.obj B).map (Prod.ext (id_whiskerRight _ _) rfl)

/-- The tensorator is natural in the first variable of the second factor. -/
theorem whiskerLeft_map_app_tensorator (c₁ : C) (d₁ : D) {c c' : C} (f : c ⟶ c') (d : D) :
    (B.obj c₁).obj d₁ ◁ (B.map f).app d ≫ tensorator B c₁ d₁ c' d =
      tensorator B c₁ d₁ c d ≫ (B.map (c₁ ◁ f)).app (d₁ ⊗ d) := by
  have h := μ_natural_right (Functor.uncurry.obj B) (c₁, d₁) (Prod.mkHom f (𝟙 d))
  rw [uncurry_map_left] at h
  refine h.trans (congrArg (fun t => tensorator B c₁ d₁ c d ≫ t) ?_)
  refine Eq.trans ?_ (uncurry_map_left B (c₁ ◁ f) (d₁ ⊗ d))
  exact congrArg (Functor.uncurry.obj B).map (Prod.ext rfl (whiskerLeft_id _ _))

/-- The tensorator is natural in the second variable of the second factor. -/
theorem whiskerLeft_map_tensorator (c₁ : C) (d₁ : D) (c : C) {d d' : D} (g : d ⟶ d') :
    (B.obj c₁).obj d₁ ◁ (B.obj c).map g ≫ tensorator B c₁ d₁ c d' =
      tensorator B c₁ d₁ c d ≫ (B.obj (c₁ ⊗ c)).map (d₁ ◁ g) := by
  have h := μ_natural_right (Functor.uncurry.obj B) (c₁, d₁) (Prod.mkHom (𝟙 c) g)
  rw [uncurry_map_right] at h
  refine h.trans (congrArg (fun t => tensorator B c₁ d₁ c d ≫ t) ?_)
  refine Eq.trans ?_ (uncurry_map_right B (c₁ ⊗ c) (d₁ ◁ g))
  exact congrArg (Functor.uncurry.obj B).map (Prod.ext (whiskerLeft_id _ _) rfl)

variable {B} {A : Type u₁} [Category.{v₁} A] {F : A ⥤ Center C} {G : A ⥤ Center D}
  {e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)}

/-- When moving an object inside the first factor of a tensor product is moving it inside the
tensor product through the half-braiding of the first variable, the same holds with the variables
exchanged. -/
theorem crossBalancing_tensor_left (c₁ c₂ : C) (a : A) (d₁ d₂ : D)
    (h : (e c₁ a d₁).hom ▷ (Functor.uncurry.obj B).obj (c₂, d₂) ≫
        μ (Functor.uncurry.obj B) (c₁, (G.obj a).1 ⊗ d₁) (c₂, d₂) =
      μ (Functor.uncurry.obj B) (c₁ ⊗ (F.obj a).1, d₁) (c₂, d₂) ≫
        (Functor.uncurry.obj B).map (Prod.mkHom ((α_ c₁ (F.obj a).1 c₂).hom ≫
          (c₁ ◁ ((F.obj a).2.β c₂).hom) ≫ (α_ c₁ c₂ (F.obj a).1).inv) (𝟙 (d₁ ⊗ d₂))) ≫
        (e (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (Functor.uncurry.obj B).map (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (G.obj a).1 d₁ d₂).inv)) :
    (crossBalancing e d₁ a c₁).hom ▷ (Functor.uncurry.obj B.flip).obj (d₂, c₂) ≫
        μ (Functor.uncurry.obj B.flip) (d₁, (F.obj a).1 ⊗ c₁) (d₂, c₂) =
      μ (Functor.uncurry.obj B.flip) (d₁ ⊗ (G.obj a).1, c₁) (d₂, c₂) ≫
        (Functor.uncurry.obj B.flip).map (Prod.mkHom ((α_ d₁ (G.obj a).1 d₂).hom ≫
          (d₁ ◁ ((G.obj a).2.β d₂).hom) ≫ (α_ d₁ d₂ (G.obj a).1).inv) (𝟙 (c₁ ⊗ c₂))) ≫
        (crossBalancing e (d₁ ⊗ d₂) a (c₁ ⊗ c₂)).hom ≫
          (Functor.uncurry.obj B.flip).map
            (Prod.mkHom (𝟙 (d₁ ⊗ d₂)) (α_ (F.obj a).1 c₁ c₂).inv) := by
  rw [uncurry_map_left, uncurry_map_right] at h
  change (e c₁ a d₁).hom ▷ (B.obj c₂).obj d₂ ≫ tensorator B c₁ ((G.obj a).1 ⊗ d₁) c₂ d₂ =
    tensorator B (c₁ ⊗ (F.obj a).1) d₁ c₂ d₂ ≫
      (B.map ((α_ c₁ (F.obj a).1 c₂).hom ≫
        (c₁ ◁ ((F.obj a).2.β c₂).hom) ≫ (α_ c₁ c₂ (F.obj a).1).inv)).app (d₁ ⊗ d₂) ≫
      (e (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (B.obj (c₁ ⊗ c₂)).map (α_ (G.obj a).1 d₁ d₂).inv at h
  have h' : (e c₁ a d₁).inv ▷ (B.obj c₂).obj d₂ ≫ tensorator B (c₁ ⊗ (F.obj a).1) d₁ c₂ d₂ =
      tensorator B c₁ ((G.obj a).1 ⊗ d₁) c₂ d₂ ≫
        (B.obj (c₁ ⊗ c₂)).map (α_ (G.obj a).1 d₁ d₂).hom ≫ (e (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).inv ≫
        (B.map ((α_ c₁ c₂ (F.obj a).1).hom ≫
          (c₁ ◁ ((F.obj a).2.β c₂).inv) ≫ (α_ c₁ (F.obj a).1 c₂).inv)).app (d₁ ⊗ d₂) := by
    rw [← cancel_epi ((e c₁ a d₁).hom ▷ (B.obj c₂).obj d₂), hom_inv_whiskerRight_assoc,
      reassoc_of% h, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc, ← NatTrans.comp_app,
      ← Functor.map_comp]
    simp
  rw [uncurry_map_left, uncurry_map_right, uncurry_flip_μ, uncurry_flip_μ]
  change (crossBalancing e d₁ a c₁).hom ▷ (B.obj c₂).obj d₂ ≫
      tensorator B ((F.obj a).1 ⊗ c₁) d₁ c₂ d₂ =
    tensorator B c₁ (d₁ ⊗ (G.obj a).1) c₂ d₂ ≫
      (B.obj (c₁ ⊗ c₂)).map ((α_ d₁ (G.obj a).1 d₂).hom ≫
          (d₁ ◁ ((G.obj a).2.β d₂).hom) ≫ (α_ d₁ d₂ (G.obj a).1).inv) ≫
        (crossBalancing e (d₁ ⊗ d₂) a (c₁ ⊗ c₂)).hom ≫
          (B.map (α_ (F.obj a).1 c₁ c₂).inv).app (d₁ ⊗ d₂)
  rw [crossBalancing_hom, crossBalancing_hom, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, map_app_whiskerRight_tensorator, reassoc_of% h',
    reassoc_of% map_whiskerRight_tensorator B c₁ ((G.obj a).2.β d₁).inv c₂ d₂]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, halfBraiding_inv_tensor,
    halfBraiding_inv_tensor, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
    ← Functor.map_comp]
  simp [-HalfBraiding.monoidal]

/-- When moving an object inside the second factor of a tensor product is moving it inside the
tensor product through the half-braiding of the second variable, the same holds with the variables
exchanged. -/
theorem crossBalancing_tensor_right (c₁ c₂ : C) (a : A) (d₁ d₂ : D)
    (h : (Functor.uncurry.obj B).obj (c₁, d₁) ◁ (e c₂ a d₂).hom ≫
        μ (Functor.uncurry.obj B) (c₁, d₁) (c₂, (G.obj a).1 ⊗ d₂) =
      μ (Functor.uncurry.obj B) (c₁, d₁) (c₂ ⊗ (F.obj a).1, d₂) ≫
        (Functor.uncurry.obj B).map
          (Prod.mkHom (α_ c₁ c₂ (F.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
        (e (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (Functor.uncurry.obj B).map (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (G.obj a).1 d₁ d₂).inv ≫
            ((G.obj a).2.β d₁).hom ▷ d₂ ≫ (α_ d₁ (G.obj a).1 d₂).hom))) :
    (Functor.uncurry.obj B.flip).obj (d₁, c₁) ◁ (crossBalancing e d₂ a c₂).hom ≫
        μ (Functor.uncurry.obj B.flip) (d₁, c₁) (d₂, (F.obj a).1 ⊗ c₂) =
      μ (Functor.uncurry.obj B.flip) (d₁, c₁) (d₂ ⊗ (G.obj a).1, c₂) ≫
        (Functor.uncurry.obj B.flip).map
          (Prod.mkHom (α_ d₁ d₂ (G.obj a).1).inv (𝟙 (c₁ ⊗ c₂))) ≫
        (crossBalancing e (d₁ ⊗ d₂) a (c₁ ⊗ c₂)).hom ≫
          (Functor.uncurry.obj B.flip).map (Prod.mkHom (𝟙 (d₁ ⊗ d₂))
            ((α_ (F.obj a).1 c₁ c₂).inv ≫
              ((F.obj a).2.β c₁).hom ▷ c₂ ≫ (α_ c₁ (F.obj a).1 c₂).hom)) := by
  rw [uncurry_map_left, uncurry_map_right] at h
  change (B.obj c₁).obj d₁ ◁ (e c₂ a d₂).hom ≫ tensorator B c₁ d₁ c₂ ((G.obj a).1 ⊗ d₂) =
    tensorator B c₁ d₁ (c₂ ⊗ (F.obj a).1) d₂ ≫
      (B.map (α_ c₁ c₂ (F.obj a).1).inv).app (d₁ ⊗ d₂) ≫ (e (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (B.obj (c₁ ⊗ c₂)).map ((α_ (G.obj a).1 d₁ d₂).inv ≫
          ((G.obj a).2.β d₁).hom ▷ d₂ ≫ (α_ d₁ (G.obj a).1 d₂).hom) at h
  have h' : (B.obj c₁).obj d₁ ◁ (e c₂ a d₂).inv ≫ tensorator B c₁ d₁ (c₂ ⊗ (F.obj a).1) d₂ =
      tensorator B c₁ d₁ c₂ ((G.obj a).1 ⊗ d₂) ≫
        (B.obj (c₁ ⊗ c₂)).map ((α_ d₁ (G.obj a).1 d₂).inv ≫
            ((G.obj a).2.β d₁).inv ▷ d₂ ≫ (α_ (G.obj a).1 d₁ d₂).hom) ≫
          (e (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).inv ≫
            (B.map (α_ c₁ c₂ (F.obj a).1).hom).app (d₁ ⊗ d₂) := by
    rw [← cancel_epi ((B.obj c₁).obj d₁ ◁ (e c₂ a d₂).hom), whiskerLeft_hom_inv_assoc,
      reassoc_of% h, ← Functor.map_comp_assoc]
    simp
  rw [uncurry_map_left, uncurry_map_right, uncurry_flip_μ, uncurry_flip_μ]
  change (B.obj c₁).obj d₁ ◁ (crossBalancing e d₂ a c₂).hom ≫
      tensorator B c₁ d₁ ((F.obj a).1 ⊗ c₂) d₂ =
    tensorator B c₁ d₁ c₂ (d₂ ⊗ (G.obj a).1) ≫
      (B.obj (c₁ ⊗ c₂)).map (α_ d₁ d₂ (G.obj a).1).inv ≫
        (crossBalancing e (d₁ ⊗ d₂) a (c₁ ⊗ c₂)).hom ≫
          (B.map ((α_ (F.obj a).1 c₁ c₂).inv ≫
            ((F.obj a).2.β c₁).hom ▷ c₂ ≫ (α_ c₁ (F.obj a).1 c₂).hom)).app (d₁ ⊗ d₂)
  rw [crossBalancing_hom, crossBalancing_hom, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    whiskerLeft_map_app_tensorator, reassoc_of% h',
    reassoc_of% whiskerLeft_map_tensorator B c₁ d₁ c₂ ((G.obj a).2.β d₂).inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, halfBraiding_inv_tensor,
    halfBraiding_inv_tensor, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
    ← Functor.map_comp]
  simp [-HalfBraiding.monoidal]

end Uncurry

attribute [local instance] monoidalUncurryFlip sectLMonoidal sectRMonoidal
  endofunctorMonoidalCategory

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k}

namespace CentralAlg

/-- With the sides exchanged, the central functor on the second factor has the tensorator that it
had on the first. -/
theorem flip_right_μ (D : CentralAlg A₂ A₃) (a a' : A₂.carrier) :
    μ (flip D).right a a' = μ D.left a a' :=
  congrArg (fun t => t ≫ D.functor.map (μ (Prod.sectL A₂.carrier (𝟙_ A₃.carrier)) a a'))
    (swap_comp_μ D.functor (𝟙_ A₃.carrier, a) (𝟙_ A₃.carrier, a'))

/-- With the sides exchanged, the central functor on the second factor has the unit constraint
that it had on the first. -/
theorem flip_right_ε (D : CentralAlg A₂ A₃) : ε (flip D).right = ε D.left :=
  congrArg (fun t => t ≫ D.functor.map (ε (Prod.sectL A₂.carrier (𝟙_ A₃.carrier))))
    (swap_comp_ε D.functor)

/-- With the sides exchanged, the central functor on the first factor has the tensorator that it
had on the second. -/
theorem flip_left_μ (C : CentralAlg A₁ A₂) (a a' : A₂.carrier) :
    μ (flip C).left a a' = μ C.right a a' :=
  congrArg (fun t => t ≫ C.functor.map (μ (Prod.sectR (𝟙_ A₁.carrier) A₂.carrier) a a'))
    (swap_comp_μ C.functor (a, 𝟙_ A₁.carrier) (a', 𝟙_ A₁.carrier))

/-- With the sides exchanged, the central functor on the first factor has the unit constraint
that it had on the second. -/
theorem flip_left_ε (C : CentralAlg A₁ A₂) : ε (flip C).left = ε C.right :=
  congrArg (fun t => t ≫ C.functor.map (ε (Prod.sectR (𝟙_ A₁.carrier) A₂.carrier)))
    (swap_comp_ε C.functor)

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}

/-- The isomorphism of central functors of a composite, with the variables exchanged. -/
noncomputable def centralIsoFlip {Q : Type (u + 1)} [Category.{u} Q] [MonoidalCategory Q]
    (B : C.carrier ⥤ D.carrier ⥤ Q) {V : A₁.carrier × A₃.bop.carrier ⥤ Center Q}
    (τ : ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
        Functor.uncurry.obj B ≅ V ⋙ Center.forget Q) :
    (((flip D).left ⋙ Center.forget D.carrier).prod
      ((flip C).right ⋙ Center.forget C.carrier)) ⋙ Functor.uncurry.obj B.flip ≅
        (CategoryTheory.Prod.swap A₃.bop.carrier A₁.carrier ⋙ V) ⋙ Center.forget Q :=
  NatIso.ofComponents (fun p => τ.app p.swap) fun {p q} f => by
    refine Eq.trans ?_ (τ.hom.naturality (X := p.swap) (Y := q.swap) (Prod.mkHom f.2 f.1))
    exact congrArg (fun t => t ≫ _) (uncurry_flip_map B _)

variable {E : CentralAlg A₁ A₃}

/-- The composite of two central algebras with the sides exchanged is the composite of the two
algebras with the sides exchanged, in the opposite order. -/
noncomputable def Composite.flip (P : CentralAlg.Composite C D E) :
    CentralAlg.Composite (CentralAlg.flip D) (CentralAlg.flip C) (CentralAlg.flip E) :=
  letI := P.monoidal
  { balanced := flipBalanced P.balanced
    isRelativeDeligneKellyProduct :=
      isRelativeDeligneKellyProduct_flipBalanced P.isRelativeDeligneKellyProduct
    monoidal := monoidalUncurryFlip P.balanced.functor
    balancing_tensor_left := fun d₁ d₂ a c₁ c₂ =>
      crossBalancing_tensor_left (E := E.carrier) (F := C.right) (G := D.left) c₁ c₂ a d₁ d₂
        (P.balancing_tensor_left c₁ c₂ a d₁ d₂)
    balancing_tensor_right := fun d₁ d₂ a c₁ c₂ =>
      crossBalancing_tensor_right (E := E.carrier) (F := C.right) (G := D.left) c₁ c₂ a d₁ d₂
        (P.balancing_tensor_right c₁ c₂ a d₁ d₂)
    centralIso := centralIsoFlip P.balanced.functor P.centralIso
    centralIso_isMonoidal := by
      have h := P.centralIso_isMonoidal
      apply (config := { synthAssignedInstances := false }) NatTrans.IsMonoidal.mk
      · refine Eq.trans ?_ (h.unit.trans ?_)
        · refine congrArg (fun t => t ≫ P.centralIso.hom.app (𝟙_ (A₁.carrier × A₃.bop.carrier))) ?_
          refine congrArg₂ (fun a b => a ≫ b) (uncurry_flip_ε P.balanced.functor) ?_
          refine (uncurry_flip_map P.balanced.functor _).trans ?_
          refine congrArg (Functor.uncurry.obj P.balanced.functor).map (Prod.ext ?_ ?_)
          · exact congrArg (fun t => ε (Center.forget C.carrier) ≫ (Center.forget C.carrier).map t)
              (flip_right_ε C)
          · exact congrArg (fun t => ε (Center.forget D.carrier) ≫ (Center.forget D.carrier).map t)
              (flip_left_ε D)
        · exact congrArg (fun t => ε (Center.forget E.carrier) ≫ (Center.forget E.carrier).map t)
            (swap_comp_ε E.functor).symm
      · intro p q
        refine Eq.trans ?_ ((h.tensor p.swap q.swap).trans ?_)
        · refine congrArg (fun t => t ≫ P.centralIso.hom.app (p.swap ⊗ q.swap)) ?_
          refine congrArg₂ (fun a b => a ≫ b) (uncurry_flip_μ P.balanced.functor _ _) ?_
          refine (uncurry_flip_map P.balanced.functor _).trans ?_
          refine congrArg (Functor.uncurry.obj P.balanced.functor).map (Prod.ext ?_ ?_)
          · exact congrArg
              (fun t => μ (Center.forget C.carrier) _ _ ≫ (Center.forget C.carrier).map t)
              (flip_right_μ C _ _)
          · exact congrArg
              (fun t => μ (Center.forget D.carrier) _ _ ≫ (Center.forget D.carrier).map t)
              (flip_left_μ D _ _)
        · exact congrArg
            (fun t => _ ≫ μ (Center.forget E.carrier) _ _ ≫ (Center.forget E.carrier).map t)
            (swap_comp_μ E.functor p q).symm
    centralIso_halfBraiding := fun p d c =>
      (P.centralIso_halfBraiding p.swap c d).trans
        (congrArg₂ (fun a b => a ≫ b)
          (uncurry_flip_μ P.balanced.functor ((D.right.obj p.1).1, (C.left.obj p.2).1)
            (d, c)).symm
          (congrArg₂ (fun a b => a ≫ b)
            (uncurry_flip_map P.balanced.functor
              (Prod.mkHom ((D.right.obj p.1).2.β d).hom ((C.left.obj p.2).2.β c).hom)).symm
            (congrArg (fun a => a ≫ _) (uncurry_flip_δ P.balanced.functor (d, c)
              ((D.right.obj p.1).1, (C.left.obj p.2).1)).symm))) }

/-- Exchanging the sides of a central algebra twice changes nothing. -/
theorem flip_flip (C : CentralAlg A₁ A₂) : (flip (flip C) : CentralAlg A₁ A₂) = C := by
  have e (m : C.functor.Monoidal) (hm : m = C.monoidal) (h) :
      @CentralAlg.mk k _ A₁ A₂ C.toTensCat C.functor m h C.isCocontinuousBilinear = C := by
    subst hm
    rfl
  refine e (flip (flip C)).monoidal (Functor.Monoidal.toLaxMonoidal_injective _
    (Functor.LaxMonoidal.ext ?_ ?_)) _
  · exact (swap_comp_ε (CategoryTheory.Prod.swap _ _ ⋙ C.functor)).trans (swap_comp_ε C.functor)
  · funext p q
    exact (swap_comp_μ (CategoryTheory.Prod.swap _ _ ⋙ C.functor) p q).trans
      (swap_comp_μ C.functor _ _)

/-- If `E` is a composite with the sides exchanged, it is one of the given central algebras. -/
theorem nonempty_composite_of_flip {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (P : CentralAlg.Composite (flip D) (flip C) (flip E)) :
    Nonempty (CentralAlg.Composite C D E) := by
  have Q : CentralAlg.Composite (flip (flip C)) (flip (flip D)) (flip (flip E)) :=
    Composite.flip P
  exact ⟨flip_flip C ▸ flip_flip D ▸ flip_flip E ▸ Q⟩

end CentralAlg

end MixedLemmas.PrTensor
