/-
The componentwise product on the relative tensor product of two central algebras is balanced
in both pairs of variables.
-/
import Canon.Lemmas.PrTensor.BalancedBiExtension
import Canon.Lemmas.PrTensor.CentralTensorLinear
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# The balanced product of a composite of central algebras

Let `C` be an `A₁`–`A₂`-central algebra, `D` an `A₂`–`A₃`-central algebra and
`b : C × D → P` a cocontinuous `A₂`-balanced functor. The functor of four variables
`(c₁, d₁, c₂, d₂) ↦ b (c₁ ⊗ c₂, d₁ ⊗ d₂)` is balanced in `(c₂, d₂)` through the half-braiding
of `D` and in `(c₁, d₁)` through that of `C`. The two balancings commute because the central
functors are braided: `A₂` acts on `C` through its reversed braiding and on `D` through its
braiding (`PrTensor.CentralAlg.productBalancing_comm`).

* `PrTensor.CentralAlg.doublyBalancedProduct`: the functor as a `PrTensor.DoublyBalanced`.
-/

universe u

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

section Restrict

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalRightAction A M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction A N']
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A cocontinuous balanced functor precomposed with cocontinuous module functors in its two
variables. -/
noncomputable def precompBalanced (b : TensorCat.BalancedFunctor k A M' N' L)
    (hb : IsCocontinuousBilinear k b.functor) (F : M ⥤ M') [F.RightLinear A] (G : N ⥤ N')
    [G.LeftLinear A] (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G) :
    (cocontinuousBalanced k A M N L).FullSubcategory :=
  ⟨{ functor := F ⋙ b.functor ⋙ (Functor.whiskeringLeft N N' L).obj G
     isRightExactBilinear := (hb.precomp hF hG).isRightExactBilinear
     balancing := fun m c n => b.restrictBalancing F G m c n
     balancing_naturality := fun f g h => b.restrictBalancing_naturality F G f g h
     pentagon := fun m c c' n => b.restrictBalancing_pentagon F G m c c' n
     triangle := fun m n => b.restrictBalancing_triangle F G m n },
   hb.precomp hF hG⟩

/-- Morphisms of cocontinuous balanced functors agree if their components do. -/
theorem balanced_hom_ext {F G : (cocontinuousBalanced k A M N L).FullSubcategory} {f g : F ⟶ G}
    (h : ∀ m n, (f.hom.natTrans.app m).app n = (g.hom.natTrans.app m).app n) : f = g := by
  apply ObjectProperty.hom_ext
  apply TensorCat.BalancedFunctor.Hom.ext
  ext m n
  exact h m n

end Restrict

section Crossing

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- Two central objects `x`, `y` move to the right of `c₂`; exchanging them afterwards is
crossing `x` over `y` on the way. -/
private theorem crossing_exchange {c₁ c₂ x y t t' : M} (s : x ⊗ c₂ ⟶ c₂ ⊗ x)
    (sxy : x ⊗ y ⟶ y ⊗ x) (st : x ⊗ (c₂ ⊗ y) ⟶ (c₂ ⊗ y) ⊗ x) (m : x ⊗ y ⟶ t)
    (m' : y ⊗ x ⟶ t') (F : t ⟶ t')
    (hst : st = (α_ x c₂ y).inv ≫ s ▷ y ≫ (α_ c₂ x y).hom ≫ c₂ ◁ sxy ≫ (α_ c₂ y x).inv)
    (h : m ≫ F = sxy ≫ m') :
    ((α_ c₁ x (c₂ ⊗ y)).hom ≫ c₁ ◁ st ≫ (α_ c₁ (c₂ ⊗ y) x).inv) ≫ (α_ c₁ c₂ y).inv ▷ x ≫
        (α_ (c₁ ⊗ c₂) y x).hom ≫ (c₁ ⊗ c₂) ◁ m' =
      ((α_ (c₁ ⊗ x) c₂ y).inv ≫ ((α_ c₁ x c₂).hom ≫ c₁ ◁ s ≫ (α_ c₁ c₂ x).inv) ▷ y ≫
        (α_ (c₁ ⊗ c₂) x y).hom ≫ (c₁ ⊗ c₂) ◁ m) ≫ (c₁ ⊗ c₂) ◁ F := by
  subst hst
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h]
  monoidal

/-- Two central objects `x`, `y` enter from the left; `y` crosses `x` on the way. -/
private theorem crossing_exchange' {d₁ d₂ x y t t' : M} (s : y ⊗ d₁ ⟶ d₁ ⊗ y)
    (syx : y ⊗ x ⟶ x ⊗ y) (st : y ⊗ (x ⊗ d₁) ⟶ (x ⊗ d₁) ⊗ y) (p : t ⟶ x ⊗ y)
    (p' : t' ⟶ y ⊗ x) (G : t ⟶ t')
    (hst : st = (α_ y x d₁).inv ≫ syx ▷ d₁ ≫ (α_ x y d₁).hom ≫ x ◁ s ≫ (α_ x d₁ y).inv)
    (h : G ≫ p' ≫ syx = p) :
    G ▷ (d₁ ⊗ d₂) ≫ (p' ▷ (d₁ ⊗ d₂) ≫ (α_ y x (d₁ ⊗ d₂)).hom) ≫ y ◁ (α_ x d₁ d₂).inv ≫
        (α_ y (x ⊗ d₁) d₂).inv ≫ st ▷ d₂ ≫ (α_ (x ⊗ d₁) y d₂).hom =
      (p ▷ (d₁ ⊗ d₂) ≫ (α_ x y (d₁ ⊗ d₂)).hom) ≫
        x ◁ ((α_ y d₁ d₂).inv ≫ s ▷ d₂ ≫ (α_ d₁ y d₂).hom) ≫ (α_ x d₁ (y ⊗ d₂)).inv := by
  subst hst h
  monoidal

/-- A morphism into a product behind `c`, followed by a left inverse. -/
private theorem whiskerLeft_cancel {c x y t : M} {p : t ⟶ x ⊗ y} {q : x ⊗ y ⟶ t}
    (h : p ≫ q = 𝟙 t) :
    (c ◁ p ≫ (α_ c x y).inv) ≫ (α_ c x y).hom ≫ c ◁ q = 𝟙 (c ⊗ t) := by
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_id]

end Crossing

section Chains

variable {C₀ : Type*} [Category C₀]

/-- Two balancings with morphisms of the two variables around them: the outer morphisms move
outwards past the balancings. -/
private theorem chain_two {x₀ x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ z₁ z₂ z₃ : C₀} {f₁ : x₀ ⟶ x₁}
    {β₁ : x₁ ⟶ x₂} {g₁ : x₂ ⟶ x₃} {f₂ : x₃ ⟶ x₄} {β₂ : x₄ ⟶ x₅} {g₂ : x₅ ⟶ x₆}
    {f₂' : x₂ ⟶ y₁} {g₁' : y₁ ⟶ x₄} {β₂' : y₁ ⟶ y₂} {g₁'' : y₂ ⟶ x₅} {f₂'' : x₁ ⟶ y₃}
    {β₁' : y₃ ⟶ y₁} {m : y₃ ⟶ z₁} {β : z₁ ⟶ z₂} {n : z₂ ⟶ z₃} {i : z₃ ⟶ y₂} {j : z₂ ⟶ y₂}
    (e₄ : g₁ ≫ f₂ = f₂' ≫ g₁') (e₃ : g₁' ≫ β₂ = β₂' ≫ g₁'')
    (e₁ : β₁ ≫ f₂' = f₂'' ≫ β₁') (e₂ : β₁' ≫ β₂' = m ≫ β ≫ j) (ej : j = n ≫ i) :
    (f₁ ≫ β₁ ≫ g₁) ≫ f₂ ≫ β₂ ≫ g₂ = (f₁ ≫ f₂'' ≫ m) ≫ β ≫ n ≫ i ≫ g₁'' ≫ g₂ := by
  simp only [Category.assoc]
  rw [reassoc_of% e₄, reassoc_of% e₃, reassoc_of% e₁, reassoc_of% e₂, ej, Category.assoc]

/-- A square through a morphism, a balancing and a morphism. -/
private theorem chain_square {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : C₀} {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂}
    {r : x₂ ⟶ x₃} {p' : y₀ ⟶ y₁} {q' : y₁ ⟶ y₂} {r' : y₂ ⟶ y₃} {u₀ : x₀ ⟶ y₀}
    {u₁ : x₁ ⟶ y₁} {u₂ : x₂ ⟶ y₂} {u₃ : x₃ ⟶ y₃} (e₁ : u₀ ≫ p' = p ≫ u₁)
    (e₂ : u₁ ≫ q' = q ≫ u₂) (e₃ : u₂ ≫ r' = r ≫ u₃) :
    u₀ ≫ p' ≫ q' ≫ r' = (p ≫ q ≫ r) ≫ u₃ := by
  rw [reassoc_of% e₁, reassoc_of% e₂, e₃, Category.assoc, Category.assoc]

/-- Morphisms of both variables through a morphism, a balancing and a morphism. -/
private theorem chain_naturality {x₀ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : C₀}
    {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {u : x₃ ⟶ x₄} {v : x₄ ⟶ x₅}
    {u₀ : x₀ ⟶ y₁} {v₀ : y₁ ⟶ y₂} {p' : y₂ ⟶ y₃} {q' : y₃ ⟶ y₄} {r' : y₄ ⟶ x₅}
    {pm : y₁ ⟶ y₅} {u₁ : x₁ ⟶ y₅} {v₁ : y₅ ⟶ y₃} {qm : y₅ ⟶ y₆} {v₂ : y₆ ⟶ y₄}
    {u₂ : x₂ ⟶ y₆} {rm : y₆ ⟶ y₇} {vm : y₇ ⟶ x₅}
    (e₁ : u₀ ≫ pm = p ≫ u₁) (e₂ : v₀ ≫ p' = pm ≫ v₁) (e₃ : q ≫ u₂ = u₁ ≫ qm)
    (e₄ : v₁ ≫ q' = qm ≫ v₂) {um : x₃ ⟶ y₇} (e₅ : r ≫ um = u₂ ≫ rm)
    (e₆ : rm ≫ vm = v₂ ≫ r') (hu : u ≫ v = um ≫ vm := by rfl) :
    (p ≫ q ≫ r) ≫ u ≫ v = (u₀ ≫ v₀) ≫ p' ≫ q' ≫ r' := by
  simp only [Category.assoc]
  rw [reassoc_of% e₂, reassoc_of% e₁, reassoc_of% e₄, ← reassoc_of% e₃, ← e₆,
    ← reassoc_of% e₅, hu]

/-- An exchange law of which the last factor on each side is an identity. -/
private theorem of_comp_id {x y z x' : C₀} {p : x ⟶ y} {u : y ⟶ z} {v : z ⟶ z}
    {u₀ : x ⟶ x'} {v₀ : x' ⟶ x'} {q : x' ⟶ z} (hv : v = 𝟙 z) (hv₀ : v₀ = 𝟙 x')
    (h : p ≫ u ≫ v = (u₀ ≫ v₀) ≫ q) : p ≫ u = u₀ ≫ q := by
  subst hv hv₀
  simpa using h

end Chains

namespace CentralAlg

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
attribute [local instance] CentralAlg.tensorLeftLeftLinear CentralAlg.tensorRightLeftLinear
  CentralAlg.tensorLeftRightLinear CentralAlg.tensorRightRightLinear

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃}
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable (b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P)
  (hb : IsCocontinuousBilinear k b.functor)

/-- The balancing in `(c₁, d₁)` of `b (c₁ ⊗ c₂, d₁ ⊗ d₂)`. -/
noncomputable def productBalancing (c₁ : C.carrier) (a : A₂.carrier) (d₁ : D.carrier)
    (c₂ : C.carrier) (d₂ : D.carrier) :
    (b.functor.obj ((c₁ ⊙ᵣ a) ⊗ c₂)).obj (d₁ ⊗ d₂) ≅
      (b.functor.obj (c₁ ⊗ c₂)).obj ((a ⊙ₗ d₁) ⊗ d₂) :=
  b.restrictBalancing (tensorRight c₂) (tensorRight d₂) c₁ a d₁

/-- The balancing in `(c₂, d₂)` of `b (c₁ ⊗ c₂, d₁ ⊗ d₂)`. -/
noncomputable def productBalancing' (c₁ : C.carrier) (d₁ : D.carrier) (c₂ : C.carrier)
    (a : A₂.carrier) (d₂ : D.carrier) :
    (b.functor.obj (c₁ ⊗ c₂ ⊙ᵣ a)).obj (d₁ ⊗ d₂) ≅
      (b.functor.obj (c₁ ⊗ c₂)).obj (d₁ ⊗ a ⊙ₗ d₂) :=
  b.restrictBalancing (tensorLeft c₁) (tensorLeft d₁) c₂ a d₂

/-- The balancing in the first pair is the half-braiding of `C`, the balancing and an
associator. -/
theorem productBalancing_hom (c₁ : C.carrier) (a : A₂.carrier) (d₁ : D.carrier)
    (c₂ : C.carrier) (d₂ : D.carrier) :
    (productBalancing b c₁ a d₁ c₂ d₂).hom =
      (b.functor.map ((α_ c₁ (C.right.obj a).1 c₂).hom ≫ c₁ ◁ ((C.right.obj a).2.β c₂).hom ≫
          (α_ c₁ c₂ (C.right.obj a).1).inv)).app (d₁ ⊗ d₂) ≫
        (b.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (b.functor.obj (c₁ ⊗ c₂)).map (α_ (D.left.obj a).1 d₁ d₂).inv :=
  rfl

/-- The balancing in the second pair is an associator, the balancing and the half-braiding
of `D`. -/
theorem productBalancing'_hom (c₁ : C.carrier) (d₁ : D.carrier) (c₂ : C.carrier)
    (a : A₂.carrier) (d₂ : D.carrier) :
    (productBalancing' b c₁ d₁ c₂ a d₂).hom =
      (b.functor.map (α_ c₁ c₂ (C.right.obj a).1).inv).app (d₁ ⊗ d₂) ≫
        (b.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (b.functor.obj (c₁ ⊗ c₂)).map ((α_ (D.left.obj a).1 d₁ d₂).inv ≫
            ((D.left.obj a).2.β d₁).hom ▷ d₂ ≫ (α_ d₁ (D.left.obj a).1 d₂).hom) :=
  congrArg (fun t => _ ≫ _ ≫ (b.functor.obj (c₁ ⊗ c₂)).map t) (Category.assoc _ _ _)

/-- A morphism of the first variable moves across a balancing. -/
theorem balancing_hom_comp_map {c c' : C.carrier} (f : c ⟶ c') (a : A₂.carrier)
    (d : D.carrier) :
    (b.balancing c a d).hom ≫ (b.functor.map f).app (a ⊙ₗ d) =
      (b.functor.map (f ▷ (C.right.obj a).1)).app d ≫ (b.balancing c' a d).hom := by
  have h := b.balancing_naturality f (𝟙 a) (𝟙 d)
  rw [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id,
    MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- A morphism of the second variable moves across a balancing. -/
theorem balancing_hom_comp_map' (c : C.carrier) (a : A₂.carrier) {d d' : D.carrier}
    (g : d ⟶ d') :
    (b.functor.obj (c ⊙ᵣ a)).map g ≫ (b.balancing c a d').hom =
      (b.balancing c a d).hom ≫ (b.functor.obj c).map ((D.left.obj a).1 ◁ g) := by
  have h := b.balancing_naturality (𝟙 c) (𝟙 a) g
  rw [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id,
    MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp,
    Category.id_comp] at h
  exact h

/-- A morphism of the acting category moves across a balancing. -/
theorem map_comp_balancing_hom (c : C.carrier) {a a' : A₂.carrier} (g : a ⟶ a')
    (d : D.carrier) :
    (b.functor.map (c ◁ (C.right.map g).f)).app d ≫ (b.balancing c a' d).hom =
      (b.balancing c a d).hom ≫ (b.functor.obj c).map ((D.left.map g).f ▷ d) := by
  have h := b.balancing_naturality (𝟙 c) g (𝟙 d)
  rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id (b.functor.obj _), CategoryTheory.Functor.map_id b.functor,
    NatTrans.id_app, Category.id_comp, Category.id_comp] at h
  exact h

/-- Two balancings in turn, through the balancing of the product of the acting objects. -/
theorem balancing_hom_comp_balancing_hom (c : C.carrier) (a a' : A₂.carrier) (d : D.carrier) :
    (b.balancing (c ⊙ᵣ a) a' d).hom ≫ (b.balancing c a (a' ⊙ₗ d)).hom =
      (b.functor.map ((α_ c (C.right.obj a).1 (C.right.obj a').1).hom ≫
          c ◁ (μ C.right a a').f)).app d ≫
        (b.balancing c (a ⊗ a') d).hom ≫
          (b.functor.obj c).map ((δ D.left a a').f ▷ d ≫
            (α_ (D.left.obj a).1 (D.left.obj a').1 d).hom) := by
  have h := b.pentagon c a a' d
  rw [leftAction_actionAssocIso_hom] at h
  have e : (αᵣ c a a').hom ≫ (α_ c (C.right.obj a).1 (C.right.obj a').1).hom ≫
      c ◁ (μ C.right a a').f = 𝟙 (c ⊙ᵣ (a ⊗ a')) := by
    rw [rightAction_actionAssocIso_hom]
    exact whiskerLeft_cancel (congrArg Center.Hom.f (Functor.Monoidal.δ_μ C.right a a'))
  have hid : (b.functor.map (αᵣ c a a').hom).app d ≫
      (b.functor.map ((α_ c (C.right.obj a).1 (C.right.obj a').1).hom ≫
        c ◁ (μ C.right a a').f)).app d = 𝟙 _ :=
    (NatTrans.comp_app _ _ _).symm.trans
      ((congrArg (fun t => NatTrans.app t d) ((b.functor.map_comp _ _).symm.trans
        ((congrArg b.functor.map e).trans (b.functor.map_id _)))).trans (NatTrans.id_app _ _))
  exact (cancel_epi ((b.functor.map (αᵣ c a a').hom).app d)).1 (h.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hid).trans (Category.id_comp _))).symm)

/-- A composite of two morphisms of the first variable, followed by a morphism. -/
theorem map₂_app {X₁ X₂ X₃ : C.carrier} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (d : D.carrier) {Z : P}
    (r : (b.functor.obj X₃).obj d ⟶ Z) :
    (b.functor.map (f ≫ g)).app d ≫ r =
      (b.functor.map f).app d ≫ (b.functor.map g).app d ≫ r := by
  simp

/-- Exchanging the acting object of a balancing along a morphism `g`. -/
theorem map_comp_balancing_hom_comp_map {z c : C.carrier} {a a' : A₂.carrier}
    (f : z ⟶ c ⊗ (C.right.obj a).1) (g : a ⟶ a') (d : D.carrier) {d' : D.carrier}
    (h : (D.left.obj a').1 ⊗ d ⟶ d') :
    (b.functor.map (f ≫ c ◁ (C.right.map g).f)).app d ≫ (b.balancing c a' d).hom ≫
        (b.functor.obj c).map h =
      (b.functor.map f).app d ≫ (b.balancing c a d).hom ≫
        (b.functor.obj c).map ((D.left.map g).f ▷ d ≫ h) := by
  have e := map_comp_balancing_hom b c g d
  refine (map₂_app b _ _ d _).trans (congrArg ((b.functor.map f).app d ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (b.functor.obj c).map h) e).trans
    ((Category.assoc _ _ _).trans
      (congrArg ((b.balancing c a d).hom ≫ ·) ((b.functor.obj c).map_comp _ _).symm)))

/-- Three morphisms of the first variable as one. -/
theorem map₃_app {X₁ X₂ X₃ X₄ : C.carrier} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₄)
    (d : D.carrier) :
    (b.functor.map f).app d ≫ (b.functor.map g).app d ≫ (b.functor.map h).app d =
      (b.functor.map (f ≫ g ≫ h)).app d := by
  simp

/-- Four morphisms of the second variable as one. -/
theorem obj_map₄ (c : C.carrier) {Y₀ Y₁ Y₂ Y₃ Y₄ : D.carrier} (n : Y₀ ⟶ Y₁) (i : Y₁ ⟶ Y₂)
    (g : Y₂ ⟶ Y₃) (h : Y₃ ⟶ Y₄) :
    (b.functor.obj c).map n ≫ (b.functor.obj c).map i ≫ (b.functor.obj c).map g ≫
        (b.functor.obj c).map h =
      (b.functor.obj c).map (n ≫ i ≫ g ≫ h) := by
  simp

/-- The balancings of the product in the two pairs commute. -/
theorem productBalancing_comm (c₁ : C.carrier) (a : A₂.carrier) (d₁ : D.carrier)
    (c₂ : C.carrier) (a' : A₂.carrier) (d₂ : D.carrier) :
    (productBalancing' b (c₁ ⊙ᵣ a) d₁ c₂ a' d₂).hom ≫
        (productBalancing b c₁ a d₁ c₂ (a' ⊙ₗ d₂)).hom =
      (productBalancing b c₁ a d₁ (c₂ ⊙ᵣ a') d₂).hom ≫
        (productBalancing' b c₁ (a ⊙ₗ d₁) c₂ a' d₂).hom := by
  set x : Center C.carrier := C.right.obj a
  set y : Center C.carrier := C.right.obj a'
  set gx : Center D.carrier := D.left.obj a
  set gy : Center D.carrier := D.left.obj a'
  let sx := (α_ c₁ x.1 c₂).hom ≫ c₁ ◁ (x.2.β c₂).hom ≫ (α_ c₁ c₂ x.1).inv
  let gD := (α_ gy.1 d₁ d₂).inv ≫ (gy.2.β d₁).hom ▷ d₂ ≫ (α_ d₁ gy.1 d₂).hom
  let n₀ : ∀ (p q : A₂.carrier), (D.left.obj (p ⊗ q)).1 ⊗ (d₁ ⊗ d₂) ⟶
      ((D.left.obj p).1 ⊗ (D.left.obj q).1) ⊗ (d₁ ⊗ d₂) := fun p q =>
    (δ D.left p q).f ▷ (d₁ ⊗ d₂)
  have hR : (productBalancing b c₁ a d₁ (c₂ ⊙ᵣ a') d₂).hom ≫
        (productBalancing' b c₁ (a ⊙ₗ d₁) c₂ a' d₂).hom =
      (b.functor.map (((α_ c₁ x.1 (c₂ ⊗ y.1)).hom ≫ c₁ ◁ (x.2.β (c₂ ⊗ y.1)).hom ≫
            (α_ c₁ (c₂ ⊗ y.1) x.1).inv) ≫ (α_ c₁ c₂ y.1).inv ▷ x.1 ≫
          (α_ (c₁ ⊗ c₂) y.1 x.1).hom ≫ (c₁ ⊗ c₂) ◁ (μ C.right a' a).f)).app (d₁ ⊗ d₂) ≫
        (b.balancing (c₁ ⊗ c₂) (a' ⊗ a) (d₁ ⊗ d₂)).hom ≫
          (b.functor.obj (c₁ ⊗ c₂)).map
            (n₀ a' a ≫ (α_ gy.1 gx.1 (d₁ ⊗ d₂)).hom ≫
              gy.1 ◁ (α_ gx.1 d₁ d₂).inv ≫ (α_ gy.1 (gx.1 ⊗ d₁) d₂).inv ≫
                (gy.2.β (gx.1 ⊗ d₁)).hom ▷ d₂ ≫ (α_ (gx.1 ⊗ d₁) gy.1 d₂).hom) := by
    rw [productBalancing_hom, productBalancing'_hom]
    refine (chain_two ((b.functor.map (α_ c₁ c₂ y.1).inv).naturality (α_ gx.1 d₁ d₂).inv)
      (balancing_hom_comp_map' b (c₁ ⊗ c₂) a' (α_ gx.1 d₁ d₂).inv)
      (balancing_hom_comp_map b (α_ c₁ c₂ y.1).inv a (d₁ ⊗ d₂))
      (balancing_hom_comp_balancing_hom b (c₁ ⊗ c₂) a' a (d₁ ⊗ d₂))
      (Functor.map_comp _ (n₀ a' a) _)).trans ?_
    exact congr_arg₂ (fun u v => u ≫ (b.balancing (c₁ ⊗ c₂) (a' ⊗ a) (d₁ ⊗ d₂)).hom ≫ v)
      (map₃_app b _ _ _ _) (obj_map₄ b _ _ _ _ _)
  have hL : (productBalancing' b (c₁ ⊙ᵣ a) d₁ c₂ a' d₂).hom ≫
        (productBalancing b c₁ a d₁ c₂ (a' ⊙ₗ d₂)).hom =
      (b.functor.map ((α_ (c₁ ⊗ x.1) c₂ y.1).inv ≫ sx ▷ y.1 ≫
          (α_ (c₁ ⊗ c₂) x.1 y.1).hom ≫ (c₁ ⊗ c₂) ◁ (μ C.right a a').f)).app (d₁ ⊗ d₂) ≫
        (b.balancing (c₁ ⊗ c₂) (a ⊗ a') (d₁ ⊗ d₂)).hom ≫
          (b.functor.obj (c₁ ⊗ c₂)).map
            (n₀ a a' ≫ (α_ gx.1 gy.1 (d₁ ⊗ d₂)).hom ≫
              gx.1 ◁ gD ≫ (α_ gx.1 d₁ (gy.1 ⊗ d₂)).inv) := by
    rw [productBalancing_hom, productBalancing'_hom]
    refine (chain_two ((b.functor.map sx).naturality gD)
      (balancing_hom_comp_map' b (c₁ ⊗ c₂) a gD)
      (balancing_hom_comp_map b sx a' (d₁ ⊗ d₂))
      (balancing_hom_comp_balancing_hom b (c₁ ⊗ c₂) a a' (d₁ ⊗ d₂))
      (Functor.map_comp _ (n₀ a a') _)).trans ?_
    exact congr_arg₂ (fun u v => u ≫ (b.balancing (c₁ ⊗ c₂) (a ⊗ a') (d₁ ⊗ d₂)).hom ≫ v)
      (map₃_app b _ _ _ _) (obj_map₄ b _ _ _ _ _)
  -- exchanging the two acting objects by the braiding of `A₂`
  set g : a ⊗ a' ⟶ a' ⊗ a := (β_ a' a).inv
  have hC : (μ C.right a a').f ≫ (C.right.map g).f = (x.2.β y.1).hom ≫ (μ C.right a' a).f :=
    congrArg Center.Hom.f (PrTensorLemmas.braided_sectR C.isProdBraided a a')
  have hD : (D.left.map g).f ≫ (δ D.left a' a).f ≫ (gy.2.β gx.1).hom = (δ D.left a a').f := by
    have h₁ : μ D.left a' a ≫ D.left.map (β_ a' a).hom =
        (β_ (D.left.obj a') (D.left.obj a)).hom ≫ μ D.left a a' :=
      PrTensorLemmas.braided_sectL D.isProdBraided a' a
    have h₂ : D.left.map g ≫ δ D.left a' a ≫ (β_ (D.left.obj a') (D.left.obj a)).hom =
        δ D.left a a' := by
      rw [← cancel_mono (μ D.left a a'), Category.assoc, Category.assoc, ← h₁,
        Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Functor.Monoidal.δ_μ]
    exact congrArg Center.Hom.f h₂
  have kC := crossing_exchange (c₁ := c₁) (x.2.β c₂).hom (x.2.β y.1).hom
    (x.2.β (c₂ ⊗ y.1)).hom (μ C.right a a').f (μ C.right a' a).f (C.right.map g).f
    (x.2.monoidal c₂ y.1) hC
  have kD := crossing_exchange' (d₂ := d₂) (gy.2.β d₁).hom (gy.2.β gx.1).hom
    (gy.2.β (gx.1 ⊗ d₁)).hom (δ D.left a a').f (δ D.left a' a).f (D.left.map g).f
    (gy.2.monoidal gx.1 d₁) hD
  simp only [Category.assoc] at kD
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine (((congrArg (fun u => (b.functor.map u).app (d₁ ⊗ d₂) ≫
      (b.balancing (c₁ ⊗ c₂) (a' ⊗ a) (d₁ ⊗ d₂)).hom ≫ _) kC)).trans
    ((map_comp_balancing_hom_comp_map b _ g (d₁ ⊗ d₂) _).trans ?_)).symm
  exact congrArg (fun v => _ ≫ _ ≫ (b.functor.obj (c₁ ⊗ c₂)).map v) kD

section Product

/-- A morphism of the first variables moves across the balancing in the second pair. -/
theorem productBalancing'_naturality {c₁ c₁' : C.carrier} (f : c₁ ⟶ c₁') {d₁ d₁' : D.carrier}
    (g : d₁ ⟶ d₁') (c₂ : C.carrier) (a : A₂.carrier) (d₂ : D.carrier) :
    (productBalancing' b c₁ d₁ c₂ a d₂).hom ≫
        (b.functor.map (f ▷ c₂)).app (d₁ ⊗ a ⊙ₗ d₂) ≫
          (b.functor.obj (c₁' ⊗ c₂)).map (g ▷ ((D.left.obj a).1 ⊗ d₂)) =
      ((b.functor.map (f ▷ (c₂ ⊙ᵣ a))).app (d₁ ⊗ d₂) ≫
          (b.functor.obj (c₁' ⊗ c₂ ⊙ᵣ a)).map (g ▷ d₂)) ≫
        (productBalancing' b c₁' d₁' c₂ a d₂).hom := by
  have e₁ : (b.functor.map (f ▷ (c₂ ⊗ (C.right.obj a).1))).app (d₁ ⊗ d₂) ≫
      (b.functor.map (α_ c₁' c₂ (C.right.obj a).1).inv).app (d₁ ⊗ d₂) =
      (b.functor.map (α_ c₁ c₂ (C.right.obj a).1).inv).app (d₁ ⊗ d₂) ≫
        (b.functor.map ((f ▷ c₂) ▷ (C.right.obj a).1)).app (d₁ ⊗ d₂) := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp, associator_inv_naturality_left]
  have e₂ := (b.functor.map (α_ c₁' c₂ (C.right.obj a).1).inv).naturality (g ▷ d₂)
  have e₃ := balancing_hom_comp_map b (f ▷ c₂) a (d₁ ⊗ d₂)
  have e₄ := balancing_hom_comp_map' b (c₁' ⊗ c₂) a (g ▷ d₂)
  let ρ (d : D.carrier) : (D.left.obj a).1 ⊗ (d ⊗ d₂) ⟶ d ⊗ ((D.left.obj a).1 ⊗ d₂) :=
    (α_ (D.left.obj a).1 d d₂).inv ≫ ((D.left.obj a).2.β d).hom ▷ d₂ ≫
      (α_ d (D.left.obj a).1 d₂).hom
  have e₅ := (b.functor.map (f ▷ c₂)).naturality (ρ d₁)
  have e₆ : (b.functor.obj (c₁' ⊗ c₂)).map (ρ d₁) ≫
      (b.functor.obj (c₁' ⊗ c₂)).map (g ▷ ((D.left.obj a).1 ⊗ d₂)) =
      (b.functor.obj (c₁' ⊗ c₂)).map ((D.left.obj a).1 ◁ (g ▷ d₂)) ≫
        (b.functor.obj (c₁' ⊗ c₂)).map (ρ d₁') := by
    simp only [← Functor.map_comp]
    congr 1
    calc
      _ = 𝟙 _ ⊗≫ (((D.left.obj a).2.β d₁).hom ≫ g ▷ (D.left.obj a).1) ▷ d₂ ⊗≫ 𝟙 _ := by
        simp only [ρ]; monoidal
      _ = _ := by rw [← HalfBraiding.naturality]; simp only [ρ]; monoidal
  rw [productBalancing'_hom, productBalancing'_hom]
  exact chain_naturality e₁ e₂ e₃ e₄ e₅ e₆

include hb

/-- The functor `(c₂, d₂) ↦ b (c₁ ⊗ c₂, d₁ ⊗ d₂)` as a cocontinuous balanced functor. -/
noncomputable def productBalanced' (c₁ : C.carrier) (d₁ : D.carrier) :
    (cocontinuousBalanced k A₂.carrier C.carrier D.carrier P).FullSubcategory :=
  precompBalanced b hb (tensorLeft c₁) (tensorLeft d₁)
    (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c₁)
    (D.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 d₁)

/-- The morphism `b (c₁ ⊗ -, g ⊗ -)` of balanced functors. -/
noncomputable def productMapRight (c₁ : C.carrier) {d₁ d₁' : D.carrier} (g : d₁ ⟶ d₁') :
    productBalanced' b hb c₁ d₁ ⟶ productBalanced' b hb c₁ d₁' :=
  ObjectProperty.homMk
    { natTrans :=
        { app := fun c₂ =>
            { app := fun d₂ => (b.functor.obj (c₁ ⊗ c₂)).map (g ▷ d₂)
              naturality := fun d₂ d₂' h => by
                change (b.functor.obj (c₁ ⊗ c₂)).map (d₁ ◁ h) ≫ _ =
                  _ ≫ (b.functor.obj (c₁ ⊗ c₂)).map (d₁' ◁ h)
                rw [← Functor.map_comp, ← Functor.map_comp, whisker_exchange] }
          naturality := fun c₂ c₂' f => by
            ext d₂
            exact ((b.functor.map (c₁ ◁ f)).naturality (g ▷ d₂)).symm }
      comm := fun c₂ a d₂ => by
        have h := productBalancing'_naturality b (𝟙 c₁) g c₂ a d₂
        rw [id_whiskerRight, id_whiskerRight, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app,
          Category.id_comp, Category.id_comp] at h
        exact h }

/-- The morphism `b (f ⊗ -, d₁ ⊗ -)` of balanced functors. -/
noncomputable def productMapLeft {c₁ c₁' : C.carrier} (f : c₁ ⟶ c₁') (d₁ : D.carrier) :
    productBalanced' b hb c₁ d₁ ⟶ productBalanced' b hb c₁' d₁ :=
  ObjectProperty.homMk
    { natTrans :=
        { app := fun c₂ =>
            { app := fun d₂ => (b.functor.map (f ▷ c₂)).app (d₁ ⊗ d₂)
              naturality := fun d₂ d₂' h => (b.functor.map (f ▷ c₂)).naturality (d₁ ◁ h) }
          naturality := fun c₂ c₂' h => by
            ext d₂
            change (b.functor.map (c₁ ◁ h)).app (d₁ ⊗ d₂) ≫
                (b.functor.map (f ▷ c₂')).app (d₁ ⊗ d₂) =
              (b.functor.map (f ▷ c₂)).app (d₁ ⊗ d₂) ≫
                (b.functor.map (c₁' ◁ h)).app (d₁ ⊗ d₂)
            rw [← NatTrans.comp_app, ← Functor.map_comp, whisker_exchange,
              Functor.map_comp, NatTrans.comp_app] }
      comm := fun c₂ a d₂ => by
        have h := productBalancing'_naturality b f (𝟙 d₁) c₂ a d₂
        exact of_comp_id ((congrArg (b.functor.obj _).map (id_whiskerRight _ _)).trans
          ((b.functor.obj _).map_id _)) ((congrArg (b.functor.obj _).map
            (id_whiskerRight _ _)).trans ((b.functor.obj _).map_id _)) h }

/-- The functor `(c₁, d₁) ↦ b (c₁ ⊗ -, d₁ ⊗ -)` to cocontinuous balanced functors. -/
noncomputable def productFunctor :
    C.carrier ⥤ D.carrier ⥤
      (cocontinuousBalanced k A₂.carrier C.carrier D.carrier P).FullSubcategory where
  obj c₁ :=
    { obj := fun d₁ => productBalanced' b hb c₁ d₁
      map := fun g => productMapRight b hb c₁ g
      map_id := fun d₁ => balanced_hom_ext fun c₂ d₂ =>
        (congrArg (b.functor.obj (c₁ ⊗ c₂)).map (id_whiskerRight d₁ d₂)).trans
          (CategoryTheory.Functor.map_id _ _)
      map_comp := fun g g' => balanced_hom_ext fun c₂ d₂ =>
        (congrArg (b.functor.obj (c₁ ⊗ c₂)).map (comp_whiskerRight g g' d₂)).trans
          (Functor.map_comp _ _ _) }
  map f :=
    { app := fun d₁ => productMapLeft b hb f d₁
      naturality := fun _ _ g => balanced_hom_ext fun c₂ d₂ =>
        (b.functor.map (f ▷ c₂)).naturality (g ▷ d₂) }
  map_id c₁ := NatTrans.ext (funext fun d₁ => balanced_hom_ext fun c₂ d₂ =>
    (congrArg (fun t => (b.functor.map t).app (d₁ ⊗ d₂)) (id_whiskerRight c₁ c₂)).trans
      ((congrArg (fun t => NatTrans.app t (d₁ ⊗ d₂)) (b.functor.map_id _)).trans
        (NatTrans.id_app _ _)))
  map_comp f f' := NatTrans.ext (funext fun d₁ => balanced_hom_ext fun c₂ d₂ =>
    (congrArg (fun t => (b.functor.map t).app (d₁ ⊗ d₂)) (comp_whiskerRight f f' c₂)).trans
      ((congrArg (fun t => NatTrans.app t (d₁ ⊗ d₂)) (b.functor.map_comp _ _)).trans
        (NatTrans.comp_app _ _ _)))

/-- The balancing in `(c₁, d₁)` as an isomorphism of balanced functors of `(c₂, d₂)`. -/
noncomputable def productBalancingIso (c₁ : C.carrier) (a : A₂.carrier) (d₁ : D.carrier) :
    ((productFunctor b hb).obj (c₁ ⊙ᵣ a)).obj d₁ ≅ ((productFunctor b hb).obj c₁).obj (a ⊙ₗ d₁) :=
  ObjectProperty.isoMk _ (TensorCat.BalancedFunctor.isoMk
    (NatIso.ofComponents
      (fun c₂ => NatIso.ofComponents (fun d₂ => productBalancing b c₁ a d₁ c₂ d₂)
        (fun {d₂ d₂'} h => by
          let X := (α_ c₁ (C.right.obj a).1 c₂).hom ≫ c₁ ◁ ((C.right.obj a).2.β c₂).hom ≫
            (α_ c₁ c₂ (C.right.obj a).1).inv
          have e₁ := (b.functor.map X).naturality (d₁ ◁ h)
          have e₂ := balancing_hom_comp_map' b (c₁ ⊗ c₂) a (d₁ ◁ h)
          have e₃ : (b.functor.obj (c₁ ⊗ c₂)).map ((D.left.obj a).1 ◁ (d₁ ◁ h)) ≫
              (b.functor.obj (c₁ ⊗ c₂)).map (α_ (D.left.obj a).1 d₁ d₂').inv =
              (b.functor.obj (c₁ ⊗ c₂)).map (α_ (D.left.obj a).1 d₁ d₂).inv ≫
                (b.functor.obj (c₁ ⊗ c₂)).map (((D.left.obj a).1 ⊗ d₁) ◁ h) := by
            simp only [← Functor.map_comp, associator_inv_naturality_right]
          change _ ≫ (productBalancing b c₁ a d₁ c₂ d₂').hom =
            (productBalancing b c₁ a d₁ c₂ d₂).hom ≫ _
          rw [productBalancing_hom, productBalancing_hom]
          exact chain_square e₁ e₂ e₃))
      (fun {c₂ c₂'} f => by
        ext d₂
        have e₁ : (b.functor.map ((c₁ ⊗ (C.right.obj a).1) ◁ f)).app (d₁ ⊗ d₂) ≫
            (b.functor.map ((α_ c₁ (C.right.obj a).1 c₂').hom ≫
              c₁ ◁ ((C.right.obj a).2.β c₂').hom ≫ (α_ c₁ c₂' (C.right.obj a).1).inv)).app
                (d₁ ⊗ d₂) =
            (b.functor.map ((α_ c₁ (C.right.obj a).1 c₂).hom ≫
              c₁ ◁ ((C.right.obj a).2.β c₂).hom ≫ (α_ c₁ c₂ (C.right.obj a).1).inv)).app
                (d₁ ⊗ d₂) ≫
              (b.functor.map ((c₁ ◁ f) ▷ (C.right.obj a).1)).app (d₁ ⊗ d₂) := by
          rw [← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
          congr 2
          calc
            _ = 𝟙 _ ⊗≫ c₁ ◁ ((C.right.obj a).1 ◁ f ≫ ((C.right.obj a).2.β c₂').hom) ⊗≫ 𝟙 _ := by
              monoidal
            _ = _ := by rw [HalfBraiding.naturality]; monoidal
        have e₂ := (balancing_hom_comp_map b (c₁ ◁ f) a (d₁ ⊗ d₂)).symm
        have e₃ := ((b.functor.map (c₁ ◁ f)).naturality (α_ (D.left.obj a).1 d₁ d₂).inv).symm
        change _ ≫ (productBalancing b c₁ a d₁ c₂' d₂).hom =
          (productBalancing b c₁ a d₁ c₂ d₂).hom ≫ _
        rw [productBalancing_hom, productBalancing_hom]
        exact chain_square e₁ e₂ e₃))
    (fun c₂ a' d₂ => productBalancing_comm b c₁ a d₁ c₂ a' d₂))

/-- The functor `(c₁, d₁, c₂, d₂) ↦ b (c₁ ⊗ c₂, d₁ ⊗ d₂)` is balanced in both pairs. -/
noncomputable def doublyBalancedProduct :
    DoublyBalanced k A₂.carrier C.carrier D.carrier A₂.carrier C.carrier D.carrier P where
  functor := productFunctor b hb
  balancing := productBalancingIso b hb
  balancing_naturality f g h := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext c₂ d₂
    exact b.restrictBalancing_naturality (tensorRight c₂) (tensorRight d₂) f g h
  pentagon c a a' d := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext c₂ d₂
    exact b.restrictBalancing_pentagon (tensorRight c₂) (tensorRight d₂) c a a' d
  triangle c d := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext c₂ d₂
    exact b.restrictBalancing_triangle (tensorRight c₂) (tensorRight d₂) c d
  isCocontinuousBilinear c₂ d₂ :=
    hb.precomp (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 c₂)
      (D.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d₂)

end Product

end CentralAlg

end PrTensor
