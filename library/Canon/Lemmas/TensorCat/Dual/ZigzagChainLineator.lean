/-
The lineators of the chain functor of the zigzag for the outer actions of `C`.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataLineator
import Canon.Lemmas.TensorCat.Dual.ZigzagChain

/-!
# The outer lineators of the chain functor

For a monoidal category `C`, the chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` with
its balancing for the zigzag actions (`TensorCat.chainData C`) commutes with the outer
actions `a ⊙ₗ (x, y) = (a ⊗ x, y)` and `(u, v) ⊙ᵣ c = (u, v ⊗ c)` of `C` and with the
actions of `C` on itself, by associativity isomorphisms of `C`:

* `TensorCat.chainLeftLineator C`: the left lineator
  `((a ⊗ x) ⊗ u) ⊗ (y ⊗ v) ≅ a ⊗ ((x ⊗ u) ⊗ (y ⊗ v))`;
* `TensorCat.chainRightLineator C`: the right lineator
  `(x ⊗ u) ⊗ (y ⊗ (v ⊗ c)) ≅ ((x ⊗ u) ⊗ (y ⊗ v)) ⊗ c`;
* `TensorCat.chainLeftLineator_isCompatible`: the two lineators commute.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left lineator of the chain functor, an associativity isomorphism of `C`:
`((a ⊗ x) ⊗ u) ⊗ (y ⊗ v) ≅ a ⊗ ((x ⊗ u) ⊗ (y ⊗ v))`. -/
def chainLeftIso (a x y u v : C) : ((a ⊗ x) ⊗ u) ⊗ (y ⊗ v) ≅ a ⊗ ((x ⊗ u) ⊗ (y ⊗ v)) :=
  ⊗𝟙

/-- The left lineator of the chain functor is natural in the acting object `a`. -/
theorem chainLeftIso_naturality_left {a a' : C} (f : a ⟶ a') (x y u v : C) :
    (((f ▷ x) ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 y ⊗ₘ 𝟙 v)) ≫ (chainLeftIso a' x y u v).hom =
      (chainLeftIso a x y u v).hom ≫ f ▷ ((x ⊗ u) ⊗ (y ⊗ v)) := by
  unfold chainLeftIso
  monoidal

/-- The left lineator of the chain functor is natural in the first variable `(x, y)`. -/
theorem chainLeftIso_naturality_middle (a : C) {x x' y y' : C} (g₁ : x ⟶ x') (g₂ : y ⟶ y')
    (u v : C) :
    (((a ◁ g₁) ⊗ₘ 𝟙 u) ⊗ₘ (g₂ ⊗ₘ 𝟙 v)) ≫ (chainLeftIso a x' y' u v).hom =
      (chainLeftIso a x y u v).hom ≫ a ◁ ((g₁ ⊗ₘ 𝟙 u) ⊗ₘ (g₂ ⊗ₘ 𝟙 v)) := by
  unfold chainLeftIso
  monoidal

/-- The left lineator of the chain functor is natural in the second variable `(u, v)`. -/
theorem chainLeftIso_naturality_right (a x y : C) {u u' v v' : C} (h₁ : u ⟶ u') (h₂ : v ⟶ v') :
    ((𝟙 (a ⊗ x) ⊗ₘ h₁) ⊗ₘ (𝟙 y ⊗ₘ h₂)) ≫ (chainLeftIso a x y u' v').hom =
      (chainLeftIso a x y u v).hom ≫ a ◁ ((𝟙 x ⊗ₘ h₁) ⊗ₘ (𝟙 y ⊗ₘ h₂)) := by
  unfold chainLeftIso
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The left lineator of the chain functor at a tensor product `a ⊗ a'` is the composite of the
lineators at `a` and at `a'`, up to associativity isomorphisms. -/
theorem chainLeftIso_associativity (a a' x y u v : C) :
    (chainLeftIso (a ⊗ a') x y u v).hom ≫ (α_ a a' ((x ⊗ u) ⊗ (y ⊗ v))).hom =
      (((α_ a a' x).hom ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 y ⊗ₘ 𝟙 v)) ≫ (chainLeftIso a (a' ⊗ x) y u v).hom ≫
        a ◁ (chainLeftIso a' x y u v).hom := by
  unfold chainLeftIso
  monoidal

/-- The left lineator of the chain functor at the unit object is given by the left unit
isomorphisms. -/
theorem chainLeftIso_unitality (x y u v : C) :
    (chainLeftIso (𝟙_ C) x y u v).hom ≫ (λ_ ((x ⊗ u) ⊗ (y ⊗ v))).hom =
      ((λ_ x).hom ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 y ⊗ₘ 𝟙 v) := by
  unfold chainLeftIso
  monoidal

/-- The left lineator of the chain functor commutes with its balancing for the zigzag actions. -/
theorem chainLeftIso_balancing (a x y c₁ d c₂ u v : C) :
    (chainBalancing (a ⊗ x) y c₁ d c₂ u v).hom ≫
        (chainLeftIso a x y ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v)).hom =
      (((α_ a x c₁).hom ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 ((d ⊗ y) ⊗ c₂) ⊗ₘ 𝟙 v)) ≫
        (chainLeftIso a (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) u v).hom ≫
          a ◁ (chainBalancing x y c₁ d c₂ u v).hom := by
  unfold chainLeftIso chainBalancing
  monoidal

/-- The right lineator of the chain functor, an associativity isomorphism of `C`:
`(x ⊗ u) ⊗ (y ⊗ (v ⊗ c)) ≅ ((x ⊗ u) ⊗ (y ⊗ v)) ⊗ c`. -/
def chainRightIso (x y u v c : C) : (x ⊗ u) ⊗ (y ⊗ (v ⊗ c)) ≅ ((x ⊗ u) ⊗ (y ⊗ v)) ⊗ c :=
  ⊗𝟙

/-- The right lineator of the chain functor is natural in the first variable `(x, y)`. -/
theorem chainRightIso_naturality_left {x x' y y' : C} (g₁ : x ⟶ x') (g₂ : y ⟶ y') (u v c : C) :
    ((g₁ ⊗ₘ 𝟙 u) ⊗ₘ (g₂ ⊗ₘ 𝟙 (v ⊗ c))) ≫ (chainRightIso x' y' u v c).hom =
      (chainRightIso x y u v c).hom ≫ ((g₁ ⊗ₘ 𝟙 u) ⊗ₘ (g₂ ⊗ₘ 𝟙 v)) ▷ c := by
  unfold chainRightIso
  monoidal

/-- The right lineator of the chain functor is natural in the second variable `(u, v)`. -/
theorem chainRightIso_naturality_middle (x y : C) {u u' v v' : C} (h₁ : u ⟶ u') (h₂ : v ⟶ v')
    (c : C) :
    ((𝟙 x ⊗ₘ h₁) ⊗ₘ (𝟙 y ⊗ₘ (h₂ ▷ c))) ≫ (chainRightIso x y u' v' c).hom =
      (chainRightIso x y u v c).hom ≫ ((𝟙 x ⊗ₘ h₁) ⊗ₘ (𝟙 y ⊗ₘ h₂)) ▷ c := by
  unfold chainRightIso
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The right lineator of the chain functor is natural in the acting object `c`. -/
theorem chainRightIso_naturality_right (x y u v : C) {c c' : C} (f : c ⟶ c') :
    ((𝟙 x ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 y ⊗ₘ (v ◁ f))) ≫ (chainRightIso x y u v c').hom =
      (chainRightIso x y u v c).hom ≫ ((x ⊗ u) ⊗ (y ⊗ v)) ◁ f := by
  unfold chainRightIso
  monoidal

/-- The right lineator of the chain functor at a tensor product `c ⊗ c'` is the composite of the
lineators at `c` and at `c'`, up to associativity isomorphisms. -/
theorem chainRightIso_associativity (x y u v c c' : C) :
    (chainRightIso x y u v (c ⊗ c')).hom ≫ (α_ ((x ⊗ u) ⊗ (y ⊗ v)) c c').inv =
      ((𝟙 x ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 y ⊗ₘ (α_ v c c').inv)) ≫ (chainRightIso x y u (v ⊗ c) c').hom ≫
        (chainRightIso x y u v c).hom ▷ c' := by
  unfold chainRightIso
  monoidal

/-- The right lineator of the chain functor at the unit object is given by the right unit
isomorphisms. -/
theorem chainRightIso_unitality (x y u v : C) :
    (chainRightIso x y u v (𝟙_ C)).hom ≫ (ρ_ ((x ⊗ u) ⊗ (y ⊗ v))).hom =
      (𝟙 x ⊗ₘ 𝟙 u) ⊗ₘ (𝟙 y ⊗ₘ (ρ_ v).hom) := by
  unfold chainRightIso
  monoidal

/-- The right lineator of the chain functor commutes with its balancing for the zigzag actions. -/
theorem chainRightIso_balancing (x y c₁ d c₂ u v c : C) :
    (chainBalancing x y c₁ d c₂ u (v ⊗ c)).hom ≫
        ((𝟙 x ⊗ₘ 𝟙 ((c₁ ⊗ u) ⊗ d)) ⊗ₘ (𝟙 y ⊗ₘ (α_ c₂ v c).inv)) ≫
          (chainRightIso x y ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v) c).hom =
      (chainRightIso (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) u v c).hom ≫
        (chainBalancing x y c₁ d c₂ u v).hom ▷ c := by
  unfold chainRightIso chainBalancing
  monoidal

/-- The left and the right lineator of the chain functor commute with each other, up to the
associativity isomorphism of `C`. -/
theorem chainLeftIso_chainRightIso (a x y u v c : C) :
    (chainLeftIso a x y u (v ⊗ c)).hom ≫ a ◁ (chainRightIso x y u v c).hom =
      (chainRightIso (a ⊗ x) y u v c).hom ≫ (chainLeftIso a x y u v).hom ▷ c ≫
        (α_ a ((x ⊗ u) ⊗ (y ⊗ v)) c).hom := by
  unfold chainLeftIso chainRightIso
  monoidal

variable (C)

attribute [local instance] zigzagRightAction zigzagLeftAction zigzagOuterLeftAction
  zigzagOuterRightAction zigzagRightBimodule zigzagLeftBimodule

/-- The chain functor commutes with the outer left action of `C`, compatibly with its
balancing. -/
def chainLeftLineator : (chainData C).LeftLineator C where
  iso a i j := chainLeftIso a i.1 i.2 j.1 j.2
  naturality_left f i j := chainLeftIso_naturality_left f i.1 i.2 j.1 j.2
  naturality_middle a _ _ g j := chainLeftIso_naturality_middle a g.1 g.2 j.1 j.2
  naturality_right a i _ _ h := chainLeftIso_naturality_right a i.1 i.2 h.1 h.2
  associativity a a' i j := chainLeftIso_associativity a a' i.1 i.2 j.1 j.2
  unitality i j := chainLeftIso_unitality i.1 i.2 j.1 j.2
  balancing a i ξ j := chainLeftIso_balancing a i.1 i.2 ξ.1 ξ.2.1.unmop ξ.2.2 j.1 j.2

/-- The chain functor commutes with the outer right action of `C`, compatibly with its
balancing. -/
def chainRightLineator : (chainData C).RightLineator C where
  iso i j c := chainRightIso i.1 i.2 j.1 j.2 c
  naturality_left g j c := chainRightIso_naturality_left g.1 g.2 j.1 j.2 c
  naturality_middle i _ _ h c := chainRightIso_naturality_middle i.1 i.2 h.1 h.2 c
  naturality_right i j _ _ f := chainRightIso_naturality_right i.1 i.2 j.1 j.2 f
  associativity i j c c' := chainRightIso_associativity i.1 i.2 j.1 j.2 c c'
  unitality i j := chainRightIso_unitality i.1 i.2 j.1 j.2
  balancing i ξ j c := chainRightIso_balancing i.1 i.2 ξ.1 ξ.2.1.unmop ξ.2.2 j.1 j.2 c

/-- The outer lineators of the chain functor commute with each other. -/
theorem chainLeftLineator_isCompatible :
    (chainLeftLineator C).IsCompatible (chainRightLineator C) :=
  fun a i j c => chainLeftIso_chainRightIso a i.1 i.2 j.1 j.2 c

end TensorCat
