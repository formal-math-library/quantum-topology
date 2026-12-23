/-
The lineators of the chain functor of the second zigzag for the outer actions of `Cᴹᵒᵖ`.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataLineator
import Canon.Lemmas.TensorCat.Dual.ZigzagChainMirror

/-!
# The outer lineators of the chain functor of the second zigzag

For a monoidal category `C`, the chain functor `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` of
the second zigzag, with its balancing (`TensorCat.chainMirrorData C`), commutes with the
outer actions `d ⊙ₗ (y, z) = (y, d ⊗ z)` and `(z', u) ⊙ᵣ d = (z' ⊗ d, u)` of `Cᴹᵒᵖ` and with
the actions of `Cᴹᵒᵖ` on itself, by associativity isomorphisms of `C`. With `a`, `b`, `e`
for `z`, `z'`, `d` read in `C`:

* `TensorCat.chainMirrorLeftLineator C`: the left lineator
  `(b ⊗ y) ⊗ (u ⊗ (a ⊗ e)) ≅ ((b ⊗ y) ⊗ (u ⊗ a)) ⊗ e`;
* `TensorCat.chainMirrorRightLineator C`: the right lineator
  `((e ⊗ b) ⊗ y) ⊗ (u ⊗ a) ≅ e ⊗ ((b ⊗ y) ⊗ (u ⊗ a))`;
* `TensorCat.chainMirrorLeftLineator_isCompatible`: the two lineators commute.

The lineators of the chain functor of the first zigzag are in
`Canon.Lemmas.TensorCat.Dual.ZigzagChainLineator`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left lineator of the chain functor of the second zigzag, an associativity
isomorphism of `C`: `(b ⊗ y) ⊗ (u ⊗ (a ⊗ e)) ≅ ((b ⊗ y) ⊗ (u ⊗ a)) ⊗ e`. -/
def chainMirrorLeftIso (e y a b u : C) :
    (b ⊗ y) ⊗ (u ⊗ (a ⊗ e)) ≅ ((b ⊗ y) ⊗ (u ⊗ a)) ⊗ e :=
  ⊗𝟙

/-- The left lineator of the chain functor of the second zigzag is natural in the acting object
`e`. -/
theorem chainMirrorLeftIso_naturality_left {e e' : C} (f : e ⟶ e') (y a b u : C) :
    ((𝟙 b ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 u ⊗ₘ (a ◁ f))) ≫ (chainMirrorLeftIso e' y a b u).hom =
      (chainMirrorLeftIso e y a b u).hom ≫ ((b ⊗ y) ⊗ (u ⊗ a)) ◁ f := by
  unfold chainMirrorLeftIso
  monoidal

/-- The left lineator of the chain functor of the second zigzag is natural in the first variable
`(y, a)`. -/
theorem chainMirrorLeftIso_naturality_middle (e : C) {y y' a a' : C} (g₁ : y ⟶ y')
    (g₂ : a ⟶ a') (b u : C) :
    ((𝟙 b ⊗ₘ g₁) ⊗ₘ (𝟙 u ⊗ₘ (g₂ ▷ e))) ≫ (chainMirrorLeftIso e y' a' b u).hom =
      (chainMirrorLeftIso e y a b u).hom ≫ ((𝟙 b ⊗ₘ g₁) ⊗ₘ (𝟙 u ⊗ₘ g₂)) ▷ e := by
  unfold chainMirrorLeftIso
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The left lineator of the chain functor of the second zigzag is natural in the second variable
`(b, u)`. -/
theorem chainMirrorLeftIso_naturality_right (e y a : C) {b b' u u' : C} (h₁ : b ⟶ b')
    (h₂ : u ⟶ u') :
    ((h₁ ⊗ₘ 𝟙 y) ⊗ₘ (h₂ ⊗ₘ 𝟙 (a ⊗ e))) ≫ (chainMirrorLeftIso e y a b' u').hom =
      (chainMirrorLeftIso e y a b u).hom ≫ ((h₁ ⊗ₘ 𝟙 y) ⊗ₘ (h₂ ⊗ₘ 𝟙 a)) ▷ e := by
  unfold chainMirrorLeftIso
  monoidal

/-- The left lineator of the chain functor of the second zigzag at a tensor product `e' ⊗ e` is
the composite of the lineators at `e'` and at `e`, up to associativity isomorphisms. -/
theorem chainMirrorLeftIso_associativity (e e' y a b u : C) :
    (chainMirrorLeftIso (e' ⊗ e) y a b u).hom ≫ (α_ ((b ⊗ y) ⊗ (u ⊗ a)) e' e).inv =
      ((𝟙 b ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 u ⊗ₘ (α_ a e' e).inv)) ≫
        (chainMirrorLeftIso e y (a ⊗ e') b u).hom ≫ (chainMirrorLeftIso e' y a b u).hom ▷ e := by
  unfold chainMirrorLeftIso
  monoidal

/-- The left lineator of the chain functor of the second zigzag at the unit object is given by the
right unit isomorphisms of `C`. -/
theorem chainMirrorLeftIso_unitality (y a b u : C) :
    (chainMirrorLeftIso (𝟙_ C) y a b u).hom ≫ (ρ_ ((b ⊗ y) ⊗ (u ⊗ a))).hom =
      (𝟙 b ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 u ⊗ₘ (ρ_ a).hom) := by
  unfold chainMirrorLeftIso
  monoidal

/-- The left lineator of the chain functor of the second zigzag commutes with its balancing. -/
theorem chainMirrorLeftIso_balancing (e y a e₁ c e₂ b u : C) :
    (chainMirrorBalancing y (a ⊗ e) e₁ c e₂ b u).hom ≫
        (chainMirrorLeftIso e y a (b ⊗ e₁) ((c ⊗ u) ⊗ e₂)).hom =
      ((𝟙 b ⊗ₘ 𝟙 ((e₁ ⊗ y) ⊗ c)) ⊗ₘ (𝟙 u ⊗ₘ (α_ e₂ a e).inv)) ≫
        (chainMirrorLeftIso e ((e₁ ⊗ y) ⊗ c) (e₂ ⊗ a) b u).hom ≫
          (chainMirrorBalancing y a e₁ c e₂ b u).hom ▷ e := by
  unfold chainMirrorLeftIso chainMirrorBalancing
  monoidal

/-- The right lineator of the chain functor of the second zigzag, an associativity
isomorphism of `C`: `((e ⊗ b) ⊗ y) ⊗ (u ⊗ a) ≅ e ⊗ ((b ⊗ y) ⊗ (u ⊗ a))`. -/
def chainMirrorRightIso (y a b u e : C) :
    ((e ⊗ b) ⊗ y) ⊗ (u ⊗ a) ≅ e ⊗ ((b ⊗ y) ⊗ (u ⊗ a)) :=
  ⊗𝟙

/-- The right lineator of the chain functor of the second zigzag is natural in the first variable
`(y, a)`. -/
theorem chainMirrorRightIso_naturality_left {y y' a a' : C} (g₁ : y ⟶ y') (g₂ : a ⟶ a')
    (b u e : C) :
    ((𝟙 (e ⊗ b) ⊗ₘ g₁) ⊗ₘ (𝟙 u ⊗ₘ g₂)) ≫ (chainMirrorRightIso y' a' b u e).hom =
      (chainMirrorRightIso y a b u e).hom ≫ e ◁ ((𝟙 b ⊗ₘ g₁) ⊗ₘ (𝟙 u ⊗ₘ g₂)) := by
  unfold chainMirrorRightIso
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The right lineator of the chain functor of the second zigzag is natural in the second variable
`(b, u)`. -/
theorem chainMirrorRightIso_naturality_middle (y a : C) {b b' u u' : C} (h₁ : b ⟶ b')
    (h₂ : u ⟶ u') (e : C) :
    (((e ◁ h₁) ⊗ₘ 𝟙 y) ⊗ₘ (h₂ ⊗ₘ 𝟙 a)) ≫ (chainMirrorRightIso y a b' u' e).hom =
      (chainMirrorRightIso y a b u e).hom ≫ e ◁ ((h₁ ⊗ₘ 𝟙 y) ⊗ₘ (h₂ ⊗ₘ 𝟙 a)) := by
  unfold chainMirrorRightIso
  monoidal

/-- The right lineator of the chain functor of the second zigzag is natural in the acting object
`e`. -/
theorem chainMirrorRightIso_naturality_right (y a b u : C) {e e' : C} (f : e ⟶ e') :
    (((f ▷ b) ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 u ⊗ₘ 𝟙 a)) ≫ (chainMirrorRightIso y a b u e').hom =
      (chainMirrorRightIso y a b u e).hom ≫ f ▷ ((b ⊗ y) ⊗ (u ⊗ a)) := by
  unfold chainMirrorRightIso
  monoidal

/-- The right lineator of the chain functor of the second zigzag at a tensor product `e' ⊗ e` is
the composite of the lineators at `e` and at `e'`, up to associativity isomorphisms. -/
theorem chainMirrorRightIso_associativity (y a b u e e' : C) :
    (chainMirrorRightIso y a b u (e' ⊗ e)).hom ≫ (α_ e' e ((b ⊗ y) ⊗ (u ⊗ a))).hom =
      (((α_ e' e b).hom ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 u ⊗ₘ 𝟙 a)) ≫
        (chainMirrorRightIso y a (e ⊗ b) u e').hom ≫ e' ◁ (chainMirrorRightIso y a b u e).hom := by
  unfold chainMirrorRightIso
  monoidal

/-- The right lineator of the chain functor of the second zigzag at the unit object is given by
the left unit isomorphisms of `C`. -/
theorem chainMirrorRightIso_unitality (y a b u : C) :
    (chainMirrorRightIso y a b u (𝟙_ C)).hom ≫ (λ_ ((b ⊗ y) ⊗ (u ⊗ a))).hom =
      ((λ_ b).hom ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 u ⊗ₘ 𝟙 a) := by
  unfold chainMirrorRightIso
  monoidal

/-- The right lineator of the chain functor of the second zigzag commutes with its balancing. -/
theorem chainMirrorRightIso_balancing (y a e₁ c e₂ b u e : C) :
    (chainMirrorBalancing y a e₁ c e₂ (e ⊗ b) u).hom ≫
        (((α_ e b e₁).hom ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 ((c ⊗ u) ⊗ e₂) ⊗ₘ 𝟙 a)) ≫
          (chainMirrorRightIso y a (b ⊗ e₁) ((c ⊗ u) ⊗ e₂) e).hom =
      (chainMirrorRightIso ((e₁ ⊗ y) ⊗ c) (e₂ ⊗ a) b u e).hom ≫
        e ◁ (chainMirrorBalancing y a e₁ c e₂ b u).hom := by
  unfold chainMirrorRightIso chainMirrorBalancing
  monoidal

/-- The left and the right lineator of the chain functor of the second zigzag commute with each
other, up to the associativity isomorphism of `C`. -/
theorem chainMirrorLeftIso_chainMirrorRightIso (e y a b u e' : C) :
    (chainMirrorLeftIso e y a (e' ⊗ b) u).hom ≫ (chainMirrorRightIso y a b u e').hom ▷ e =
      (chainMirrorRightIso y (a ⊗ e) b u e').hom ≫ e' ◁ (chainMirrorLeftIso e y a b u).hom ≫
        (α_ e' ((b ⊗ y) ⊗ (u ⊗ a)) e).inv := by
  unfold chainMirrorLeftIso chainMirrorRightIso
  monoidal

variable (C)

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction
  zigzagMirrorOuterLeftAction zigzagMirrorOuterRightAction zigzagMirrorRightBimodule
  zigzagMirrorLeftBimodule

/-- The chain functor of the second zigzag commutes with the outer left action of `Cᴹᵒᵖ`,
compatibly with its balancing. -/
def chainMirrorLeftLineator : (chainMirrorData C).LeftLineator Cᴹᵒᵖ where
  iso d i j := (chainMirrorLeftIso d.unmop i.1 i.2.unmop j.1.unmop j.2).mop
  naturality_left f i j :=
    congrArg Quiver.Hom.mop
      (chainMirrorLeftIso_naturality_left f.unmop i.1 i.2.unmop j.1.unmop j.2)
  naturality_middle d _ _ g j :=
    congrArg Quiver.Hom.mop
      (chainMirrorLeftIso_naturality_middle d.unmop g.1 g.2.unmop j.1.unmop j.2)
  naturality_right d i _ _ h :=
    congrArg Quiver.Hom.mop
      (chainMirrorLeftIso_naturality_right d.unmop i.1 i.2.unmop h.1.unmop h.2)
  associativity d d' i j :=
    congrArg Quiver.Hom.mop
      (chainMirrorLeftIso_associativity d.unmop d'.unmop i.1 i.2.unmop j.1.unmop j.2)
  unitality i j :=
    congrArg Quiver.Hom.mop (chainMirrorLeftIso_unitality i.1 i.2.unmop j.1.unmop j.2)
  balancing d i ξ j :=
    congrArg Quiver.Hom.mop
      (chainMirrorLeftIso_balancing d.unmop i.1 i.2.unmop ξ.1.unmop ξ.2.1 ξ.2.2.unmop
        j.1.unmop j.2)

/-- The chain functor of the second zigzag commutes with the outer right action of `Cᴹᵒᵖ`,
compatibly with its balancing. -/
def chainMirrorRightLineator : (chainMirrorData C).RightLineator Cᴹᵒᵖ where
  iso i j d := (chainMirrorRightIso i.1 i.2.unmop j.1.unmop j.2 d.unmop).mop
  naturality_left g j d :=
    congrArg Quiver.Hom.mop
      (chainMirrorRightIso_naturality_left g.1 g.2.unmop j.1.unmop j.2 d.unmop)
  naturality_middle i _ _ h d :=
    congrArg Quiver.Hom.mop
      (chainMirrorRightIso_naturality_middle i.1 i.2.unmop h.1.unmop h.2 d.unmop)
  naturality_right i j _ _ f :=
    congrArg Quiver.Hom.mop
      (chainMirrorRightIso_naturality_right i.1 i.2.unmop j.1.unmop j.2 f.unmop)
  associativity i j d d' :=
    congrArg Quiver.Hom.mop
      (chainMirrorRightIso_associativity i.1 i.2.unmop j.1.unmop j.2 d.unmop d'.unmop)
  unitality i j :=
    congrArg Quiver.Hom.mop (chainMirrorRightIso_unitality i.1 i.2.unmop j.1.unmop j.2)
  balancing i ξ j d :=
    congrArg Quiver.Hom.mop
      (chainMirrorRightIso_balancing i.1 i.2.unmop ξ.1.unmop ξ.2.1 ξ.2.2.unmop j.1.unmop j.2
        d.unmop)

/-- The outer lineators of the chain functor of the second zigzag commute with each
other. -/
theorem chainMirrorLeftLineator_isCompatible :
    (chainMirrorLeftLineator C).IsCompatible (chainMirrorRightLineator C) :=
  fun d i j d' =>
    congrArg Quiver.Hom.mop
      (chainMirrorLeftIso_chainMirrorRightIso d.unmop i.1 i.2.unmop j.1.unmop j.2 d'.unmop)

end TensorCat
