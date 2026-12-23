/-
The chain functor `(C × Cᴹᵒᵖ) → (Cᴹᵒᵖ × C) → Cᴹᵒᵖ` of the second zigzag and its balancing.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.ZigzagActionMirror
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The chain functor of the second zigzag

For a monoidal category `C`, the functor `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`, with the
products taken in `C` and the value read in `Cᴹᵒᵖ`, is balanced for the actions of
`Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` on `C × Cᴹᵒᵖ` and on `Cᴹᵒᵖ × C` of the second zigzag: with `a` and `b`
for `z` and `z'` read in `C`, the balancing is the associativity isomorphism
`(b ⊗ ((e₁ ⊗ y) ⊗ c)) ⊗ (u ⊗ (e₂ ⊗ a)) ≅ ((b ⊗ e₁) ⊗ y) ⊗ (((c ⊗ u) ⊗ e₂) ⊗ a)` of `C`.

* `TensorCat.chainMirrorFunctor C`: the functor;
* `TensorCat.chainMirrorData C`: the functor with its balancing;
* `TensorCat.chainMirrorSection C`, `TensorCat.chainMirrorFunctorUnitIso C`: the functor
  `d ↦ (𝟙, d)` to the second variable, along which the chain functor at the unit objects is
  the identity of `Cᴹᵒᵖ`.

The chain functor of the first zigzag is in `Canon.Lemmas.TensorCat.Dual.ZigzagChain`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The chain functor of the second zigzag, `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` with the
products taken in `C`, as a functor with values in `Cᴹᵒᵖ`, in curried form. -/
def chainMirrorFunctor : C × Cᴹᵒᵖ ⥤ Cᴹᵒᵖ × C ⥤ Cᴹᵒᵖ where
  obj i :=
    { obj := fun j => mop ((j.1.unmop ⊗ i.1) ⊗ (j.2 ⊗ i.2.unmop))
      map := fun g => ((g.1.unmop ⊗ₘ 𝟙 i.1) ⊗ₘ (g.2 ⊗ₘ 𝟙 i.2.unmop)).mop
      map_id := fun j => by simp
      map_comp := fun g g' => by
        simp only [prod_comp_fst, prod_comp_snd, unmop_comp, ← mop_comp,
          tensorHom_comp_tensorHom, Category.id_comp] }
  map f :=
    { app := fun j => ((𝟙 j.1.unmop ⊗ₘ f.1) ⊗ₘ (𝟙 j.2 ⊗ₘ f.2.unmop)).mop
      naturality := fun j j' g => by
        simp only [← mop_comp, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] }
  map_id i := by
    ext j
    simp
  map_comp f f' := by
    ext j
    simp only [prod_comp_fst, prod_comp_snd, NatTrans.comp_app, unmop_comp, ← mop_comp,
      tensorHom_comp_tensorHom, Category.id_comp]

variable {C}

/-- The chain functor of the second zigzag on objects: `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`,
the products taken in `C`. -/
@[simp]
theorem chainMirrorFunctor_obj_obj (i : C × Cᴹᵒᵖ) (j : Cᴹᵒᵖ × C) :
    ((chainMirrorFunctor C).obj i).obj j = mop ((j.1.unmop ⊗ i.1) ⊗ (j.2 ⊗ i.2.unmop)) :=
  rfl

/-- The chain functor of the second zigzag on a morphism `(g₁, g₂)` of its second variable: `(g₁ ⊗
𝟙) ⊗ (g₂ ⊗ 𝟙)`, read in `C`. -/
theorem chainMirrorFunctor_obj_map (i : C × Cᴹᵒᵖ) {j j' : Cᴹᵒᵖ × C} (g : j ⟶ j') :
    ((chainMirrorFunctor C).obj i).map g =
      ((g.1.unmop ⊗ₘ 𝟙 i.1) ⊗ₘ (g.2 ⊗ₘ 𝟙 i.2.unmop)).mop :=
  rfl

/-- The chain functor of the second zigzag on a morphism `(f₁, f₂)` of its first variable: `(𝟙 ⊗
f₁) ⊗ (𝟙 ⊗ f₂)`, read in `C`. -/
theorem chainMirrorFunctor_map_app {i i' : C × Cᴹᵒᵖ} (f : i ⟶ i') (j : Cᴹᵒᵖ × C) :
    ((chainMirrorFunctor C).map f).app j =
      ((𝟙 j.1.unmop ⊗ₘ f.1) ⊗ₘ (𝟙 j.2 ⊗ₘ f.2.unmop)).mop :=
  rfl

/-- The chain functor of the second zigzag on a pair of morphisms. -/
theorem chainMirrorFunctor_map_app_comp_obj_map {i i' : C × Cᴹᵒᵖ} {j j' : Cᴹᵒᵖ × C}
    (f : i ⟶ i') (g : j ⟶ j') :
    ((chainMirrorFunctor C).map f).app j ≫ ((chainMirrorFunctor C).obj i').map g =
      ((g.1.unmop ⊗ₘ f.1) ⊗ₘ (g.2 ⊗ₘ f.2.unmop)).mop := by
  dsimp only [chainMirrorFunctor_map_app, chainMirrorFunctor_obj_map,
    chainMirrorFunctor_obj_obj]
  simp only [← mop_comp, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

variable (C) in
/-- The functor `d ↦ (𝟙, d)` from `Cᴹᵒᵖ` to `Cᴹᵒᵖ × C`, the object `d` of `Cᴹᵒᵖ` being read
in `C`. -/
def chainMirrorSection : Cᴹᵒᵖ ⥤ Cᴹᵒᵖ × C :=
  unmopFunctor C ⋙ Prod.sectR (𝟙_ Cᴹᵒᵖ) C

variable (C) in
/-- The chain functor of the second zigzag at the unit objects is the identity:
`(𝟙 ⊗ 𝟙) ⊗ (d ⊗ 𝟙) ≅ d`, naturally in `d`. -/
def chainMirrorFunctorUnitIso :
    chainMirrorSection C ⋙ (chainMirrorFunctor C).obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ≅ 𝟭 Cᴹᵒᵖ :=
  NatIso.ofComponents (fun d => ((λ_ (𝟙_ C) ⊗ᵢ ρ_ d.unmop) ≪≫ λ_ d.unmop).mop)
    (fun {d d'} g => by
      refine Quiver.Hom.unmop_inj ?_
      change ((𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ (g.unmop ⊗ₘ 𝟙 (𝟙_ C))) ≫
          ((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ d'.unmop).hom) ≫ (λ_ d'.unmop).hom =
        (((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ d.unmop).hom) ≫ (λ_ d.unmop).hom) ≫ g.unmop
      monoidal)

/-- The balancing of the chain functor of the second zigzag, an associativity isomorphism
of `C`: `(b ⊗ ((e₁ ⊗ y) ⊗ c)) ⊗ (u ⊗ (e₂ ⊗ a)) ≅ ((b ⊗ e₁) ⊗ y) ⊗ (((c ⊗ u) ⊗ e₂) ⊗ a)`. -/
def chainMirrorBalancing (y a e₁ c e₂ b u : C) :
    (b ⊗ ((e₁ ⊗ y) ⊗ c)) ⊗ (u ⊗ (e₂ ⊗ a)) ≅ ((b ⊗ e₁) ⊗ y) ⊗ (((c ⊗ u) ⊗ e₂) ⊗ a) :=
  ⊗𝟙

/-- The balancing of the chain functor of the second zigzag is natural in each of its seven
variables. -/
theorem chainMirrorBalancing_naturality {y y' a a' e₁ e₁' c c' e₂ e₂' b b' u u' : C}
    (f₁ : y ⟶ y') (f₂ : a ⟶ a') (g₁ : e₁ ⟶ e₁') (g₂ : c ⟶ c') (g₃ : e₂ ⟶ e₂') (h₁ : b ⟶ b')
    (h₂ : u ⟶ u') :
    ((h₁ ⊗ₘ ((g₁ ⊗ₘ f₁) ⊗ₘ g₂)) ⊗ₘ (h₂ ⊗ₘ (g₃ ⊗ₘ f₂))) ≫
        (chainMirrorBalancing y' a' e₁' c' e₂' b' u').hom =
      (chainMirrorBalancing y a e₁ c e₂ b u).hom ≫
        (((h₁ ⊗ₘ g₁) ⊗ₘ f₁) ⊗ₘ (((g₂ ⊗ₘ h₂) ⊗ₘ g₃) ⊗ₘ f₂)) := by
  unfold chainMirrorBalancing
  monoidal

/-- The pentagon law of the balancing of the chain functor of the second zigzag: balancing by the
tensor product of two triples of the acting category is balancing by one triple and then by the
other, up to the associativity isomorphisms of the two actions. -/
theorem chainMirrorBalancing_pentagon (y a e₁ c e₂ e₁' c' e₂' b u : C) :
    ((𝟙 b ⊗ₘ ((α_ ((e₁' ⊗ e₁) ⊗ y) c c').inv ≫
            ((α_ e₁' e₁ y).hom ▷ c ≫ (α_ e₁' (e₁ ⊗ y) c).hom) ▷ c')) ⊗ₘ
          (𝟙 u ⊗ₘ (α_ e₂' e₂ a).hom)) ≫
        (chainMirrorBalancing ((e₁ ⊗ y) ⊗ c) (e₂ ⊗ a) e₁' c' e₂' b u).hom ≫
          (chainMirrorBalancing y a e₁ c e₂ (b ⊗ e₁') ((c' ⊗ u) ⊗ e₂')).hom =
      (chainMirrorBalancing y a (e₁' ⊗ e₁) (c ⊗ c') (e₂' ⊗ e₂) b u).hom ≫
        (((α_ b e₁' e₁).inv ⊗ₘ 𝟙 y) ⊗ₘ
          (((α_ ((c ⊗ c') ⊗ u) e₂' e₂).inv ≫
            ((α_ c c' u).hom ▷ e₂' ≫ (α_ c (c' ⊗ u) e₂').hom) ▷ e₂) ⊗ₘ 𝟙 a)) := by
  unfold chainMirrorBalancing
  monoidal

/-- The triangle law of the balancing of the chain functor of the second zigzag: at the unit
triple of the acting category the balancing carries the unit isomorphism of the one action to that
of the other. -/
theorem chainMirrorBalancing_triangle (y a b u : C) :
    (chainMirrorBalancing y a (𝟙_ C) (𝟙_ C) (𝟙_ C) b u).hom ≫
        (((ρ_ b).hom ⊗ₘ 𝟙 y) ⊗ₘ (((ρ_ (𝟙_ C ⊗ u)).hom ≫ (λ_ u).hom) ⊗ₘ 𝟙 a)) =
      (𝟙 b ⊗ₘ ((ρ_ (𝟙_ C ⊗ y)).hom ≫ (λ_ y).hom)) ⊗ₘ (𝟙 u ⊗ₘ (λ_ a).hom) := by
  unfold chainMirrorBalancing
  monoidal

variable (C)

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction

/-- The chain functor of the second zigzag with its balancing for the actions of the second
zigzag. -/
def chainMirrorData : BalancedData (Cᴹᵒᵖ × (C × Cᴹᵒᵖ)) (C × Cᴹᵒᵖ) (Cᴹᵒᵖ × C) Cᴹᵒᵖ where
  functor := chainMirrorFunctor C
  balancing i ξ j :=
    (chainMirrorBalancing i.1 i.2.unmop ξ.1.unmop ξ.2.1 ξ.2.2.unmop j.1.unmop j.2).mop
  balancing_naturality {i i' ξ ξ' j j'} f g h := by
    rw [← Category.assoc, chainMirrorFunctor_map_app_comp_obj_map,
      chainMirrorFunctor_map_app_comp_obj_map, zigzagMirrorRightAction_actionHom,
      zigzagMirrorLeftAction_actionHom]
    exact congrArg Quiver.Hom.mop (chainMirrorBalancing_naturality f.1 f.2.unmop g.1.unmop
      g.2.1 g.2.2.unmop h.1.unmop h.2)
  pentagon i ξ ξ' j :=
    congrArg Quiver.Hom.mop (chainMirrorBalancing_pentagon i.1 i.2.unmop ξ.1.unmop ξ.2.1
      ξ.2.2.unmop ξ'.1.unmop ξ'.2.1 ξ'.2.2.unmop j.1.unmop j.2)
  triangle i j :=
    congrArg Quiver.Hom.mop (chainMirrorBalancing_triangle i.1 i.2.unmop j.1.unmop j.2)

end TensorCat
