/-
The chain functor `C × C → C × C → C` of the zigzag and its universal property among the
functors of two variables that are balanced for the zigzag actions.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataConj
import Canon.Lemmas.TensorCat.Dual.ZigzagAction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The chain functor of the zigzag

For a monoidal category `C`, the functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` is balanced
for the zigzag actions of `C × (Cᴹᵒᵖ × C)` on `C × C`: the balancing is the associativity
isomorphism
`((x ⊗ c₁) ⊗ u) ⊗ (((d ⊗ y) ⊗ c₂) ⊗ v) ≅ (x ⊗ ((c₁ ⊗ u) ⊗ d)) ⊗ (y ⊗ (c₂ ⊗ v))`.
This is `TensorCat.chainData C`. Every functor of two variables `Γ` with a balancing for
these actions is this one followed by the functor `c ↦ Γ ((𝟙, 𝟙), (c, 𝟙))`
(`TensorCat.BalancedData.chainDataIso`): in `Γ ((x, y), (u, v))` the object `v` is moved to
the first variable, and then `x` and `y ⊗ v` are moved to the second one. For the chain
functor itself `c ↦ ((𝟙, 𝟙), (c, 𝟙))` gives back the identity of `C`
(`TensorCat.chainFunctorUnitIso`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u v₁ u₁

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)`, in curried form. -/
def chainFunctor : C × C ⥤ C × C ⥤ C where
  obj i :=
    { obj := fun j => (i.1 ⊗ j.1) ⊗ (i.2 ⊗ j.2)
      map := fun g => (𝟙 i.1 ⊗ₘ g.1) ⊗ₘ (𝟙 i.2 ⊗ₘ g.2)
      map_id := fun j => by simp
      map_comp := fun g g' => by
        simp only [prod_comp_fst, prod_comp_snd, tensorHom_comp_tensorHom, Category.id_comp] }
  map f :=
    { app := fun j => (f.1 ⊗ₘ 𝟙 j.1) ⊗ₘ (f.2 ⊗ₘ 𝟙 j.2)
      naturality := fun j j' g => by
        simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] }
  map_id i := by
    ext j
    simp
  map_comp f f' := by
    ext j
    simp only [prod_comp_fst, prod_comp_snd, NatTrans.comp_app, tensorHom_comp_tensorHom,
      Category.id_comp]

variable {C}

/-- The chain functor on objects: `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)`. -/
@[simp]
theorem chainFunctor_obj_obj (i j : C × C) :
    ((chainFunctor C).obj i).obj j = (i.1 ⊗ j.1) ⊗ (i.2 ⊗ j.2) :=
  rfl

/-- The chain functor on a morphism `(g₁, g₂)` of its second variable: `(𝟙 ⊗ g₁) ⊗ (𝟙 ⊗ g₂)`. -/
theorem chainFunctor_obj_map (i : C × C) {j j' : C × C} (g : j ⟶ j') :
    ((chainFunctor C).obj i).map g = (𝟙 i.1 ⊗ₘ g.1) ⊗ₘ (𝟙 i.2 ⊗ₘ g.2) :=
  rfl

/-- The chain functor on a morphism `(f₁, f₂)` of its first variable: `(f₁ ⊗ 𝟙) ⊗ (f₂ ⊗ 𝟙)`. -/
theorem chainFunctor_map_app {i i' : C × C} (f : i ⟶ i') (j : C × C) :
    ((chainFunctor C).map f).app j = (f.1 ⊗ₘ 𝟙 j.1) ⊗ₘ (f.2 ⊗ₘ 𝟙 j.2) :=
  rfl

/-- The chain functor on a pair of morphisms. -/
theorem chainFunctor_map_app_comp_obj_map {i i' j j' : C × C} (f : i ⟶ i') (g : j ⟶ j') :
    ((chainFunctor C).map f).app j ≫ ((chainFunctor C).obj i').map g =
      (f.1 ⊗ₘ g.1) ⊗ₘ (f.2 ⊗ₘ g.2) := by
  dsimp only [chainFunctor_map_app, chainFunctor_obj_map, chainFunctor_obj_obj]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

variable (C) in
/-- The chain functor at the unit objects is the identity: `(𝟙 ⊗ c) ⊗ (𝟙 ⊗ 𝟙) ≅ c`,
naturally in `c`. -/
def chainFunctorUnitIso : Prod.sectL C (𝟙_ C) ⋙ (chainFunctor C).obj (𝟙_ C, 𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents (fun c => (λ_ c ⊗ᵢ λ_ (𝟙_ C)) ≪≫ ρ_ c) (fun {c c'} g => by
    change ((𝟙 (𝟙_ C) ⊗ₘ g) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        ((λ_ c').hom ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ c').hom =
      (((λ_ c).hom ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ c).hom) ≫ g
    monoidal)

/-- The balancing of the chain functor, an associativity isomorphism of `C`:
`((x ⊗ c₁) ⊗ u) ⊗ (((d ⊗ y) ⊗ c₂) ⊗ v) ≅ (x ⊗ ((c₁ ⊗ u) ⊗ d)) ⊗ (y ⊗ (c₂ ⊗ v))`. -/
def chainBalancing (x y c₁ d c₂ u v : C) :
    ((x ⊗ c₁) ⊗ u) ⊗ (((d ⊗ y) ⊗ c₂) ⊗ v) ≅ (x ⊗ ((c₁ ⊗ u) ⊗ d)) ⊗ (y ⊗ (c₂ ⊗ v)) :=
  ⊗𝟙

/-- The balancing of the chain functor is natural in each of its seven variables. -/
theorem chainBalancing_naturality {x x' y y' c₁ c₁' d d' c₂ c₂' u u' v v' : C} (f₁ : x ⟶ x')
    (f₂ : y ⟶ y') (g₁ : c₁ ⟶ c₁') (g₂ : d ⟶ d') (g₃ : c₂ ⟶ c₂') (h₁ : u ⟶ u') (h₂ : v ⟶ v') :
    (((f₁ ⊗ₘ g₁) ⊗ₘ h₁) ⊗ₘ (((g₂ ⊗ₘ f₂) ⊗ₘ g₃) ⊗ₘ h₂)) ≫
        (chainBalancing x' y' c₁' d' c₂' u' v').hom =
      (chainBalancing x y c₁ d c₂ u v).hom ≫
        ((f₁ ⊗ₘ ((g₁ ⊗ₘ h₁) ⊗ₘ g₂)) ⊗ₘ (f₂ ⊗ₘ (g₃ ⊗ₘ h₂))) := by
  unfold chainBalancing
  monoidal

/-- The pentagon law of the balancing of the chain functor: balancing by the tensor product of two
triples of the acting category `C × (Cᴹᵒᵖ × C)` is balancing by the second triple and then by the
first, up to the associativity isomorphisms of the two zigzag actions. -/
theorem chainBalancing_pentagon (x y c₁ d c₂ c₁' d' c₂' u v : C) :
    (((α_ x c₁ c₁').inv ⊗ₘ 𝟙 u) ⊗ₘ
          (((α_ ((d' ⊗ d) ⊗ y) c₂ c₂').inv ≫
            ((α_ d' d y).hom ▷ c₂ ≫ (α_ d' (d ⊗ y) c₂).hom) ▷ c₂') ⊗ₘ 𝟙 v)) ≫
        (chainBalancing (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) c₁' d' c₂' u v).hom ≫
          (chainBalancing x y c₁ d c₂ ((c₁' ⊗ u) ⊗ d') (c₂' ⊗ v)).hom =
      (chainBalancing x y (c₁ ⊗ c₁') (d' ⊗ d) (c₂ ⊗ c₂') u v).hom ≫
        ((𝟙 x ⊗ₘ
              ((α_ ((c₁ ⊗ c₁') ⊗ u) d' d).inv ≫
                ((α_ c₁ c₁' u).hom ▷ d' ≫ (α_ c₁ (c₁' ⊗ u) d').hom) ▷ d)) ⊗ₘ
          (𝟙 y ⊗ₘ (α_ c₂ c₂' v).hom)) := by
  unfold chainBalancing
  monoidal

/-- The triangle law of the balancing of the chain functor: at the unit triple of the acting
category the balancing carries the unit isomorphism of the left zigzag action to that of the right
zigzag action. -/
theorem chainBalancing_triangle (x y u v : C) :
    (chainBalancing x y (𝟙_ C) (𝟙_ C) (𝟙_ C) u v).hom ≫
        ((𝟙 x ⊗ₘ ((ρ_ (𝟙_ C ⊗ u)).hom ≫ (λ_ u).hom)) ⊗ₘ (𝟙 y ⊗ₘ (λ_ v).hom)) =
      ((ρ_ x).hom ⊗ₘ 𝟙 u) ⊗ₘ (((ρ_ (𝟙_ C ⊗ y)).hom ≫ (λ_ y).hom) ⊗ₘ 𝟙 v) := by
  unfold chainBalancing
  monoidal

variable (C)

attribute [local instance] zigzagRightAction zigzagLeftAction

/-- The chain functor with its balancing for the zigzag actions. -/
def chainData : BalancedData (C × (Cᴹᵒᵖ × C)) (C × C) (C × C) C where
  functor := chainFunctor C
  balancing i ξ j := chainBalancing i.1 i.2 ξ.1 ξ.2.1.unmop ξ.2.2 j.1 j.2
  balancing_naturality {i i' ξ ξ' j j'} f g h := by
    rw [← Category.assoc, chainFunctor_map_app_comp_obj_map, chainFunctor_map_app_comp_obj_map,
      zigzagRightAction_actionHom, zigzagLeftAction_actionHom]
    exact chainBalancing_naturality f.1 f.2 g.1 g.2.1.unmop g.2.2 h.1 h.2
  pentagon i ξ ξ' j :=
    chainBalancing_pentagon i.1 i.2 ξ.1 ξ.2.1.unmop ξ.2.2 ξ'.1 ξ'.2.1.unmop ξ'.2.2 j.1 j.2
  triangle i j := chainBalancing_triangle i.1 i.2 j.1 j.2

variable {C}

/-- The isomorphism of `C × C` whose components are two associativity isomorphisms. -/
def coherenceProdIso (a b a' b' : C) [MonoidalCoherence a a'] [MonoidalCoherence b b'] :
    (a, b) ≅ (a', b') :=
  Iso.prod ⊗𝟙 ⊗𝟙

omit [MonoidalCategory C] in
/-- The morphism of `coherenceProdIso` is the pair of the two associativity isomorphisms. -/
theorem coherenceProdIso_hom (a b a' b' : C) [MonoidalCoherence a a'] [MonoidalCoherence b b'] :
    (coherenceProdIso a b a' b').hom = Prod.mkHom (⊗𝟙 : a ≅ a').hom (⊗𝟙 : b ≅ b').hom :=
  rfl

/-- The isomorphism of `C × (Cᴹᵒᵖ × C)` whose components are three associativity
isomorphisms. -/
def coherenceTripleIso (a b c a' b' c' : C) [MonoidalCoherence a a'] [MonoidalCoherence b b']
    [MonoidalCoherence c c'] : (a, (mop b, c)) ≅ (a', (mop b', c')) :=
  Iso.prod ⊗𝟙 (Iso.prod ((mopFunctor C).mapIso ⊗𝟙) ⊗𝟙)

omit [MonoidalCategory C] in
/-- The morphism of `coherenceTripleIso` is the triple of the three associativity isomorphisms,
the middle one read in the monoidal opposite. -/
theorem coherenceTripleIso_hom (a b c a' b' c' : C) [MonoidalCoherence a a']
    [MonoidalCoherence b b'] [MonoidalCoherence c c'] :
    (coherenceTripleIso a b c a' b' c').hom =
      Prod.mkHom (⊗𝟙 : a ≅ a').hom (Prod.mkHom (⊗𝟙 : b ≅ b').hom.mop (⊗𝟙 : c ≅ c').hom) :=
  rfl

namespace BalancedData

variable {L : Type u₁} [Category.{v₁} L] (Γ : BalancedData (C × (Cᴹᵒᵖ × C)) (C × C) (C × C) L)

/-- The isomorphism `Γ ((x, y ⊗ v), (u, 𝟙)) ≅ Γ ((x, y), (u, v))` that moves `v` from the
first variable to the second. -/
def slideIso (x y u v : C) :
    (Γ.functor.obj (x, y ⊗ v)).obj (u, 𝟙_ C) ≅ (Γ.functor.obj (x, y)).obj (u, v) :=
  Γ.conj (m := (x, y)) (x := (𝟙_ C, (mop (𝟙_ C), v)))
    (coherenceProdIso x (y ⊗ v) (x ⊗ 𝟙_ C) ((𝟙_ C ⊗ y) ⊗ v))
    (coherenceProdIso ((𝟙_ C ⊗ u) ⊗ 𝟙_ C) (v ⊗ 𝟙_ C) u v)

/-- The isomorphism `Γ ((x, y), (u, 𝟙)) ≅ Γ ((𝟙, 𝟙), ((x ⊗ u) ⊗ y, 𝟙))` that moves `x` and
`y` from the first variable to the second. -/
def gatherIso (x y u : C) :
    (Γ.functor.obj (x, y)).obj (u, 𝟙_ C) ≅
      (Γ.functor.obj (𝟙_ C, 𝟙_ C)).obj ((x ⊗ u) ⊗ y, 𝟙_ C) :=
  Γ.conj (m := (𝟙_ C, 𝟙_ C)) (x := (x, (mop y, 𝟙_ C)))
    (coherenceProdIso x y (𝟙_ C ⊗ x) ((y ⊗ 𝟙_ C) ⊗ 𝟙_ C))
    (coherenceProdIso ((x ⊗ u) ⊗ y) (𝟙_ C ⊗ 𝟙_ C) ((x ⊗ u) ⊗ y) (𝟙_ C))

/-- The isomorphism `Γ ((x, y), (u, v)) ≅ Γ ((𝟙, 𝟙), ((x ⊗ u) ⊗ (y ⊗ v), 𝟙))`. -/
def chainIso (x y u v : C) :
    (Γ.functor.obj (x, y)).obj (u, v) ≅
      (Γ.functor.obj (𝟙_ C, 𝟙_ C)).obj ((x ⊗ u) ⊗ (y ⊗ v), 𝟙_ C) :=
  (Γ.slideIso x y u v).symm ≪≫ Γ.gatherIso x (y ⊗ v) u

/-! The side conditions of the lemmas on moves are equations between morphisms of `C × C`
built from associativity isomorphisms. Each is proved componentwise: the zigzag actions are
unfolded and the result is an instance of the coherence theorem. -/

/-- The isomorphism `slideIso`, which moves `v` between the two variables of `Γ`, is natural in
`x`, `y`, `u` and `v`. -/
theorem slideIso_naturality {x x' y y' u u' v v' : C} (f₁ : x ⟶ x') (f₂ : y ⟶ y')
    (h₁ : u ⟶ u') (h₂ : v ⟶ v') :
    (Γ.slideIso x y u v).hom ≫ Γ.map₂ (Prod.mkHom f₁ f₂) (Prod.mkHom h₁ h₂) =
      Γ.map₂ (Prod.mkHom f₁ (f₂ ⊗ₘ h₂)) (Prod.mkHom h₁ (𝟙 (𝟙_ C))) ≫
        (Γ.slideIso x' y' u' v').hom := by
  refine Γ.conj_naturality _ _ _ _ (Prod.mkHom f₁ f₂)
    (Prod.mkHom (𝟙 (𝟙_ C)) (Prod.mkHom (𝟙 (𝟙_ C)).mop h₂)) (Prod.mkHom h₁ (𝟙 (𝟙_ C))) _ _ ?_ ?_ <;>
    (try rw [zigzagRightAction_actionHom]) <;> (try rw [zigzagLeftAction_actionHom]) <;>
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [chainBalancing, zigzagRightAction_actionObj, zigzagLeftAction_actionObj,
        zigzagRightAction_actionHomRight, zigzagRightAction_actionHomLeft,
        zigzagLeftAction_actionHomLeft, zigzagLeftAction_actionHomRight,
        zigzagRightAction_actionAssocIso, zigzagLeftAction_actionAssocIso,
        prodMonoidal_tensorObj, prodMonoidal_tensorUnit, Iso.prod_hom, Iso.refl_hom,
        Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unmop_mop, Quiver.Hom.unmop_mop,
        prod_comp_fst, prod_comp_snd, prod_id_fst, prod_id_snd, unmop_tensorObj,
        unmop_tensorUnit, coherenceProdIso_hom, coherenceTripleIso_hom]
      try simp only [Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom]
      monoidal

/-- The isomorphism `gatherIso`, which moves `x` and `y` to the second variable of `Γ`, is natural
in `x`, `y` and `u`. -/
theorem gatherIso_naturality {x x' y y' u u' : C} (f₁ : x ⟶ x') (f₂ : y ⟶ y') (h₁ : u ⟶ u') :
    (Γ.gatherIso x y u).hom ≫
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom ((f₁ ⊗ₘ h₁) ⊗ₘ f₂) (𝟙 (𝟙_ C))) =
      Γ.map₂ (Prod.mkHom f₁ f₂) (Prod.mkHom h₁ (𝟙 (𝟙_ C))) ≫ (Γ.gatherIso x' y' u').hom := by
  refine Γ.conj_naturality _ _ _ _ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
    (Prod.mkHom f₁ (Prod.mkHom f₂.mop (𝟙 (𝟙_ C)))) (Prod.mkHom h₁ (𝟙 (𝟙_ C))) _ _ ?_ ?_ <;>
    (try rw [zigzagRightAction_actionHom]) <;> (try rw [zigzagLeftAction_actionHom]) <;>
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [chainBalancing, zigzagRightAction_actionObj, zigzagLeftAction_actionObj,
        zigzagRightAction_actionHomRight, zigzagRightAction_actionHomLeft,
        zigzagLeftAction_actionHomLeft, zigzagLeftAction_actionHomRight,
        zigzagRightAction_actionAssocIso, zigzagLeftAction_actionAssocIso,
        prodMonoidal_tensorObj, prodMonoidal_tensorUnit, Iso.prod_hom, Iso.refl_hom,
        Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unmop_mop, Quiver.Hom.unmop_mop,
        prod_comp_fst, prod_comp_snd, prod_id_fst, prod_id_snd, unmop_tensorObj,
        unmop_tensorUnit, coherenceProdIso_hom, coherenceTripleIso_hom]
      try simp only [Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom]
      monoidal

/-- The balancing of `Γ`, with the zigzag actions written out. -/
def zigzagBalancing (x y c₁ d c₂ u v : C) :
    (Γ.functor.obj (x ⊗ c₁, (d ⊗ y) ⊗ c₂)).obj (u, v) ≅
      (Γ.functor.obj (x, y)).obj ((c₁ ⊗ u) ⊗ d, c₂ ⊗ v) :=
  Γ.balancing (x, y) (c₁, (mop d, c₂)) (u, v)

/-- The isomorphism
`Γ ((x ⊗ c₁, ((d ⊗ y) ⊗ c₂) ⊗ v), (u, 𝟙)) ≅ Γ ((x, y ⊗ (c₂ ⊗ v)), ((c₁ ⊗ u) ⊗ d, 𝟙))` that moves
`c₁` and `d` from the first variable to the second. -/
def passIso (x y c₁ d c₂ u v : C) :
    (Γ.functor.obj (x ⊗ c₁, ((d ⊗ y) ⊗ c₂) ⊗ v)).obj (u, 𝟙_ C) ≅
      (Γ.functor.obj (x, y ⊗ (c₂ ⊗ v))).obj ((c₁ ⊗ u) ⊗ d, 𝟙_ C) :=
  Γ.conj (m := (x, y ⊗ (c₂ ⊗ v))) (x := (c₁, (mop d, 𝟙_ C)))
    (coherenceProdIso (x ⊗ c₁) (((d ⊗ y) ⊗ c₂) ⊗ v) (x ⊗ c₁) ((d ⊗ (y ⊗ (c₂ ⊗ v))) ⊗ 𝟙_ C))
    (coherenceProdIso ((c₁ ⊗ u) ⊗ d) (𝟙_ C ⊗ 𝟙_ C) ((c₁ ⊗ u) ⊗ d) (𝟙_ C))

/-- Moving `v` and then `c₁`, `d`, `c₂` at once is moving `c₁`, `d` and then `c₂ ⊗ v`: both
are the move of `c₁`, `d` and `c₂ ⊗ v` at once. -/
theorem slideIso_comp_zigzagBalancing (x y c₁ d c₂ u v : C) :
    (Γ.slideIso (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) u v).hom ≫ (Γ.zigzagBalancing x y c₁ d c₂ u v).hom =
      (Γ.passIso x y c₁ d c₂ u v).hom ≫ (Γ.slideIso x y ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v)).hom := by
  have h₁ : (Γ.slideIso (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) u v).hom ≫
      (Γ.conj (Iso.refl ((x, y) ⊙ᵣ (c₁, (mop d, c₂))))
        (Iso.refl ((c₁, (mop d, c₂)) ⊙ₗ (u, v)))).hom =
      (Γ.conj (m := (x, y)) (x := (c₁, (mop d, c₂ ⊗ v)))
        (coherenceProdIso (x ⊗ c₁) (((d ⊗ y) ⊗ c₂) ⊗ v) (x ⊗ c₁) ((d ⊗ y) ⊗ (c₂ ⊗ v)))
        (coherenceProdIso ((c₁ ⊗ u) ⊗ d) ((c₂ ⊗ v) ⊗ 𝟙_ C) ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v))).hom := by
    refine Γ.conj_comp (coherenceTripleIso c₁ d (c₂ ⊗ v) (c₁ ⊗ 𝟙_ C) (𝟙_ C ⊗ d) (c₂ ⊗ v))
      _ _ _ _ _ _ ?_ ?_ <;> refine Prod.ext ?_ ?_ <;>
      · dsimp only [chainBalancing, zigzagRightAction_actionObj, zigzagLeftAction_actionObj,
          zigzagRightAction_actionHomRight, zigzagRightAction_actionHomLeft,
          zigzagLeftAction_actionHomLeft, zigzagLeftAction_actionHomRight,
          zigzagRightAction_actionAssocIso, zigzagLeftAction_actionAssocIso,
          prodMonoidal_tensorObj, prodMonoidal_tensorUnit, Iso.prod_hom, Iso.refl_hom,
          Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unmop_mop, Quiver.Hom.unmop_mop,
          prod_comp_fst, prod_comp_snd, prod_id_fst, prod_id_snd, unmop_tensorObj,
          unmop_tensorUnit, coherenceProdIso_hom, coherenceTripleIso_hom]
        try simp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
          whiskerRightIso_hom]
        monoidal
  have h₂ : (Γ.passIso x y c₁ d c₂ u v).hom ≫
      (Γ.slideIso x y ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v)).hom =
      (Γ.conj (m := (x, y)) (x := (c₁, (mop d, c₂ ⊗ v)))
        (coherenceProdIso (x ⊗ c₁) (((d ⊗ y) ⊗ c₂) ⊗ v) (x ⊗ c₁) ((d ⊗ y) ⊗ (c₂ ⊗ v)))
        (coherenceProdIso ((c₁ ⊗ u) ⊗ d) ((c₂ ⊗ v) ⊗ 𝟙_ C) ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v))).hom := by
    refine Γ.conj_comp
      (coherenceTripleIso c₁ d (c₂ ⊗ v) (𝟙_ C ⊗ c₁) (d ⊗ 𝟙_ C) ((c₂ ⊗ v) ⊗ 𝟙_ C))
      _ _ _ _ _ _ ?_ ?_ <;> refine Prod.ext ?_ ?_ <;>
      · dsimp only [chainBalancing, zigzagRightAction_actionObj, zigzagLeftAction_actionObj,
          zigzagRightAction_actionHomRight, zigzagRightAction_actionHomLeft,
          zigzagLeftAction_actionHomLeft, zigzagLeftAction_actionHomRight,
          zigzagRightAction_actionAssocIso, zigzagLeftAction_actionAssocIso,
          prodMonoidal_tensorObj, prodMonoidal_tensorUnit, Iso.prod_hom, Iso.refl_hom,
          Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unmop_mop, Quiver.Hom.unmop_mop,
          prod_comp_fst, prod_comp_snd, prod_id_fst, prod_id_snd, unmop_tensorObj,
          unmop_tensorUnit, coherenceProdIso_hom, coherenceTripleIso_hom]
        try simp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
          whiskerRightIso_hom]
        monoidal
  rw [Γ.conj_refl] at h₁
  exact h₁.trans h₂.symm

/-- Moving `c₁`, `d` and then `x`, `y ⊗ (c₂ ⊗ v)` is moving `x ⊗ c₁` and
`((d ⊗ y) ⊗ c₂) ⊗ v` at once, up to the balancing of the chain functor. -/
theorem passIso_comp_gatherIso (x y c₁ d c₂ u v : C) :
    (Γ.passIso x y c₁ d c₂ u v).hom ≫ (Γ.gatherIso x (y ⊗ (c₂ ⊗ v)) ((c₁ ⊗ u) ⊗ d)).hom =
      (Γ.gatherIso (x ⊗ c₁) (((d ⊗ y) ⊗ c₂) ⊗ v) u).hom ≫
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom (chainBalancing x y c₁ d c₂ u v).hom (𝟙 (𝟙_ C))) := by
  have h₂ : (Γ.gatherIso (x ⊗ c₁) (((d ⊗ y) ⊗ c₂) ⊗ v) u).hom ≫
      Γ.map₂ (𝟙 (𝟙_ C, 𝟙_ C)) (Prod.mkHom (chainBalancing x y c₁ d c₂ u v).hom (𝟙 (𝟙_ C))) =
      (Γ.conj (m := (𝟙_ C, 𝟙_ C)) (x := (x ⊗ c₁, (mop (((d ⊗ y) ⊗ c₂) ⊗ v), 𝟙_ C))) _
        (coherenceProdIso (((x ⊗ c₁) ⊗ u) ⊗ (((d ⊗ y) ⊗ c₂) ⊗ v)) (𝟙_ C ⊗ 𝟙_ C)
          ((x ⊗ ((c₁ ⊗ u) ⊗ d)) ⊗ (y ⊗ (c₂ ⊗ v))) (𝟙_ C))).hom :=
    Γ.conj_hom_comp_map₂ _ _ _ _ (by
      refine Prod.ext ?_ ?_ <;>
        · dsimp only [chainBalancing, zigzagRightAction_actionObj, zigzagLeftAction_actionObj,
            zigzagRightAction_actionHomRight, zigzagRightAction_actionHomLeft,
            zigzagLeftAction_actionHomLeft, zigzagLeftAction_actionHomRight,
            zigzagRightAction_actionAssocIso, zigzagLeftAction_actionAssocIso,
            prodMonoidal_tensorObj, prodMonoidal_tensorUnit, Iso.prod_hom, Iso.refl_hom,
            Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unmop_mop, Quiver.Hom.unmop_mop,
            prod_comp_fst, prod_comp_snd, prod_id_fst, prod_id_snd, unmop_tensorObj,
            unmop_tensorUnit, coherenceProdIso_hom, coherenceTripleIso_hom]
          try simp only [Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
            whiskerRightIso_hom]
          monoidal)
  refine Eq.trans ?_ h₂.symm
  refine Γ.conj_comp (coherenceTripleIso (x ⊗ c₁) (((d ⊗ y) ⊗ c₂) ⊗ v) (𝟙_ C) (x ⊗ c₁)
    (d ⊗ (y ⊗ (c₂ ⊗ v))) (𝟙_ C ⊗ 𝟙_ C)) _ _ _ _ _ _ ?_ ?_ <;> refine Prod.ext ?_ ?_ <;>
    · dsimp only [chainBalancing, zigzagRightAction_actionObj, zigzagLeftAction_actionObj,
        zigzagRightAction_actionHomRight, zigzagRightAction_actionHomLeft,
        zigzagLeftAction_actionHomLeft, zigzagLeftAction_actionHomRight,
        zigzagRightAction_actionAssocIso, zigzagLeftAction_actionAssocIso,
        prodMonoidal_tensorObj, prodMonoidal_tensorUnit, Iso.prod_hom, Iso.refl_hom,
        Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unmop_mop, Quiver.Hom.unmop_mop,
        prod_comp_fst, prod_comp_snd, prod_id_fst, prod_id_snd, unmop_tensorObj,
        unmop_tensorUnit, coherenceProdIso_hom, coherenceTripleIso_hom]
      try simp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom]
      monoidal

/-- The isomorphisms `chainIso` carry the balancing of `Γ` to the image of the balancing of the
chain functor under `c ↦ Γ ((𝟙, 𝟙), (c, 𝟙))`. -/
theorem zigzagBalancing_comp_chainIso (x y c₁ d c₂ u v : C) :
    (Γ.zigzagBalancing x y c₁ d c₂ u v).hom ≫ (Γ.chainIso x y ((c₁ ⊗ u) ⊗ d) (c₂ ⊗ v)).hom =
      (Γ.chainIso (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) u v).hom ≫
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom (chainBalancing x y c₁ d c₂ u v).hom (𝟙 (𝟙_ C))) := by
  have h₁ := Γ.slideIso_comp_zigzagBalancing x y c₁ d c₂ u v
  have h₂ := Γ.passIso_comp_gatherIso x y c₁ d c₂ u v
  simp only [chainIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← h₂, ← cancel_epi (Γ.slideIso (x ⊗ c₁) ((d ⊗ y) ⊗ c₂) u v).hom, Iso.hom_inv_id_assoc,
    reassoc_of% h₁, Iso.hom_inv_id_assoc]

/-- The isomorphism `chainIso` is natural in `x`, `y`, `u` and `v`: a pair of morphisms of the two
variables of `Γ` corresponds to the value of the chain functor on it, inside the second variable. -/
theorem chainIso_naturality {x x' y y' u u' v v' : C} (f₁ : x ⟶ x') (f₂ : y ⟶ y')
    (h₁ : u ⟶ u') (h₂ : v ⟶ v') :
    Γ.map₂ (Prod.mkHom f₁ f₂) (Prod.mkHom h₁ h₂) ≫ (Γ.chainIso x' y' u' v').hom =
      (Γ.chainIso x y u v).hom ≫
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom ((f₁ ⊗ₘ h₁) ⊗ₘ (f₂ ⊗ₘ h₂)) (𝟙 (𝟙_ C))) := by
  have hs := Γ.slideIso_naturality f₁ f₂ h₁ h₂
  have hg := Γ.gatherIso_naturality f₁ (f₂ ⊗ₘ h₂) h₁
  simp only [chainIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hg, ← cancel_epi (Γ.slideIso x y u v).hom, Iso.hom_inv_id_assoc, reassoc_of% hs,
    Iso.hom_inv_id_assoc]

/-- Every functor of two variables `Γ` on `(C × C) × (C × C)` with a balancing for the zigzag
actions is the chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)`, with its balancing,
followed by the functor `c ↦ Γ ((𝟙, 𝟙), (c, 𝟙))`. -/
def chainDataIso :
    Γ.Iso ((chainData C).postcomp (Prod.sectL C (𝟙_ C) ⋙ Γ.functor.obj (𝟙_ C, 𝟙_ C))) where
  iso i j := Γ.chainIso i.1 i.2 j.1 j.2
  naturality_left {i i'} f j := by
    have h := Γ.chainIso_naturality f.1 f.2 (𝟙 j.1) (𝟙 j.2)
    have e₁ : (Γ.functor.map f).app j =
        Γ.map₂ (Prod.mkHom f.1 f.2) (Prod.mkHom (𝟙 j.1) (𝟙 j.2)) :=
      (Γ.map₂_id_right f j).symm
    have e₂ : (((chainData C).postcomp
          (Prod.sectL C (𝟙_ C) ⋙ Γ.functor.obj (𝟙_ C, 𝟙_ C))).functor.map f).app j =
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom ((f.1 ⊗ₘ 𝟙 j.1) ⊗ₘ (f.2 ⊗ₘ 𝟙 j.2)) (𝟙 (𝟙_ C))) :=
      (Γ.map₂_id_left (𝟙_ C, 𝟙_ C) _).symm
    rw [e₁, e₂]
    exact h
  naturality_right i {j j'} g := by
    have h := Γ.chainIso_naturality (𝟙 i.1) (𝟙 i.2) g.1 g.2
    have e₁ : (Γ.functor.obj i).map g =
        Γ.map₂ (Prod.mkHom (𝟙 i.1) (𝟙 i.2)) (Prod.mkHom g.1 g.2) :=
      (Γ.map₂_id_left i g).symm
    have e₂ : (((chainData C).postcomp
          (Prod.sectL C (𝟙_ C) ⋙ Γ.functor.obj (𝟙_ C, 𝟙_ C))).functor.obj i).map g =
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom ((𝟙 i.1 ⊗ₘ g.1) ⊗ₘ (𝟙 i.2 ⊗ₘ g.2)) (𝟙 (𝟙_ C))) :=
      (Γ.map₂_id_left (𝟙_ C, 𝟙_ C) _).symm
    rw [e₁, e₂]
    exact h
  comm i ξ j := by
    have h := Γ.zigzagBalancing_comp_chainIso i.1 i.2 ξ.1 ξ.2.1.unmop ξ.2.2 j.1 j.2
    have e : (((chainData C).postcomp
          (Prod.sectL C (𝟙_ C) ⋙ Γ.functor.obj (𝟙_ C, 𝟙_ C))).balancing i ξ j).hom =
        Γ.map₂ (Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)))
          (Prod.mkHom (chainBalancing i.1 i.2 ξ.1 ξ.2.1.unmop ξ.2.2 j.1 j.2).hom (𝟙 (𝟙_ C))) :=
      (Γ.map₂_id_left (𝟙_ C, 𝟙_ C) _).symm
    rw [e]
    exact h

end BalancedData

end TensorCat
