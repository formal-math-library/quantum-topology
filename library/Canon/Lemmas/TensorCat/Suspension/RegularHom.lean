/-
Module functors out of the regular module category.
-/
import Canon.Lemmas.TensorCat.Suspension.UnitObject

/-!
# Module functors out of the regular module category

A module functor out of the regular module category is fixed by its value at the unit, and so is
a transformation between two of them. The orbit `a ↦ x ⊙ᵣ a` of an object is the module functor
with value `x` at the unit. For a braided `A` every module functor commutes with the action of
an object.

## Main definitions and results

* `TensorCat.Suspension.regularHom_ext`, `TensorCat.Suspension.regularHomIso`: the value at the
  unit.
* `TensorCat.Suspension.orbit`, `TensorCat.Suspension.orbitMap`: the orbit of an object.
* `TensorCat.Suspension.actHomComm`: the exchange with the action of an object.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear
  Functor.LaxRightLinear

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {X T : SemisimpleModuleCat.{v, u} k A}

/-- An isomorphism of functors commuting with the lineators, as one of module functors. -/
def homIsoMk {F G : X ⟶ T} (e : F.functor ≅ G.functor) (h : ∀ (m : X.carrier) (c : A),
    e.hom.app (m ⊙ᵣ c) ≫ δᵣ G.functor m c = δᵣ F.functor m c ≫ e.hom.app m ⊵ᵣ c) : F ≅ G where
  hom := hom₂Mk e.hom h
  inv := hom₂Mk e.inv fun m c => by
    rw [← cancel_epi (e.hom.app (m ⊙ᵣ c)), Iso.hom_inv_id_app_assoc, reassoc_of% (h m c),
      ← comp_actionHomLeft, Iso.hom_inv_id_app, id_actionHomLeft, Category.comp_id]
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable [IsFiniteAbelian k A] [IsSemisimple A]

section Value

variable (F : regular k A ⟶ T)

/-- A value is the value at the unit with the argument acting. -/
def regularHomAt (a : A) : F.functor.obj a ≅ F.functor.obj (𝟙_ A) ⊙ᵣ a :=
  F.functor.mapIso (λ_ a).symm ≪≫ lineator F (𝟙_ A : A) a

theorem regularHomAt_natural {a b : A} (g : a ⟶ b) :
    F.functor.map g ≫ (regularHomAt F b).hom =
      (regularHomAt F a).hom ≫ F.functor.obj (𝟙_ A) ⊴ᵣ g := by
  have h : F.functor.map (𝟙_ A ◁ g) ≫ δᵣ F.functor (𝟙_ A : A) b =
      δᵣ F.functor (𝟙_ A : A) a ≫ F.functor.obj (𝟙_ A) ⊴ᵣ g :=
    δᵣ_naturality_right F.functor (𝟙_ A : A) g
  change F.functor.map g ≫ F.functor.map (λ_ b).inv ≫ δᵣ F.functor (𝟙_ A : A) b =
    (F.functor.map (λ_ a).inv ≫ δᵣ F.functor (𝟙_ A : A) a) ≫ _
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← leftUnitor_inv_naturality]

theorem regularHomAt_tensor (a d : A) :
    δᵣ F.functor a d ≫ (regularHomAt F a).hom ⊵ᵣ d =
      (regularHomAt F (a ⊗ d)).hom ≫ (αᵣ (F.functor.obj (𝟙_ A)) a d).hom := by
  have h : δᵣ F.functor (𝟙_ A : A) (a ⊗ d) ≫ (αᵣ (F.functor.obj (𝟙_ A)) a d).hom =
      F.functor.map (α_ (𝟙_ A) a d).inv ≫ δᵣ F.functor (𝟙_ A ⊗ a : A) d ≫
        δᵣ F.functor (𝟙_ A : A) a ⊵ᵣ d :=
    δᵣ_associativity F.functor (𝟙_ A : A) a d
  have hn : F.functor.map ((λ_ a).inv ▷ d) ≫ δᵣ F.functor (𝟙_ A ⊗ a : A) d =
      δᵣ F.functor a d ≫ F.functor.map (λ_ a).inv ⊵ᵣ d :=
    δᵣ_naturality_left F.functor (λ_ a).inv d
  change _ ≫ (F.functor.map (λ_ a).inv ≫ δᵣ F.functor (𝟙_ A : A) a) ⊵ᵣ d =
    (F.functor.map (λ_ (a ⊗ d)).inv ≫ δᵣ F.functor (𝟙_ A : A) (a ⊗ d)) ≫ _
  rw [Category.assoc, h, comp_actionHomLeft, ← reassoc_of% hn, ← Functor.map_comp_assoc]
  congr 2
  simp

variable {F}

theorem regularHom_app {G : regular k A ⟶ T} (η : F ⟶ G) (a : A) :
    η.1.app a ≫ (regularHomAt G a).hom =
      (regularHomAt F a).hom ≫ η.1.app (𝟙_ A) ⊵ᵣ a := by
  change η.1.app a ≫ G.functor.map (λ_ a).inv ≫ δᵣ G.functor (𝟙_ A : A) a =
    (F.functor.map (λ_ a).inv ≫ δᵣ F.functor (𝟙_ A : A) a) ≫ _
  rw [← NatTrans.naturality_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (app_act η (𝟙_ A : A) a)

/-- Transformations out of the regular module category agree once they agree at the unit. -/
theorem regularHom_ext {G : regular k A ⟶ T} {η θ : F ⟶ G}
    (h : η.1.app (𝟙_ A) = θ.1.app (𝟙_ A)) : η = θ := by
  refine Subtype.ext (NatTrans.ext (funext fun a => ?_))
  rw [← cancel_mono (regularHomAt G a).hom, regularHom_app η, regularHom_app θ, h]

variable (F)

/-- Module functors out of the regular module category with isomorphic values at the unit are
isomorphic. -/
def regularHomIso (G : regular k A ⟶ T) (e : F.functor.obj (𝟙_ A) ≅ G.functor.obj (𝟙_ A)) :
    F ≅ G :=
  homIsoMk (NatIso.ofComponents (fun a => regularHomAt F a ≪≫
      ((curriedAction A T.carrier).obj a).mapIso e ≪≫ (regularHomAt G a).symm) fun {a b} g => by
    change F.functor.map g ≫ (regularHomAt F b).hom ≫ e.hom ⊵ᵣ b ≫ (regularHomAt G b).inv =
      ((regularHomAt F a).hom ≫ e.hom ⊵ᵣ a ≫ (regularHomAt G a).inv) ≫ G.functor.map g
    rw [← cancel_mono (regularHomAt G b).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [regularHomAt_natural, Iso.inv_hom_id_assoc, ← Category.assoc, regularHomAt_natural,
      Category.assoc, action_exchange]) fun a d => by
    change ((regularHomAt F (a ⊗ d)).hom ≫ e.hom ⊵ᵣ (a ⊗ d) ≫ (regularHomAt G (a ⊗ d)).inv) ≫
        δᵣ G.functor a d =
      δᵣ F.functor a d ≫
        ((regularHomAt F a).hom ≫ e.hom ⊵ᵣ a ≫ (regularHomAt G a).inv) ⊵ᵣ d
    rw [← cancel_mono ((regularHomAt G a).hom ⊵ᵣ d)]
    simp only [Category.assoc, ← comp_actionHomLeft, Iso.inv_hom_id, Category.comp_id]
    rw [regularHomAt_tensor, Iso.inv_hom_id_assoc, comp_actionHomLeft,
      reassoc_of% (regularHomAt_tensor F a d)]
    simp

end Value

variable [BraidedCategory A]

variable (X) in
/-- The orbit `a ↦ x ⊙ᵣ a` of an object. -/
def orbit (x : X.carrier) : regular k A ⟶ X := Multi.toHom ((leftAct X).left x)

variable (X) in
/-- A morphism of objects as a transformation of orbits. -/
def orbitMap {x x' : X.carrier} (f : x ⟶ x') : orbit X x ⟶ orbit X x' :=
  Multi.toHomMap (Multi.leftMap (leftAct X) (j := x) (j' := x') f)

theorem orbit_map (x : X.carrier) {a b : A} (g : a ⟶ b) :
    (orbit X x).functor.map g = x ⊴ᵣ g := by
  change (𝟙 x) ⊵ᵣ a ≫ x ⊴ᵣ g = _
  simp

theorem orbitMap_app {x x' : X.carrier} (f : x ⟶ x') (a : A) :
    (orbitMap X f).1.app a = f ⊵ᵣ a := by
  change f ⊵ᵣ a ≫ x' ⊴ᵣ 𝟙 a = _
  simp

omit [IsFiniteAbelian k A] [IsSemisimple A] in
/-- A module functor commutes with the action of an object. -/
def actHomComm (F : X ⟶ T) (c : A) : F ≫ actHom T c ≅ actHom X c ≫ F :=
  homIsoMk (NatIso.ofComponents (fun x => (lineator F x c).symm) fun {x y} f => by
      change F.functor.map f ⊵ᵣ c ≫ μᵣ F.functor y c = μᵣ F.functor x c ≫ F.functor.map (f ⊵ᵣ c)
      exact μᵣ_naturality_left F.functor f c) fun x d => by
    change μᵣ F.functor (x ⊙ᵣ d) c ≫ F.functor.map (swap x d c).hom ≫
        δᵣ F.functor (x ⊙ᵣ c) d =
      (δᵣ F.functor x d ⊵ᵣ c ≫ (swap (F.functor.obj x) d c).hom) ≫ μᵣ F.functor x c ⊵ᵣ d
    rw [← cancel_mono (δᵣ F.functor x c ⊵ᵣ d)]
    simp [map_swap, ← comp_actionHomLeft]

end TensorCat.Suspension

end
