/-
Graded vector spaces: the conjugation action as a monoidal functor from the discrete category
of the group, and the crossed braiding in that language.
-/
import Canon.Lemmas.TensorCat.PointedSkelDiscrete
import Canon.Lemmas.TensorCat.VecG.Conjugation

/-!
# The conjugation action on `Vec_G` as a monoidal functor from the discrete category of `G`

The functors that conjugate the degrees of graded vector spaces by the elements of `G` are
packaged as one monoidal functor from the discrete monoidal category of `G` to the monoidal
category of lax monoidal endofunctors of `Vec_G` (composition as tensor product):

* `TensorCat.VecG.conjLax g`: the lax monoidal endofunctor of `g`;
* `TensorCat.VecG.conjDiscrete k G`: the functor `g ↦ conjLax g`, which is monoidal with the
  identity matrices as structure isomorphisms;
* `TensorCat.VecG.isStrong_conjLax`, `TensorCat.VecG.isLinear_conjLax`: each `conjLax g` is
  strong monoidal and linear;
* `TensorCat.VecG.crossedIso_hexagon_right`, `TensorCat.VecG.crossedIso_hexagon_left`,
  `TensorCat.VecG.crossedIso_act`: the two hexagons of the crossed braiding `crossedIso` and its
  compatibility with the action, written with the structure isomorphisms of `conjDiscrete`.
-/

universe u v

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

namespace VecG

open groupCohomology

section Lax

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- The lax monoidal endofunctor of graded vector spaces that conjugates the degrees by `g`. -/
def conjLax (g : G) :
    LaxMonoidalFunctor (VecG k (1 : mulCocycles₃ G kˣ)) (VecG k (1 : mulCocycles₃ G kˣ)) :=
  LaxMonoidalFunctor.of (pushforward (conjCocycleHom k G g))

/-- The functor `conjLax g` conjugates the degrees of an object by `g`. -/
theorem conjLax_obj (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjLax g).obj X = conjObj g X := rfl

/-- The functor `conjLax g` keeps the matrix of a morphism. -/
theorem conjLax_map (g : G) {X Y : VecG k (1 : mulCocycles₃ G kˣ)} (f : X ⟶ Y) :
    (conjLax g).map f = conjMap g f := rfl

/-- The unit morphism of `conjLax g` is the unit comparison map of conjugation by `g`. -/
theorem conjLax_ε (g : G) :
    ε (conjLax (k := k) g).toFunctor = (pushε (conjCocycleHom k G g)).hom := rfl

/-- The tensor structure of `conjLax g` is the tensor comparison map of conjugation by `g`. -/
theorem conjLax_μ (g : G) (X Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    μ (conjLax g).toFunctor X Y = (pushμ (conjCocycleHom k G g) X Y).hom := rfl


/-- The isomorphism from the composite of the conjugations by `h` and by `g` to the conjugation
by `g * h`, as an isomorphism of lax monoidal functors. -/
def conjLaxMul (g h : G) : conjLax (k := k) g ⊗ conjLax h ≅ conjLax (g * h) :=
  LaxMonoidalFunctor.isoOfComponents (conjCompApp g h)
    (fun f => conjCompApp_naturality g h f)
    (by
      rw [LaxMonoidalFunctor.endTensor_ε, Category.assoc]
      exact conjCompApp_unit g h)
    (fun X Y => by
      rw [LaxMonoidalFunctor.endTensor_μ, Category.assoc]
      exact conjCompApp_tensor g h X Y)

/-- The components of `conjLaxMul g h` are the identity matrices `conjCompApp g h`. -/
theorem conjLaxMul_hom_app (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjLaxMul g h).hom.hom.app X = (conjCompApp g h X).hom := rfl

/-- The components of the inverse of `conjLaxMul g h`. -/
theorem conjLaxMul_inv_app (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjLaxMul g h).inv.hom.app X = (conjCompApp g h X).inv := rfl

/-- The identity of the index set preserves degrees from an object to its conjugate by `1`. -/
theorem degPreserving_conj_one (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving X (conjObj 1 X) (Equiv.refl X.ι) := fun i => by
  change 1 * X.deg i * 1⁻¹ = X.deg i
  rw [one_mul, inv_one, mul_one]

/-- The component of the isomorphism from the identity functor to conjugation by `1`: the
identity matrix. -/
def conjOneApp (X : VecG k (1 : mulCocycles₃ G kˣ)) : X ≅ conjObj 1 X :=
  monoIso (X := X) (Y := conjObj 1 X) (Equiv.refl X.ι) (degPreserving_conj_one X) (fun _ => 1)

/-- The morphism of `conjOneApp X` is the monomial morphism of the identity bijection with all
coefficients `1`. -/
theorem conjOneApp_hom (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjOneApp X).hom =
      mono (X := X) (Y := conjObj 1 X) (Equiv.refl X.ι) (degPreserving_conj_one X)
        (fun _ => 1) :=
  mono_congr (he := degPreserving_conj_one X) (fun _ => rfl) (fun _ => Units.val_one)

/-- The inverse of `conjOneApp X` is the monomial morphism of the identity bijection with all
coefficients `1`. -/
theorem conjOneApp_inv (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjOneApp X).inv =
      mono (X := conjObj 1 X) (Y := X) (Equiv.refl X.ι) (degPreserving_conj_one X).symm
        (fun _ => 1) :=
  mono_congr (he := (degPreserving_conj_one X).symm) (fun _ => rfl) (fun _ => by
    rw [inv_one]
    rfl)

/-- The isomorphisms `conjOneApp X` are natural in `X`. -/
theorem conjOneApp_naturality {X Y : VecG k (1 : mulCocycles₃ G kˣ)} (f : X ⟶ Y) :
    f ≫ (conjOneApp Y).hom = (conjOneApp X).hom ≫ conjMap 1 f := by
  apply hom_ext
  intro i j
  rw [conjOneApp_hom, conjOneApp_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul]
  rfl

/-- The isomorphism `conjOneApp` at the unit object is the unit comparison map of conjugation
by `1`. -/
theorem conjOneApp_unit :
    (conjOneApp (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom =
      (pushε (conjCocycleHom k G 1)).hom := by
  rw [pushε_hom_eq, conjOneApp_hom]
  exact mono_congr (fun _ => rfl) (fun _ => rfl)

/-- The isomorphisms `conjOneApp` are compatible with the tensor comparison maps of conjugation
by `1`. -/
theorem conjOneApp_tensor (X Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjOneApp (X ⊗ Y)).hom =
      ((conjOneApp X).hom ⊗ₘ (conjOneApp Y).hom) ≫ (pushμ (conjCocycleHom k G 1) X Y).hom := by
  rw [pushμ_hom_eq, conjOneApp_hom, conjOneApp_hom, conjOneApp_hom, tensorHom_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The isomorphism from the identity functor to the conjugation by `1`, as an isomorphism of
lax monoidal functors. -/
def conjLaxOne :
    𝟙_ (LaxMonoidalFunctor (VecG k (1 : mulCocycles₃ G kˣ)) (VecG k (1 : mulCocycles₃ G kˣ))) ≅
      conjLax 1 :=
  LaxMonoidalFunctor.isoOfComponents conjOneApp
    (fun f => conjOneApp_naturality f)
    (by
      rw [LaxMonoidalFunctor.endUnit_ε, Category.id_comp]
      exact conjOneApp_unit)
    (fun X Y => by
      rw [LaxMonoidalFunctor.endUnit_μ, Category.id_comp]
      exact conjOneApp_tensor X Y)

/-- The components of `conjLaxOne` are the identity matrices `conjOneApp`. -/
theorem conjLaxOne_hom_app (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjLaxOne (k := k) (G := G)).hom.hom.app X = (conjOneApp X).hom := rfl

/-- The components of the inverse of `conjLaxOne`. -/
theorem conjLaxOne_inv_app (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjLaxOne (k := k) (G := G)).inv.hom.app X = (conjOneApp X).inv := rfl

variable (k G) in
/-- The functor from the discrete category of `G` to the lax monoidal endofunctors of graded
vector spaces that sends `g` to the conjugation of the degrees by `g`. -/
def conjDiscrete :
    Discrete G ⥤
      LaxMonoidalFunctor (VecG k (1 : mulCocycles₃ G kˣ)) (VecG k (1 : mulCocycles₃ G kˣ)) :=
  Discrete.functor conjLax

/-- The functor `conjDiscrete k G` sends `g` to `conjLax g`. -/
theorem conjDiscrete_obj (g : Discrete G) : (conjDiscrete k G).obj g = conjLax g.as := rfl

/-- The functor `conjDiscrete k G` sends every morphism of the discrete category of `G` to a
transformation whose components are identity matrices. -/
theorem conjDiscrete_map_app {a b : Discrete G} (f : a ⟶ b)
    (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    ((conjDiscrete k G).map f).hom.app X =
      mono (X := conjObj a.as X) (Y := conjObj b.as X) (Equiv.refl X.ι)
        (degPreserving_conj_of_eq (Discrete.eq_of_hom f) X) (fun _ => 1) := by
  obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
  rw [CategoryTheory.Functor.map_id]
  exact id_eq_mono _


/-- The isomorphisms `conjCompApp` are associative: the transport along
`(g * h) * l = g * (h * l)` is written as an identity matrix. -/
theorem conjCompApp_assoc_mono (g h l : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjCompApp g h (conjObj l X)).hom ≫ (conjCompApp (g * h) l X).hom ≫
        mono (X := conjObj (g * h * l) X) (Y := conjObj (g * (h * l)) X) (Equiv.refl X.ι)
          (degPreserving_conj_of_eq (mul_assoc g h l) X) (fun _ => 1) =
      conjMap g (conjCompApp h l X).hom ≫ (conjCompApp g (h * l) X).hom := by
  rw [conjCompApp_hom, conjCompApp_hom, conjCompApp_hom, conjCompApp_hom, conjMap_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- Left unit law of the conjugation action. -/
theorem conjOneApp_comp_conjCompApp (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (conjOneApp (conjObj g X)).hom ≫ (conjCompApp 1 g X).hom ≫
        mono (X := conjObj (1 * g) X) (Y := conjObj g X) (Equiv.refl X.ι)
          (degPreserving_conj_of_eq (one_mul g) X) (fun _ => 1) = 𝟙 (conjObj g X) := by
  rw [conjOneApp_hom, conjCompApp_hom, mono_comp_mono, mono_comp_mono, id_eq_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- Right unit law of the conjugation action. -/
theorem conjMap_conjOneApp_comp_conjCompApp (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    conjMap g (conjOneApp X).hom ≫ (conjCompApp g 1 X).hom ≫
        mono (X := conjObj (g * 1) X) (Y := conjObj g X) (Equiv.refl X.ι)
          (degPreserving_conj_of_eq (mul_one g) X) (fun _ => 1) = 𝟙 (conjObj g X) := by
  rw [conjOneApp_hom, conjCompApp_hom, conjMap_mono, mono_comp_mono, mono_comp_mono,
    id_eq_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The functor `g ↦ conjLax g` is monoidal: the conjugations by `g` and by `h` compose to the
conjugation by `g * h` and the conjugation by `1` is the identity, up to the identity
matrices `conjLaxMul` and `conjLaxOne`. -/
instance conjDiscreteMonoidal : (conjDiscrete k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := conjLaxOne
      μIso := fun g h => conjLaxMul g.as h.as
      μIso_hom_natural_left := fun {a b} f h => by
        obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
        obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp, id_whiskerRight,
          CategoryTheory.Functor.map_id, Category.comp_id]
      μIso_hom_natural_right := fun {a b} g f => by
        obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
        obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp, whiskerLeft_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      associativity := fun g h l => by
        ext X
        change (conjCompApp g.as h.as (conjObj l.as X)).hom ≫
            (conjCompApp (g.as * h.as) l.as X).hom ≫
              ((conjDiscrete k G).map (α_ g h l).hom).hom.app X =
          𝟙 _ ≫ conjMap g.as (conjCompApp h.as l.as X).hom ≫
            (conjCompApp g.as (h.as * l.as) X).hom
        rw [conjDiscrete_map_app, Category.id_comp]
        exact conjCompApp_assoc_mono g.as h.as l.as X
      left_unitality := fun g => by
        ext X
        change 𝟙 (conjObj g.as X) = (conjOneApp (conjObj g.as X)).hom ≫
          (conjCompApp 1 g.as X).hom ≫ ((conjDiscrete k G).map (λ_ g).hom).hom.app X
        rw [conjDiscrete_map_app]
        exact (conjOneApp_comp_conjCompApp g.as X).symm
      right_unitality := fun g => by
        ext X
        change 𝟙 (conjObj g.as X) = conjMap g.as (conjOneApp X).hom ≫
          (conjCompApp g.as 1 X).hom ≫ ((conjDiscrete k G).map (ρ_ g).hom).hom.app X
        rw [conjDiscrete_map_app]
        exact (conjMap_conjOneApp_comp_conjCompApp g.as X).symm }

/-- The structure isomorphism of `conjDiscrete k G` at `g` and `h` has the identity matrices
`conjCompApp g h` as components. -/
theorem conjDiscrete_μ_app (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (μ (conjDiscrete k G) ⟨g⟩ ⟨h⟩).hom.app X = (conjCompApp g h X).hom := rfl

/-- The inverse structure isomorphism of `conjDiscrete k G` at `g` and `h`. -/
theorem conjDiscrete_δ_app (g h : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (δ (conjDiscrete k G) ⟨g⟩ ⟨h⟩).hom.app X = (conjCompApp g h X).inv := rfl

/-- The unit isomorphism of `conjDiscrete k G` has the identity matrices `conjOneApp` as
components. -/
theorem conjDiscrete_ε_app (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (ε (conjDiscrete k G)).hom.app X = (conjOneApp X).hom := rfl

/-- The inverse unit isomorphism of `conjDiscrete k G`. -/
theorem conjDiscrete_η_app (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (η (conjDiscrete k G)).hom.app X = (conjOneApp X).inv := rfl

/-- Conjugation by `g` is strong monoidal: its unit morphism and its tensor structure are
isomorphisms. -/
theorem isStrong_conjLax (g : G) :
    LaxMonoidalFunctor.isStrong (VecG k (1 : mulCocycles₃ G kˣ)) (conjLax g) :=
  ⟨inferInstanceAs (IsIso (ε (pushforward (conjCocycleHom k G g)))),
    fun X Y => inferInstanceAs (IsIso (μ (pushforward (conjCocycleHom k G g)) X Y))⟩

/-- Conjugation by `g` is additive and linear. -/
theorem isLinear_conjLax (g : G) :
    LaxMonoidalFunctor.isLinear k (VecG k (1 : mulCocycles₃ G kˣ)) (conjLax g) :=
  ⟨inferInstanceAs (pushforward (conjCocycleHom k G g)).Additive,
    inferInstanceAs ((pushforward (conjCocycleHom k G g)).Linear k)⟩


/-- The hexagon of the crossed braiding for a tensor product in the second argument: passing
`X` of degree `g` across `Y ⊗ Z` is passing it across `Y` and then across `Z`. -/
theorem crossedIso_hexagon_right (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = g) (Y Z : VecG k (1 : mulCocycles₃ G kˣ)) :
    (crossedIso g X hX (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (crossedIso g X hX Y).hom ▷ Z ≫ (α_ (conjObj g Y) X Z).hom ≫
        conjObj g Y ◁ (crossedIso g X hX Z).hom ≫ (α_ (conjObj g Y) (conjObj g Z) X).inv ≫
          μ (conjLax g).toFunctor Y Z ▷ X := by
  have h : (crossedIso g X hX (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (crossedIso g X hX Y).hom ▷ Z ≫ (α_ (conjObj g Y) X Z).hom ≫
        conjObj g Y ◁ (crossedIso g X hX Z).hom ≫ (α_ (conjObj g Y) (conjObj g Z) X).inv ≫
          (pushμ (conjCocycleHom k G g) Y Z).hom ▷ X := by
    rw [crossedIso_hom, crossedIso_hom, crossedIso_hom, pushμ_hom_eq, associator_inv_eq,
      associator_inv_eq, associator_hom_eq, mono_whiskerRight, mono_whiskerRight,
      whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)
  exact h

/-- The hexagon of the crossed braiding for a tensor product in the first argument: passing
`X ⊗ Y`, of the degrees `g` and `h`, across `Z` is passing `Y` across `Z` and then `X` across the
conjugate of `Z` by `h`. -/
theorem crossedIso_hexagon_left (g h : G) (X Y : VecG k (1 : mulCocycles₃ G kˣ))
    (hX : ∀ i, X.deg i = g) (hY : ∀ i, Y.deg i = h) (Z : VecG k (1 : mulCocycles₃ G kˣ)) :
    (crossedIso (g * h) (X ⊗ Y) (deg_tensor_eq hX hY) Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (crossedIso h Y hY Z).hom ≫ (α_ X (conjObj h Z) Y).inv ≫
        (crossedIso g X hX (conjObj h Z)).hom ▷ Y ≫ (α_ (conjObj g (conjObj h Z)) X Y).hom ≫
          (μ (conjDiscrete k G) ⟨g⟩ ⟨h⟩).hom.app Z ▷ (X ⊗ Y) := by
  have h : (crossedIso (g * h) (X ⊗ Y) (deg_tensor_eq hX hY) Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (crossedIso h Y hY Z).hom ≫ (α_ X (conjObj h Z) Y).inv ≫
        (crossedIso g X hX (conjObj h Z)).hom ▷ Y ≫ (α_ (conjObj g (conjObj h Z)) X Y).hom ≫
          (conjCompApp g h Z).hom ▷ (X ⊗ Y) := by
    rw [crossedIso_hom, crossedIso_hom, crossedIso_hom, conjCompApp_hom, associator_hom_eq,
      associator_hom_eq, associator_inv_eq, mono_whiskerRight, mono_whiskerRight,
      whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)
  exact h

/-- The identity of the index set preserves degrees from conjugating by `a` and then by
`a * g * a⁻¹` to conjugating by `g` and then by `a`. -/
theorem degPreserving_conj_exchange (a g : G) (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (conjObj (a * g * a⁻¹) (conjObj a Y)) (conjObj a (conjObj g Y))
      (Equiv.refl Y.ι) := fun i => by
  change a * (g * Y.deg i * g⁻¹) * a⁻¹ = a * g * a⁻¹ * (a * Y.deg i * a⁻¹) * (a * g * a⁻¹)⁻¹
  group

/-- The isomorphism from conjugating by `a` and then by `a * g * a⁻¹` to conjugating by `g` and
then by `a`, built from the structure isomorphisms of `conjDiscrete k G`, has identity matrices
as components. -/
theorem conjDiscrete_exchange_app (a g : G) (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    (μ (conjDiscrete k G) ⟨a * g * a⁻¹⟩ ⟨a⟩ ≫
        (conjDiscrete k G).map (Discrete.eqToHom (inv_mul_cancel_right (a * g) a)) ≫
          δ (conjDiscrete k G) ⟨a⟩ ⟨g⟩).hom.app Y =
      mono (X := conjObj (a * g * a⁻¹) (conjObj a Y)) (Y := conjObj a (conjObj g Y))
        (Equiv.refl Y.ι) (degPreserving_conj_exchange a g Y) (fun _ => 1) := by
  have h : (conjCompApp (a * g * a⁻¹) a Y).hom ≫
      mono (X := conjObj (a * g * a⁻¹ * a) Y) (Y := conjObj (a * g) Y) (Equiv.refl Y.ι)
        (degPreserving_conj_of_eq (inv_mul_cancel_right (a * g) a) Y) (fun _ => 1) ≫
      (conjCompApp a g Y).inv =
      mono (X := conjObj (a * g * a⁻¹) (conjObj a Y)) (Y := conjObj a (conjObj g Y))
        (Equiv.refl Y.ι) (degPreserving_conj_exchange a g Y) (fun _ => 1) := by
    rw [conjCompApp_hom, conjCompApp_inv, mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)
  rw [← h, ← conjDiscrete_map_app (k := k)
    (Discrete.eqToHom (inv_mul_cancel_right (a * g) a) :
      (⟨a * g * a⁻¹ * a⟩ : Discrete G) ⟶ ⟨a * g⟩) Y]
  rfl

/-- The crossed braiding is compatible with the action by conjugation: conjugating by `a` the
crossed braiding of `X`, of degree `g`, with `Y` gives the crossed braiding of the conjugates. -/
theorem crossedIso_act (a g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) (hX : ∀ i, X.deg i = g)
    (Y : VecG k (1 : mulCocycles₃ G kˣ)) :
    μ (conjLax a).toFunctor X Y ≫ (conjLax a).map (crossedIso g X hX Y).hom =
      (crossedIso (a * g * a⁻¹) (conjObj a X) (deg_conjObj_eq a hX) (conjObj a Y)).hom ≫
        (μ (conjDiscrete k G) ⟨a * g * a⁻¹⟩ ⟨a⟩ ≫
          (conjDiscrete k G).map (Discrete.eqToHom (inv_mul_cancel_right (a * g) a)) ≫
            δ (conjDiscrete k G) ⟨a⟩ ⟨g⟩).hom.app Y ▷ conjObj a X ≫
        μ (conjLax a).toFunctor (conjObj g Y) X := by
  have h : (pushμ (conjCocycleHom k G a) X Y).hom ≫ conjMap a (crossedIso g X hX Y).hom =
      (crossedIso (a * g * a⁻¹) (conjObj a X) (deg_conjObj_eq a hX) (conjObj a Y)).hom ≫
        mono (X := conjObj (a * g * a⁻¹) (conjObj a Y)) (Y := conjObj a (conjObj g Y))
          (Equiv.refl Y.ι) (degPreserving_conj_exchange a g Y) (fun _ => 1) ▷ conjObj a X ≫
        (pushμ (conjCocycleHom k G a) (conjObj g Y) X).hom := by
    rw [crossedIso_hom, crossedIso_hom, pushμ_hom_eq, pushμ_hom_eq, conjMap_mono,
      mono_whiskerRight, mono_comp_mono, mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)
  rw [conjDiscrete_exchange_app]
  exact h

end Lax

end VecG

end TensorCat
