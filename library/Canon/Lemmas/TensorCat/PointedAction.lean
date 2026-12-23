import Canon.Lemmas.TensorCat.Pointed
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The pointed category of a bicharacter acting on itself

The pointed category `TensorCat.Pointed b` of a bicharacter acts on itself on the left and on
the right through its tensor product (Mathlib's `selfLeftAction` and `selRightfAction`). This
file records the scalars of the structure morphisms of these two actions, so that equations
between morphisms built from the actions become equations between scalars.

* `TensorCat.Pointed.scalar_actionHom_left` and its companions: the scalars of the action of
  morphisms and of the associators and unitors of the two actions.
* `TensorCat.Pointed.scalar_mul_family_comm`: a family of scalars indexed by three degrees
  commutes with triples of morphisms; this is naturality of a family of isomorphisms
  `(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)` given by scalars.
* `TensorCat.Pointed.scalar_map_eq_one`: a functor between pointed categories sends a
  morphism with scalar `1` between objects of equal degree to a morphism with scalar `1`;
  in particular it does so for associators and unitors.
* `TensorCat.Pointed.idLeftLinear`, `TensorCat.Pointed.idRightLinear`: the identity functor
  commutes with the left, or right, action of the pointed category on itself through
  isomorphisms given by a family of unit scalars satisfying a cocycle condition.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The degree of `c ⊙ₗ m`, for the left action of the pointed category on itself. -/
@[simp] theorem deg_actionObj_left (c m : Pointed b) : (c ⊙ₗ m).deg = c.deg + m.deg := rfl

/-- The degree of `m ⊙ᵣ d`, for the right action of the pointed category on itself. -/
@[simp] theorem deg_actionObj_right (m d : Pointed b) : (m ⊙ᵣ d).deg = m.deg + d.deg := rfl

/-- The scalar of `f ⊵ₗ m`, for the left action of the pointed category on itself. -/
@[simp] theorem scalar_actionHomLeft_left {c c' : Pointed b} (f : c ⟶ c') (m : Pointed b) :
    scalar (f ⊵ₗ m) = scalar f := rfl

/-- The scalar of `c ⊴ₗ f`, for the left action of the pointed category on itself. -/
@[simp] theorem scalar_actionHomRight_left (c : Pointed b) {m m' : Pointed b} (f : m ⟶ m') :
    scalar (c ⊴ₗ f) = scalar f := rfl

/-- The scalar of `f ⊙ₗₘ g`, for the left action of the pointed category on itself. -/
@[simp] theorem scalar_actionHom_left {c c' m m' : Pointed b} (f : c ⟶ c') (g : m ⟶ m') :
    scalar (f ⊙ₗₘ g) = scalar f * scalar g := rfl

/-- The scalar of `f ⊵ᵣ d`, for the right action of the pointed category on itself. -/
@[simp] theorem scalar_actionHomLeft_right {m m' : Pointed b} (f : m ⟶ m') (d : Pointed b) :
    scalar (f ⊵ᵣ d) = scalar f := rfl

/-- The scalar of `m ⊴ᵣ f`, for the right action of the pointed category on itself. -/
@[simp] theorem scalar_actionHomRight_right (m : Pointed b) {d d' : Pointed b} (f : d ⟶ d') :
    scalar (m ⊴ᵣ f) = scalar f := rfl

/-- The scalar of `f ⊙ᵣₘ g`, for the right action of the pointed category on itself. -/
@[simp] theorem scalar_actionHom_right {m m' d d' : Pointed b} (f : m ⟶ m') (g : d ⟶ d') :
    scalar (f ⊙ᵣₘ g) = scalar f * scalar g := rfl

/-- The associator of the left action of the pointed category on itself has scalar `1`. -/
@[simp] theorem scalar_actionAssocIso_left_hom (c c' m : Pointed b) :
    scalar (αₗ c c' m).hom = 1 := rfl

/-- The inverse associator of the left action of the pointed category on itself has
scalar `1`. -/
@[simp] theorem scalar_actionAssocIso_left_inv (c c' m : Pointed b) :
    scalar (αₗ c c' m).inv = 1 := scalar_associator_inv c c' m

/-- The associator of the right action of the pointed category on itself has scalar `1`. -/
@[simp] theorem scalar_actionAssocIso_right_hom (m d d' : Pointed b) :
    scalar (αᵣ m d d').hom = 1 := scalar_associator_inv m d d'

/-- The inverse associator of the right action of the pointed category on itself has
scalar `1`. -/
@[simp] theorem scalar_actionAssocIso_right_inv (m d d' : Pointed b) :
    scalar (αᵣ m d d').inv = 1 := rfl

/-- The unitor of the left action of the pointed category on itself has scalar `1`. -/
@[simp] theorem scalar_actionUnitIso_left_hom (m : Pointed b) :
    scalar (λₗ[Pointed b] m).hom = 1 := rfl

/-- The inverse unitor of the left action of the pointed category on itself has
scalar `1`. -/
@[simp] theorem scalar_actionUnitIso_left_inv (m : Pointed b) :
    scalar (λₗ[Pointed b] m).inv = 1 := scalar_leftUnitor_inv m

/-- The unitor of the right action of the pointed category on itself has scalar `1`. -/
@[simp] theorem scalar_actionUnitIso_right_hom (m : Pointed b) :
    scalar (ρᵣ[Pointed b] m).hom = 1 := rfl

/-- The inverse unitor of the right action of the pointed category on itself has
scalar `1`. -/
@[simp] theorem scalar_actionUnitIso_right_inv (m : Pointed b) :
    scalar (ρᵣ[Pointed b] m).inv = 1 := scalar_rightUnitor_inv m

/-- A family of scalars indexed by three degrees commutes with a triple of morphisms of the
pointed category: both sides vanish unless the three morphisms preserve degrees. -/
theorem scalar_mul_family_comm (ω : G → G → G → R) {c c' m m' d d' : Pointed b} (f : c ⟶ c')
    (g : m ⟶ m') (h : d ⟶ d') :
    scalar f * (scalar g * scalar h) * ω c'.deg m'.deg d'.deg =
      ω c.deg m.deg d.deg * (scalar f * (scalar g * scalar h)) := by
  by_cases hf : c.deg = c'.deg
  · by_cases hg : m.deg = m'.deg
    · by_cases hh : d.deg = d'.deg
      · rw [hf, hg, hh]
        ring
      · rw [scalar_eq_zero h hh]
        ring
    · rw [scalar_eq_zero g hg]
      ring
  · rw [scalar_eq_zero f hf]
    ring

/-- A family of scalars indexed by two degrees commutes with a pair of morphisms of the
pointed category: both sides vanish unless the two morphisms preserve degrees. -/
theorem scalar_mul_family_comm₂ (χ : G → G → R) {c c' m m' : Pointed b} (f : c ⟶ c')
    (g : m ⟶ m') :
    scalar f * scalar g * χ c'.deg m'.deg = χ c.deg m.deg * (scalar f * scalar g) := by
  by_cases hf : c.deg = c'.deg
  · by_cases hg : m.deg = m'.deg
    · rw [hf, hg]
      ring
    · rw [scalar_eq_zero g hg]
      ring
  · rw [scalar_eq_zero f hf]
    ring

/-- The morphism of the pointed category that transports along an equality of objects has
scalar `1`. -/
@[simp] theorem scalar_eqToHom {x y : Pointed b} (h : x = y) : scalar (eqToHom h) = 1 := by
  subst h
  rfl

/-- A functor between pointed categories sends a morphism with scalar `1` between objects
of equal degree to a morphism with scalar `1`: such a morphism is a transport along an
equality of objects. -/
theorem scalar_map_eq_one {G' : Type u} {R' : Type v} [AddCommGroup G'] [CommRing R']
    {b' : Bicharacter G' R'} (F : Pointed b ⥤ Pointed b') {x y : Pointed b}
    (h : x.deg = y.deg) (f : x ⟶ y) (hf : scalar f = 1) : scalar (F.map f) = 1 := by
  have hxy : x = y := congrArg Pointed.mk h
  have hf' : f = eqToHom hxy := hom_ext (by rw [hf, scalar_eqToHom])
  rw [hf', eqToHom_map, scalar_eqToHom]

/-- A functor between pointed categories sends associators to morphisms with scalar `1`. -/
@[simp] theorem scalar_map_associator_hom {G' : Type u} {R' : Type v} [AddCommGroup G']
    [CommRing R'] {b' : Bicharacter G' R'} (F : Pointed b ⥤ Pointed b') (x y z : Pointed b) :
    scalar (F.map (α_ x y z).hom) = 1 :=
  scalar_map_eq_one F (add_assoc _ _ _) _ (scalar_associator_hom x y z)

/-- A functor between pointed categories sends inverse associators to morphisms with
scalar `1`. -/
@[simp] theorem scalar_map_associator_inv {G' : Type u} {R' : Type v} [AddCommGroup G']
    [CommRing R'] {b' : Bicharacter G' R'} (F : Pointed b ⥤ Pointed b') (x y z : Pointed b) :
    scalar (F.map (α_ x y z).inv) = 1 :=
  scalar_map_eq_one F (add_assoc _ _ _).symm _ (scalar_associator_inv x y z)

/-- The identity functor of the pointed category commutes with the left action of the
pointed category on itself through the isomorphisms `c ⊗ m ≅ c ⊗ m` with unit scalars
`χ c m`, for a family `χ` with `χ (c + c') m = χ c (c' + m) * χ c' m`. -/
@[instance_reducible]
def idLeftLinear (b : Bicharacter G R) (χ : G → G → Rˣ)
    (hχ : ∀ c c' m, χ (c + c') m = χ c (c' + m) * χ c' m) :
    (𝟭 (Pointed b)).LeftLinear (Pointed b) where
  μₗ c m := ofScalar (↑(χ c.deg m.deg)⁻¹) rfl
  δₗ c m := ofScalar (χ c.deg m.deg) rfl
  μₗ_naturality_left f m := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (((χ x y)⁻¹ : Rˣ) : R)) f (𝟙 m))
  μₗ_naturality_right c _ _ f := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (((χ x y)⁻¹ : Rˣ) : R)) (𝟙 c) f)
  μₗ_associativity c c' m := hom_ext (by
    simp [hχ, mul_comm])
  μₗ_unitality m := hom_ext (by
    have h := hχ 0 0 m.deg
    rw [add_zero, zero_add] at h
    simp [mul_eq_left.mp h.symm])
  δₗ_naturality_left f m := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (χ x y : R)) f (𝟙 m))
  δₗ_naturality_right c _ _ f := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (χ x y : R)) (𝟙 c) f)
  δₗ_associativity c c' m := hom_ext (by
    simp [hχ])
  δₗ_unitality_inv m := hom_ext (by
    have h := hχ 0 0 m.deg
    rw [add_zero, zero_add] at h
    simp [mul_eq_left.mp h.symm])
  μₗ_comp_δₗ c m := hom_ext (by simp)
  δₗ_comp_μₗ c m := hom_ext (by simp)

/-- The scalar of the left lineator of `idLeftLinear`. -/
@[simp] theorem scalar_δₗ_idLeftLinear (χ : G → G → Rˣ)
    (hχ : ∀ c c' m, χ (c + c') m = χ c (c' + m) * χ c' m) (c m : Pointed b) :
    scalar (@δₗ _ _ _ _ (𝟭 (Pointed b)) (Pointed b) _ _ _ _
      (idLeftLinear b χ hχ).toOplaxLeftLinear c m) = χ c.deg m.deg :=
  rfl

/-- The identity functor of the pointed category commutes with the right action of the
pointed category on itself through the isomorphisms `m ⊗ d ≅ m ⊗ d` with unit scalars
`χ m d`, for a family `χ` with `χ m (d + d') = χ (m + d) d' * χ m d`. -/
@[instance_reducible]
def idRightLinear (b : Bicharacter G R) (χ : G → G → Rˣ)
    (hχ : ∀ m d d', χ m (d + d') = χ (m + d) d' * χ m d) :
    (𝟭 (Pointed b)).RightLinear (Pointed b) where
  μᵣ m d := ofScalar (↑(χ m.deg d.deg)⁻¹) rfl
  δᵣ m d := ofScalar (χ m.deg d.deg) rfl
  μᵣ_naturality_right m _ _ f := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (((χ x y)⁻¹ : Rˣ) : R)) (𝟙 m) f)
  μᵣ_naturality_left f d := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (((χ x y)⁻¹ : Rˣ) : R)) f (𝟙 d))
  μᵣ_associativity m d d' := hom_ext (by
    simp [hχ, mul_comm])
  μᵣ_unitality m := hom_ext (by
    have h := hχ m.deg 0 0
    rw [add_zero, add_zero] at h
    simp [mul_eq_left.mp h.symm])
  δᵣ_naturality_right m _ _ f := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (χ x y : R)) (𝟙 m) f)
  δᵣ_naturality_left f d := hom_ext (by
    simpa using scalar_mul_family_comm₂ (fun x y => (χ x y : R)) f (𝟙 d))
  δᵣ_associativity m d d' := hom_ext (by
    simp [hχ])
  δᵣ_unitality_inv m := hom_ext (by
    have h := hχ m.deg 0 0
    rw [add_zero, add_zero] at h
    simp [mul_eq_left.mp h.symm])
  μᵣ_comp_δᵣ m d := hom_ext (by simp)
  δᵣ_comp_μᵣ m d := hom_ext (by simp)

/-- The scalar of the right lineator of `idRightLinear`. -/
@[simp] theorem scalar_δᵣ_idRightLinear (χ : G → G → Rˣ)
    (hχ : ∀ m d d', χ m (d + d') = χ (m + d) d' * χ m d) (m d : Pointed b) :
    scalar (@δᵣ _ _ _ _ (𝟭 (Pointed b)) (Pointed b) _ _ _ _
      (idRightLinear b χ hχ).toOplaxRightLinear m d) = χ m.deg d.deg :=
  rfl

end Pointed

end TensorCat
