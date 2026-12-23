/-
Two discrete monoids acting trivially on a linear category, with a middle associator given by
scalars; the tensor product of three objects as a functor of three variables.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor

/-!
# Twisted bimodule categories and triple tensor products

Material for examples of functors of three variables that are balanced over two monoidal
categories.

* `Published3.TwistedBimodule.bimodule γ`: for monoids `G` and `H` that act trivially on a linear
  category and a pairing `γ` of `G` and `H` with invertible scalars as values, the bimodule category
  whose middle associator is multiplication by `γ g h`.
* `Published3.TwistedBimodule.tensorTriple V`: the functor `(X, Y, Z) ↦ (X ⊗ Y) ⊗ Z` of a monoidal
  category, which is right exact and linear in each variable if the tensor product is.
-/

namespace Published3.TwistedBimodule

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section scalar

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- Multiplication by an invertible scalar, as an automorphism of an object of a linear category. -/
def scalar (z : kˣ) (X : E) : X ≅ X where
  hom := (z : k) • 𝟙 X
  inv := ((z⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.mul_inv, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.inv_mul, one_smul]

/-- Multiplication by a scalar commutes with every morphism. -/
theorem comp_scalar_hom (z : kˣ) {X Y : E} (f : X ⟶ Y) :
    f ≫ (scalar z Y).hom = (scalar z X).hom ≫ f := by
  simp [scalar]

/-- Multiplication by `z` and then by `z'` is multiplication by `z' * z`. -/
theorem scalar_hom_comp (z z' : kˣ) (X : E) :
    (scalar z X).hom ≫ (scalar z' X).hom = (scalar (z' * z) X).hom := by
  simp [scalar, smul_smul]

/-- Multiplication by `1` is the identity. -/
theorem scalar_one_hom (X : E) : (scalar (1 : kˣ) X).hom = 𝟙 X := by
  simp [scalar]

end scalar

section bimodule

attribute [local instance] trivialLeftAction trivialRightAction

variable {k : Type w} [Field k] {G H : Type u} [Monoid G] [Monoid H]
  (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]

/-- Two monoids `G` and `H`, viewed as discrete monoidal categories, act trivially on a linear
category `N` from the left and from the right.  A pairing `γ : G × H → kˣ`, multiplicative in both
variables, makes `N` a bimodule category: the middle associator is multiplication by `γ g h`. -/
@[reducible]
def bimodule (γ : G →* H →* kˣ) :
    BimoduleCategory.{v, u} (DiscreteIn.{u} G) (DiscreteIn.{u} H) N where
  middleAssocIso g n h := scalar (γ g.as h.as) n
  middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
    obtain rfl := DiscreteIn.eq_of_hom f
    obtain rfl := DiscreteIn.eq_of_hom h
    exact comp_scalar_hom _ g
  pentagon_left c c' m d := by
    change 𝟙 m ≫ (scalar (γ c.as d.as) m).hom ≫ (scalar (γ c'.as d.as) m).hom =
      (scalar (γ (c.as * c'.as) d.as) m).hom ≫ 𝟙 m
    rw [scalar_hom_comp, Category.id_comp, Category.comp_id, map_mul, MonoidHom.mul_apply, mul_comm]
  pentagon_right c m d d' := by
    change (scalar (γ c.as (d.as * d'.as)) m).hom ≫ 𝟙 m =
      𝟙 m ≫ (scalar (γ c.as d.as) m).hom ≫ (scalar (γ c.as d'.as) m).hom
    rw [scalar_hom_comp, Category.id_comp, Category.comp_id, map_mul, mul_comm]
  triangle_left m d := by
    change (scalar (γ 1 d.as) m).hom ≫ 𝟙 m = 𝟙 m
    rw [map_one, MonoidHom.one_apply, scalar_one_hom, Category.comp_id]
  triangle_right c m := by
    change (scalar (γ c.as 1) m).hom ≫ 𝟙 m = 𝟙 m
    rw [map_one, scalar_one_hom, Category.comp_id]

end bimodule

section tensorTriple

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The tensor product of three objects, `(X, Y, Z) ↦ (X ⊗ Y) ⊗ Z`, as a functor of three
variables. -/
def tensorTriple : V ⥤ V ⥤ V ⥤ V :=
  curriedTensor V ⋙ (Functor.whiskeringRight V V (V ⥤ V)).obj (curriedTensor V)

variable {V} {k : Type w} [Field k] [Preadditive V] [Linear k V]

/-- If the tensor product is right exact and linear in each variable, then the tensor product of
three objects is right exact and linear in the first variable. -/
theorem isRightExactLinear_tensorTriple (h : IsRightExactBilinear k (curriedTensor V)) (Y Z : V) :
    IsRightExactLinear k (((tensorTriple V).flip.obj Y).flip.obj Z) :=
  (h.2 Y).comp (h.2 Z)

/-- If the tensor product is right exact and linear in each variable, then the tensor product of
three objects is right exact and linear in the second and in the third variable. -/
theorem isRightExactBilinear_tensorTriple_obj (h : IsRightExactBilinear k (curriedTensor V))
    (X : V) : IsRightExactBilinear k ((tensorTriple V).obj X) :=
  ⟨fun Y => h.1 (X ⊗ Y), fun Z => (h.1 X).comp (h.2 Z)⟩

end tensorTriple

end Published3.TwistedBimodule
