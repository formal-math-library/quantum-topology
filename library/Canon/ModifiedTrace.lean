import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Partial traces, ambidextrous objects and traces on ideals

In a ribbon category the twist and the braiding turn the dual `X^*` of an object `X` into a
dual on the other side as well. With these two dualities one closes off the right or the left
tensor factor of a morphism: the partial traces. A right trace on an ideal is a family of
linear forms on the endomorphism algebras of the objects of the ideal which is cyclic and
compatible with the right partial trace; in a ribbon category it is compatible with the left
partial trace as well, and is called a trace on the ideal, or a modified trace.

The dual of `X` is Mathlib's right dual `Xᘁ`, with coevaluation `η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ` and
evaluation `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C`. The twist is an explicit argument `θ : 𝟭 C ≅ 𝟭 C`, as in
`TensorCat.IsRibbon`.

## Main definitions

* `ModifiedTrace.twistedEvaluation θ X : X ⊗ Xᘁ ⟶ 𝟙_ C` and
  `ModifiedTrace.twistedCoevaluation θ X : 𝟙_ C ⟶ Xᘁ ⊗ X`: the duality on the other side.
* `ModifiedTrace.rightPartialTrace θ W f` and `ModifiedTrace.leftPartialTrace θ W f`.
* `ModifiedTrace.IsIdeal I` and `ModifiedTrace.rightIdealOf J`: ideals of a monoidal category
  and the class of retracts of the objects `J ⊗ X`.
* `ModifiedTrace.IsSimple k J`: the endomorphisms of `J` are the scalars.
* `ModifiedTrace.IsAmbidextrous k θ J`: `θ` is a ribbon twist, `J` is simple and the two
  partial traces agree on `End (J ⊗ J)`.
* `ModifiedTrace.IsRightTrace θ I t`: `θ` is a ribbon twist and the family `t` is a right
  trace on the ideal `I`.
-/

universe w v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory

section Duality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The evaluation on the other side, `d'_X : X ⊗ X^* ⟶ 𝟙`, of a braided monoidal category
with duals and an automorphism `θ` of the identity functor: `d'_X = d_X ∘ c_{X,X^*} ∘ (θ_X ⊗ id)`,
where `d_X : X^* ⊗ X ⟶ 𝟙` is the evaluation and `c` is the braiding.

Convention: defined for every automorphism `θ` of the identity functor; it is the duality morphism of a ribbon category when `θ` is its twist.

See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
def twistedEvaluation (θ : 𝟭 C ≅ 𝟭 C) (X : C) : X ⊗ Xᘁ ⟶ 𝟙_ C :=
  θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

/-- The coevaluation on the other side, `b'_X : 𝟙 ⟶ X^* ⊗ X`, of a braided monoidal category
with duals and an automorphism `θ` of the identity functor: `b'_X = (id ⊗ θ_X) ∘ c_{X,X^*} ∘ b_X`,
where `b_X : 𝟙 ⟶ X ⊗ X^*` is the coevaluation and `c` is the braiding.

Convention: defined for every automorphism `θ` of the identity functor; it is the duality morphism of a ribbon category when `θ` is its twist.

See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
def twistedCoevaluation (θ : 𝟭 C ≅ 𝟭 C) (X : C) : 𝟙_ C ⟶ Xᘁ ⊗ X :=
  η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ θ.hom.app X

/-- The right partial trace of `f : V ⊗ W ⟶ V' ⊗ W` with respect to `W`, a morphism `V ⟶ V'`:
the factor `W` is closed off on the right by the coevaluation `b_W` and the evaluation on the
other side, `(id_{V'} ⊗ d'_W) ∘ (f ⊗ id_{W^*}) ∘ (id_V ⊗ b_W)`.

Convention: defined for every automorphism `θ` of the identity functor; for the twist of a ribbon category it is the right partial trace of its pivotal structure, through `twistedEvaluation`.

See more: geer-patureau-virelizier-traces-ideals p.5 -/
def rightPartialTrace (θ : 𝟭 C ≅ 𝟭 C) {V V' : C} (W : C) (f : V ⊗ W ⟶ V' ⊗ W) : V ⟶ V' :=
  (ρ_ V).inv ≫ V ◁ η_ W Wᘁ ≫ (α_ V W Wᘁ).inv ≫ f ▷ Wᘁ ≫ (α_ V' W Wᘁ).hom ≫
    V' ◁ twistedEvaluation θ W ≫ (ρ_ V').hom

/-- The left partial trace of `f : W ⊗ V ⟶ W ⊗ V'` with respect to `W`, a morphism `V ⟶ V'`:
the factor `W` is closed off on the left by the coevaluation on the other side and the
evaluation `d_W`, `(d_W ⊗ id_{V'}) ∘ (id_{W^*} ⊗ f) ∘ (b'_W ⊗ id_V)`.

Convention: defined for every automorphism `θ` of the identity functor; for the twist of a ribbon category it is the left partial trace of its pivotal structure, through `twistedCoevaluation`.

See more: geer-patureau-virelizier-traces-ideals p.5 -/
def leftPartialTrace (θ : 𝟭 C ≅ 𝟭 C) (W : C) {V V' : C} (f : W ⊗ V ⟶ W ⊗ V') : V ⟶ V' :=
  (λ_ V).inv ≫ twistedCoevaluation θ W ▷ V ≫ (α_ Wᘁ W V).hom ≫ Wᘁ ◁ f ≫ (α_ Wᘁ W V').inv ≫
    ε_ W Wᘁ ▷ V' ≫ (λ_ V').hom

end Duality

section Ideal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A class `I` of objects of a monoidal category is an ideal when it is closed under retracts
and under tensoring with arbitrary objects, on the right and on the left.

See more: geer-patureau-virelizier-traces-ideals p.6 -/
def IsIdeal (I : ObjectProperty C) : Prop :=
  I.IsStableUnderRetracts ∧ ∀ X Y : C, I X → I (X ⊗ Y) ∧ I (Y ⊗ X)

/-- The class of the retracts of the objects `J ⊗ X`, for `X` any object: the right ideal
generated by `J`. In a braided monoidal category it is the ideal generated by `J`.

See more: geer-patureau-virelizier-traces-ideals p.17 -/
def rightIdealOf (J : C) : ObjectProperty C :=
  fun P => ∃ X : C, Nonempty (Retract P (J ⊗ X))

end Ideal

section Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object `J` of a `k`-linear category is simple when the map `k → End(J)`, `a ↦ a • id_J`,
is a bijection.

See more: geer-patureau-virelizier-traces-ideals p.6 -/
def IsSimple (J : C) : Prop :=
  Function.Bijective fun a : k => a • 𝟙 J

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- An object `J` of a ribbon category is ambidextrous when it is simple and the left and the
right partial trace with respect to `J` agree on every endomorphism of `J ⊗ J`. The automorphism
`θ` is required to be a ribbon twist: the category is pivotal through it, and the partial traces
are those of this pivotal structure.

Convention: the pivotal category of the source is a ribbon category here, pivotal through its twist `θ`; there (Remark 9) the source's condition is that the form `⟨ ⟩` of the simple object agrees on the two partial traces of every endomorphism of `J ⊗ J`, and `⟨ ⟩` is bijective.

See more: geer-patureau-virelizier-traces-ideals p.20, geer-patureau-virelizier-traces-ideals p.18 -/
def IsAmbidextrous (θ : 𝟭 C ≅ 𝟭 C) (J : C) : Prop :=
  TensorCat.IsRibbon θ ∧ IsSimple k J ∧
    ∀ f : J ⊗ J ⟶ J ⊗ J, leftPartialTrace θ J f = rightPartialTrace θ J f

variable {k}

/-- A right trace on an ideal `I` of a ribbon category: a family of `k`-linear forms
`t_P : End(P) → k`, one for each object `P` of `I`, such that `t_V (g ∘ f) = t_W (f ∘ g)` for
all morphisms `f : V ⟶ W` and `g : W ⟶ V` between objects of `I`, and
`t_{V ⊗ W} (f) = t_V (tr_r^W (f))` for every object `V` of `I`, every object `W` and every
endomorphism `f` of `V ⊗ W`. The automorphism `θ` is required to be a ribbon twist: the category
is pivotal through it, and `tr_r` is the right partial trace of this pivotal structure.

Convention: the pivotal category of the source is a ribbon category here, pivotal through its twist `θ`; there a right ideal is an ideal, and a right trace on it is also a left trace, hence a trace on the ideal: the modified trace of Geer, Kujawa and Patureau-Mirand.

See more: geer-patureau-virelizier-traces-ideals p.7 -/
def IsRightTrace (θ : 𝟭 C ≅ 𝟭 C) (I : ObjectProperty C)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) : Prop :=
  TensorCat.IsRibbon θ ∧ IsIdeal I ∧
  (∀ (V W : I.FullSubcategory) (f : V.obj ⟶ W.obj) (g : W.obj ⟶ V.obj),
      t V (f ≫ g) = t W (g ≫ f)) ∧
  ∀ (V : I.FullSubcategory) (W : C) (h : I (V.obj ⊗ W)) (f : V.obj ⊗ W ⟶ V.obj ⊗ W),
      t ⟨V.obj ⊗ W, h⟩ f = t V (rightPartialTrace θ W f)

end Linear

end ModifiedTrace
