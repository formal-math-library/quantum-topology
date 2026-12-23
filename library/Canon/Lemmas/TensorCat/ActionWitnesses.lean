/-
Witnesses for the tests of module categories and module functors: the trivial action, the
evaluation action of all endofunctors, relabelling functors of graded lines, and a tensor
product of abelian groups that is not left exact.
-/
import Canon.Lemmas.GradedLines.Basic
import Canon.Lemmas.TensorCat.TrivialAction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Witnesses for module categories and module functors

Small constructions, stated in Mathlib's terms only, that serve as examples and counterexamples
in the tests of bilinear actions, module categories and module functors.

* `TensorCat.TrivialAct M`: a copy of the category `M` that carries the trivial action
  `c ⊙ₗ m = m` of every monoidal category as an instance (`TensorCat.trivialLeftAction`),
  together with the linear structure of `M`. The action is linear in the second variable and
  never additive in the first one unless `M` is zero; every endofunctor is a module functor
  for it (`TensorCat.TrivialAct.leftLinear`).
* `TensorCat.EndoAct M`: the endofunctors of `M`, with composition `F ⊗ G = F ∘ G` as tensor
  product, acting on `M` by evaluation. Natural transformations are added and multiplied by
  scalars pointwise, so the action is linear and exact in the acting variable
  (`TensorCat.EndoAct.add_actionHomLeft`, `TensorCat.EndoAct.preservesFiniteLimits_actionRight`);
  it is not additive in the acted variable (`TensorCat.EndoAct.actionHomRight_const_zero`).
* `TensorCat.TrivialAct.of`, `TensorCat.TrivialAct.val`, `TensorCat.TrivialAct.functor F`: objects
  and endofunctors of `M` on the copy `TrivialAct M`.
* `GradedLines.RatIntLines`: the rational lines graded by the integers.
* `GradedLines.relabel χ σ`: the endofunctor of the graded lines that moves the line of degree
  `a` to degree `σ a`; for a bijection `σ` it is an equivalence.
* `GradedLines.degreeScalar χ s`: the natural transformation of the identity functor of the
  graded lines that multiplies the line of degree `a` by `s a`.
* `TensorCat.not_preservesFiniteLimits_tensorRight_zmod_two`: tensoring abelian groups with the
  group of order two is not left exact.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite

universe w v₁ u₁ v₂ u₂ v u

/-- A copy of the category `M`, on which every monoidal category acts trivially. -/
def TrivialAct (M : Type u₂) : Type u₂ := M

namespace TrivialAct

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]

/-- The copy of `M` has the category structure of `M`. -/
instance category : Category.{v₂} (TrivialAct M) := inferInstanceAs (Category.{v₂} M)

/-- The copy of `M` is preadditive when `M` is. -/
instance preadditive [Preadditive M] : Preadditive (TrivialAct M) :=
  inferInstanceAs (Preadditive M)

/-- The copy of `M` is linear when `M` is. -/
instance linear (k : Type w) [Semiring k] [Preadditive M] [Linear k M] :
    Linear k (TrivialAct M) :=
  inferInstanceAs (Linear k M)

/-- The trivial action of a monoidal category `C` on the copy of `M`: `c ⊙ₗ m = m`,
`f ⊵ₗ m = 𝟙 m` and `c ⊴ₗ g = g`, with identities as structure isomorphisms. -/
instance trivialAction : MonoidalLeftAction C (TrivialAct M) :=
  (trivialLeftAction C M : MonoidalLeftAction C M)

variable {C M}

/-- The trivial action fixes every object. -/
@[simp]
theorem actionObj_eq (c : C) (m : TrivialAct M) : c ⊙ₗ m = m := rfl

/-- Under the trivial action every morphism of `C` acts as an identity. -/
@[simp]
theorem actionHomLeft_eq {c c' : C} (f : c ⟶ c') (m : TrivialAct M) : f ⊵ₗ m = 𝟙 m := rfl

/-- The trivial action fixes every morphism of `M`. -/
@[simp]
theorem actionHomRight_eq (c : C) {m m' : TrivialAct M} (g : m ⟶ m') : c ⊴ₗ g = g := rfl

/-- The associativity isomorphisms of the trivial action are identities. -/
@[simp]
theorem actionAssocIso_eq (c c' : C) (m : TrivialAct M) : αₗ c c' m = Iso.refl m := rfl

/-- The unit isomorphisms of the trivial action are identities. -/
@[simp]
theorem actionUnitIso_eq (m : TrivialAct M) : λₗ[C] m = Iso.refl m := rfl

variable (C) in
/-- Under the trivial action every endofunctor is a module functor, with identities as its
module structure. -/
@[instance_reducible]
def leftLinear (F : TrivialAct M ⥤ TrivialAct M) : F.LeftLinear C where
  μₗ _ m := 𝟙 (F.obj m)
  δₗ _ m := 𝟙 (F.obj m)
  μₗ_naturality_left := by intros; simp
  μₗ_naturality_right := by intros; simp
  μₗ_associativity := by intros; simp
  μₗ_unitality := by intros; simp
  δₗ_naturality_left := by intros; simp
  δₗ_naturality_right := by intros; simp
  δₗ_associativity := by intros; simp
  δₗ_unitality_inv := by intros; simp
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- The object of the copy `TrivialAct M` given by an object of `M`. -/
def of (m : M) : TrivialAct M := m

/-- The object of `M` under an object of the copy `TrivialAct M`. -/
def val (m : TrivialAct M) : M := m

omit [Category.{v₂} M] in
/-- Passing to the copy and back gives the object of `M` again. -/
@[simp]
theorem val_of (m : M) : val (of m) = m := rfl

omit [Category.{v₂} M] in
/-- Passing to `M` and back gives the object of the copy again. -/
@[simp]
theorem of_val (m : TrivialAct M) : of (val m) = m := rfl

/-- An endofunctor of `M`, as an endofunctor of the copy `TrivialAct M`. -/
def functor (F : M ⥤ M) : TrivialAct M ⥤ TrivialAct M := F

/-- The endofunctor of the copy acts on objects as the endofunctor of `M`. -/
@[simp]
theorem functor_obj (F : M ⥤ M) (m : TrivialAct M) :
    (functor F).obj m = of (F.obj (val m)) := rfl

/-- An additive endofunctor of `M` is additive as an endofunctor of the copy. -/
instance functor_additive [Preadditive M] (F : M ⥤ M) [h : F.Additive] :
    (functor F).Additive := h

/-- A linear endofunctor of `M` is linear as an endofunctor of the copy. -/
instance functor_linear (k : Type w) [Semiring k] [Preadditive M] [Linear k M] (F : M ⥤ M)
    [F.Additive] [h : F.Linear k] : (functor F).Linear k := h

/-- A right exact endofunctor of `M` is right exact as an endofunctor of the copy. -/
theorem functor_preservesFiniteColimits (F : M ⥤ M) (h : PreservesFiniteColimits F) :
    PreservesFiniteColimits (functor F) := h

end TrivialAct

/-- The endofunctors of the category `M`, with composition `F ⊗ G = F ∘ G` as tensor product:
the monoidal opposite of Mathlib's monoidal category of endofunctors, whose tensor product
composes in the other order. -/
def EndoAct (M : Type u) [Category.{v} M] : Type max u v := (M ⥤ M)ᴹᵒᵖ

namespace EndoAct

variable (M : Type u) [Category.{v} M]

/-- The endofunctors of `M` with the natural transformations as morphisms. -/
instance category : Category.{max u v} (EndoAct M) :=
  inferInstanceAs (Category.{max u v} (M ⥤ M)ᴹᵒᵖ)

/-- The endofunctors of `M` are monoidal under composition, `F ⊗ G` being `F` after `G`. -/
instance monoidalCategory : MonoidalCategory (EndoAct M) :=
  letI := endofunctorMonoidalCategory M
  inferInstanceAs (MonoidalCategory (M ⥤ M)ᴹᵒᵖ)

/-- The evaluation action of the endofunctors of `M` on `M`: `F ⊙ₗ m = F m`, a natural
transformation acts by its component and `F ⊴ₗ g = F g`. -/
instance evaluationAction : MonoidalLeftAction (EndoAct M) M :=
  letI := endofunctorMonoidalCategory M
  (actionOfMonoidalFunctorToEndofunctorMop (𝟭 (M ⥤ M)ᴹᵒᵖ) : MonoidalLeftAction (M ⥤ M)ᴹᵒᵖ M)

variable {M}

/-- The endofunctor of `M` underlying an object of `EndoAct M`. -/
def functor (F : EndoAct M) : M ⥤ M := MonoidalOpposite.unmop F

/-- The object of `EndoAct M` given by an endofunctor of `M`. -/
def of (F : M ⥤ M) : EndoAct M := MonoidalOpposite.mop F

/-- The natural transformation underlying a morphism of `EndoAct M`. -/
def natTrans {F G : EndoAct M} (ν : F ⟶ G) : F.functor ⟶ G.functor := Quiver.Hom.unmop ν

/-- The endofunctor underlying the object given by `F` is `F`. -/
@[simp]
theorem functor_of (F : M ⥤ M) : (of F).functor = F := rfl

/-- An endofunctor acts on an object by evaluation. -/
@[simp]
theorem actionObj_eq (F : EndoAct M) (m : M) : F ⊙ₗ m = F.functor.obj m := rfl

/-- A natural transformation acts on an object by its component. -/
@[simp]
theorem actionHomLeft_eq {F G : EndoAct M} (ν : F ⟶ G) (m : M) :
    ν ⊵ₗ m = (natTrans ν).app m := rfl

/-- An endofunctor acts on a morphism of `M` by its value on it. -/
@[simp]
theorem actionHomRight_eq (F : EndoAct M) {m m' : M} (g : m ⟶ m') :
    F ⊴ₗ g = F.functor.map g := rfl

/-- Morphisms of `EndoAct M` are the natural transformations of the underlying functors. -/
def homEquiv (F G : EndoAct M) : (F ⟶ G) ≃ (F.functor ⟶ G.functor) where
  toFun ν := natTrans ν
  invFun ν := Quiver.Hom.mop ν
  left_inv _ := rfl
  right_inv _ := rfl

section Linear

variable [Preadditive M]

/-- The endofunctors of a preadditive category form a preadditive category: natural
transformations are added componentwise. -/
instance preadditive : Preadditive (EndoAct M) where
  homGroup F G := (homEquiv F G).addCommGroup
  add_comp _ _ _ f f' g := Quiver.Hom.unmop_inj
    (Preadditive.add_comp _ _ _ (natTrans f) (natTrans f') (natTrans g))
  comp_add _ _ _ f g g' := Quiver.Hom.unmop_inj
    (Preadditive.comp_add _ _ _ (natTrans f) (natTrans g) (natTrans g'))

/-- The natural transformation underlying a sum is the sum of the natural transformations. -/
@[simp]
theorem natTrans_add {F G : EndoAct M} (ν ν' : F ⟶ G) :
    natTrans (ν + ν') = natTrans ν + natTrans ν' := rfl

variable (k : Type w) [Semiring k] [Linear k M]

/-- The endofunctors of a linear category form a linear category: natural transformations are
multiplied by scalars componentwise. -/
instance linear : Linear k (EndoAct M) where
  homModule F G := (homEquiv F G).module k
  smul_comp _ _ _ r f g := Quiver.Hom.unmop_inj
    (Linear.smul_comp _ _ _ r (natTrans f) (natTrans g))
  comp_smul _ _ _ f r g := Quiver.Hom.unmop_inj
    (Linear.comp_smul _ _ _ (natTrans f) r (natTrans g))

/-- The natural transformation underlying a scalar multiple is the scalar multiple of the
natural transformation. -/
@[simp]
theorem natTrans_smul {F G : EndoAct M} (r : k) (ν : F ⟶ G) :
    natTrans (r • ν) = r • natTrans ν := rfl

/-- The evaluation action is additive in the acting variable. -/
theorem add_actionHomLeft {F G : EndoAct M} (ν ν' : F ⟶ G) (m : M) :
    (ν + ν') ⊵ₗ m = ν ⊵ₗ m + ν' ⊵ₗ m := rfl

/-- The evaluation action is linear in the acting variable. -/
theorem smul_actionHomLeft (r : k) {F G : EndoAct M} (ν : F ⟶ G) (m : M) :
    (r • ν) ⊵ₗ m = r • ν ⊵ₗ m := rfl

/-- The evaluation action is not additive in the acted variable: the constant endofunctor at
an object `X` sends the zero endomorphism of `X` to the identity. -/
theorem actionHomRight_const_zero (X : M) :
    of ((Functor.const M).obj X) ⊴ₗ (0 : X ⟶ X) = 𝟙 X := rfl

end Linear

/-- Evaluation at an object, as a functor from the endofunctors of `M` to `M`, is the action
on that object. -/
theorem actionRight_eq (m : M) :
    actionRight (EndoAct M) m = unmopFunctor (M ⥤ M) ⋙ (evaluation M M).obj m := rfl

/-- The evaluation action is left exact in the acting variable: evaluation of endofunctors at
an object preserves finite limits, which are computed pointwise. -/
theorem preservesFiniteLimits_actionRight [HasFiniteLimits M] (m : M) :
    PreservesFiniteLimits (actionRight (EndoAct M) m) := by
  have h₁ : PreservesLimitsOfSize.{0, 0} (unmopFunctor (M ⥤ M)) :=
    (mopEquiv (M ⥤ M)).toAdjunction.rightAdjoint_preservesLimits
  have h₂ : PreservesFiniteLimits (unmopFunctor (M ⥤ M)) :=
    PreservesFiniteLimits.mk fun J _ _ => inferInstance
  have h₃ : PreservesFiniteLimits ((evaluation M M).obj m) :=
    PreservesFiniteLimits.mk fun J _ _ => inferInstance
  have h₄ : PreservesFiniteLimits (unmopFunctor (M ⥤ M) ⋙ (evaluation M M).obj m) :=
    comp_preservesFiniteLimits _ _
  exact h₄

/-- The evaluation action is right exact in the acting variable: evaluation of endofunctors at
an object preserves finite colimits, which are computed pointwise. -/
theorem preservesFiniteColimits_actionRight [HasFiniteColimits M] (m : M) :
    PreservesFiniteColimits (actionRight (EndoAct M) m) := by
  have h₁ : PreservesColimitsOfSize.{0, 0} (unmopFunctor (M ⥤ M)) :=
    (unmopEquiv (M ⥤ M)).toAdjunction.leftAdjoint_preservesColimits
  have h₂ : PreservesFiniteColimits (unmopFunctor (M ⥤ M)) :=
    PreservesFiniteColimits.mk fun J _ _ => inferInstance
  have h₃ : PreservesFiniteColimits ((evaluation M M).obj m) :=
    PreservesFiniteColimits.mk fun J _ _ => inferInstance
  have h₄ : PreservesFiniteColimits (unmopFunctor (M ⥤ M) ⋙ (evaluation M M).obj m) :=
    comp_preservesFiniteColimits _ _
  exact h₄

end EndoAct

end TensorCat

namespace GradedLines

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u w

/-- The rational lines graded by the integers, with trivial bicharacter. -/
abbrev RatIntLines : Type := Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)

variable {A : Type u} [AddCommMonoid A] {k : Type w} [CommRing k]
  (χ : A →+ A →+ Additive kˣ)

/-- Relabelling the degrees of the graded lines along a function `σ`: the line of degree `a`
goes to the line of degree `σ a`, and a morphism to the morphism with the same scalar. -/
def relabel (σ : A → A) : Lines χ ⥤ Lines χ where
  obj X := Lines.of χ (σ X.deg)
  map f := ⟨Lines.scalar f, fun h => Lines.scalar_eq_zero f fun e => h (congrArg σ e)⟩
  map_id _ := Lines.hom_ext rfl
  map_comp _ _ := Lines.hom_ext rfl

variable {χ}

/-- Relabelling sends the line of degree `a` to the line of degree `σ a`. -/
@[simp]
theorem deg_relabel_obj (σ : A → A) (X : Lines χ) : ((relabel χ σ).obj X).deg = σ X.deg := rfl

/-- Relabelling keeps the scalar of a morphism. -/
@[simp]
theorem scalar_relabel_map (σ : A → A) {X Y : Lines χ} (f : X ⟶ Y) :
    Lines.scalar ((relabel χ σ).map f) = Lines.scalar f := rfl

/-- Relabelling is an additive functor. -/
instance relabel_additive (σ : A → A) : (relabel χ σ).Additive where
  map_add := Lines.hom_ext rfl

/-- Relabelling is a linear functor. -/
instance relabel_linear (σ : A → A) : (relabel χ σ).Linear k where
  map_smul _ _ := Lines.hom_ext rfl

/-- Relabelling along a bijection is an equivalence of categories. -/
def relabelEquivalence (σ : A ≃ A) : Lines χ ≌ Lines χ :=
  CategoryTheory.Equivalence.mk (relabel χ σ) (relabel χ σ.symm)
    (NatIso.ofComponents (fun X => Lines.isoOfUnit (σ.symm_apply_apply X.deg).symm 1)
      (fun f => Lines.hom_ext (by
        change Lines.scalar f * ((1 : kˣ) : k) = ((1 : kˣ) : k) * Lines.scalar f
        rw [Units.val_one, mul_one, one_mul])))
    (NatIso.ofComponents (fun X => Lines.isoOfUnit (σ.apply_symm_apply X.deg) 1)
      (fun f => Lines.hom_ext (by
        change Lines.scalar f * ((1 : kˣ) : k) = ((1 : kˣ) : k) * Lines.scalar f
        rw [Units.val_one, mul_one, one_mul])))

/-- Relabelling along a bijection preserves finite colimits. -/
theorem preservesFiniteColimits_relabel (σ : A ≃ A) :
    PreservesFiniteColimits (relabel χ σ) := by
  have : PreservesColimitsOfSize.{0, 0} (relabel χ σ) :=
    (relabelEquivalence (χ := χ) σ).toAdjunction.leftAdjoint_preservesColimits
  exact PreservesFiniteColimits.mk fun J _ _ => inferInstance

variable (χ) in
/-- The natural transformation of the identity functor of the graded lines that multiplies the
line of degree `a` by the scalar `s a`. -/
def degreeScalar (s : A → k) : 𝟭 (Lines χ) ⟶ 𝟭 (Lines χ) where
  app X := Lines.ofScalar rfl (s X.deg)
  naturality X Y f := by
    apply Lines.hom_ext
    by_cases h : X.deg = Y.deg
    · simp [h, mul_comm]
    · simp [Lines.scalar_eq_zero f h]

/-- The component of the degree scalar at the line of degree `a` is the scalar `s a`. -/
@[simp]
theorem scalar_degreeScalar_app (s : A → k) (X : Lines χ) :
    Lines.scalar ((degreeScalar χ s).app X) = s X.deg := rfl

end GradedLines

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- Tensoring abelian groups with the group of order two is not left exact. -/
theorem not_preservesFiniteLimits_tensorRight_zmod_two :
    ¬ PreservesFiniteLimits (tensorRight (ModuleCat.of ℤ (ZMod 2))) := by
  intro h
  have hflat : Module.Flat ℤ (ZMod 2) :=
    (Module.Flat.iff_preservesFiniteLimits_tensorRight (ModuleCat.of ℤ (ZMod 2))).2 h
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (by norm_num))
  have h01 : (1 : ZMod 2) = 0 := hreg (by decide)
  exact absurd h01 (by decide)

end TensorCat
