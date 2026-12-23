import Canon.Lemmas.SatakeTheory.Existence.JoinOperations
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal functors to the objects over one label

Let a category lie over the operators of the factorisation operad, such as the homotopy category
of a family of sheaves.  A functor from a monoidal category to its objects over one label is
monoidal for convolution when the pair of two values has the value of the tensor product as its
universal image, naturally and associatively.  It is commutative when both joins of a pair of
values over two labels have one universal image, which brings the two orders of a tensor product
together by the braiding.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Sections 5.2 and 5.3.

## Main definitions

* `SatakeTheory.OneLabelFunctor C P`: a monoidal functor from `C` to the objects over one label.
* `SatakeTheory.OneLabelFunctor.IsExchanged`: its commutativity over two labels.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all joinFirst joinLast
  surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory

/-- All steps but the last. -/
abbrev firstSteps (n : ℕ) : steps.{w} (n + 1) ⟶ steps n := selectSteps Fin.castSuccEmb

/-- All steps but the first. -/
abbrev lastSteps (n : ℕ) : steps.{w} (n + 1) ⟶ steps n := selectSteps (Fin.succEmb n)

/-- The convolution of all steps. -/
abbrev convolveSteps (n : ℕ) : steps.{w} (n + 1) ⟶ steps 1 :=
  stepsMap (all (n + 1)) (surjective_all n)

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- A functor from a monoidal category to the objects over one label of a category over the
operators, with a pair for any two values, and the value of the tensor product as universal image
of the pair under convolution. -/
structure OneLabelFunctor where
  /-- The functor. -/
  toFunctor : C ⥤ 𝒳
  isHomLift_map {V W : C} (f : V ⟶ W) : P.IsHomLift (𝟙 (steps 1)) (toFunctor.map f)
  /-- The pair of two values. -/
  pair (V W : C) : 𝒳
  /-- The first member of a pair. -/
  fst (V W : C) : pair V W ⟶ toFunctor.obj V
  /-- The second member of a pair. -/
  snd (V W : C) : pair V W ⟶ toFunctor.obj W
  isStronglyCocartesian_fst (V W : C) : P.IsStronglyCocartesian (firstSteps 1) (fst V W)
  isStronglyCocartesian_snd (V W : C) : P.IsStronglyCocartesian (lastSteps 1) (snd V W)
  /-- The convolution of a pair. -/
  mul (V W : C) : pair V W ⟶ toFunctor.obj (V ⊗ W)
  isStronglyCocartesian_mul (V W : C) : P.IsStronglyCocartesian (convolveSteps 1) (mul V W)
  /-- Convolution is natural. -/
  mul_natural {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') (h : pair V W ⟶ pair V' W')
    [P.IsHomLift (𝟙 (steps 2)) h] (h₁ : h ≫ fst V' W' = fst V W ≫ toFunctor.map f)
    (h₂ : h ≫ snd V' W' = snd V W ≫ toFunctor.map g) :
    h ≫ mul V' W' = mul V W ≫ toFunctor.map (f ⊗ₘ g)
  /-- Convolution is associative. -/
  mul_assoc {U V W : C} {T : 𝒳} (a : T ⟶ pair U V) (b : T ⟶ pair V W) (l : T ⟶ pair (U ⊗ V) W)
    (r : T ⟶ pair U (V ⊗ W)) [P.IsHomLift (firstSteps 2) a] [P.IsHomLift (lastSteps 2) b]
    [P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l]
    [P.IsHomLift (stepsMap joinLast surjective_joinLast) r] (hab : a ≫ snd U V = b ≫ fst V W)
    (l₁ : l ≫ fst (U ⊗ V) W = a ≫ mul U V) (l₂ : l ≫ snd (U ⊗ V) W = b ≫ snd V W)
    (r₁ : r ≫ fst U (V ⊗ W) = a ≫ fst U V) (r₂ : r ≫ snd U (V ⊗ W) = b ≫ mul V W) :
    l ≫ mul (U ⊗ V) W ≫ toFunctor.map (α_ U V W).hom = r ≫ mul U (V ⊗ W)

namespace OneLabelFunctor

variable {C P} [BraidedCategory C] (F : OneLabelFunctor C P)

/-- The two joins of a pair of values to one step with two labels have one universal image.  It
has one restriction to disjoint labels, and brought together its labels give the convolutions in
both orders, which the braiding compares. -/
def IsExchanged : Prop :=
  ∀ (V W : C) (s : F.pair V W ⟶ F.pair W V), s ≫ F.fst W V = F.snd V W →
    s ≫ F.snd W V = F.fst V W →
    ∃ (J J' : 𝒳) (a a' : F.pair V W ⟶ J) (ρ : J ⟶ J') (δ : J ⟶ F.toFunctor.obj (V ⊗ W)),
      P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _)) a ∧
      P.IsStronglyCocartesian (joinSteps 1 (Equiv.swap 0 1)) a' ∧
      P.IsStronglyCocartesian (separateLabels 1) ρ ∧ P.IsStronglyCocartesian (mergeLabels 1) δ ∧
      a ≫ ρ = a' ≫ ρ ∧ a ≫ δ = F.mul V W ∧
      a' ≫ δ ≫ F.toFunctor.map (β_ V W).hom = s ≫ F.mul W V

end OneLabelFunctor

end SatakeTheory
