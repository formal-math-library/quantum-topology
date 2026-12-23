import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor

/-!
# Composition of bimodule categories

The composite of a `C`-`D`-bimodule category `M` and a `D`-`E`-bimodule category `N` is their
relative tensor product over `D`, with the outer actions of `C` and `E` inherited from `M` and `N`.
It is recorded as a relation: a `C`-`E`-bimodule category `P` is a composite when it receives a
balanced functor that is universal and compatible with the outer actions.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v u₁ u₂ u₃ u₄ u₅ u

variable (k : Type w) [CommRing k]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  (M : Type u₄) [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  (N : Type u₅) [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]

/-- A balanced functor out of two composable bimodule categories with natural isomorphisms
`c ⊙ₗ F m n ≅ F (c ⊙ₗ m) n` and `F m n ⊙ᵣ e ≅ F m (n ⊙ᵣ e)`, coherent with the actions, with the
balancing and with each other.


-/
structure BimoduleBalancedFunctor extends BalancedFunctor k D M N P where
  /-- The comparison for the outer left action. -/
  leftIso (c : C) (m : M) (n : N) :
    c ⊙ₗ (toFunctor.obj m).obj n ≅ (toFunctor.obj (c ⊙ₗ m)).obj n
  /-- The comparison for the outer right action. -/
  rightIso (m : M) (n : N) (e : E) :
    (toFunctor.obj m).obj n ⊙ᵣ e ≅ (toFunctor.obj m).obj (n ⊙ᵣ e)
  /-- The left comparison is natural in the acting object. -/
  leftIso_naturality_left {c c' : C} (f : c ⟶ c') (m : M) (n : N) :
    f ⊵ₗ (toFunctor.obj m).obj n ≫ (leftIso c' m n).hom =
      (leftIso c m n).hom ≫ (toFunctor.map (f ⊵ₗ m)).app n
  /-- The left comparison is natural in the object of `M`. -/
  leftIso_naturality_middle (c : C) {m m' : M} (g : m ⟶ m') (n : N) :
    c ⊴ₗ (toFunctor.map g).app n ≫ (leftIso c m' n).hom =
      (leftIso c m n).hom ≫ (toFunctor.map (c ⊴ₗ g)).app n
  /-- The left comparison is natural in the object of `N`. -/
  leftIso_naturality_right (c : C) (m : M) {n n' : N} (h : n ⟶ n') :
    c ⊴ₗ (toFunctor.obj m).map h ≫ (leftIso c m n').hom =
      (leftIso c m n).hom ≫ (toFunctor.obj (c ⊙ₗ m)).map h
  /-- The right comparison is natural in the object of `M`. -/
  rightIso_naturality_left {m m' : M} (g : m ⟶ m') (n : N) (e : E) :
    (toFunctor.map g).app n ⊵ᵣ e ≫ (rightIso m' n e).hom =
      (rightIso m n e).hom ≫ (toFunctor.map g).app (n ⊙ᵣ e)
  /-- The right comparison is natural in the object of `N`. -/
  rightIso_naturality_middle (m : M) {n n' : N} (h : n ⟶ n') (e : E) :
    (toFunctor.obj m).map h ⊵ᵣ e ≫ (rightIso m n' e).hom =
      (rightIso m n e).hom ≫ (toFunctor.obj m).map (h ⊵ᵣ e)
  /-- The right comparison is natural in the acting object. -/
  rightIso_naturality_right (m : M) (n : N) {e e' : E} (f : e ⟶ e') :
    (toFunctor.obj m).obj n ⊴ᵣ f ≫ (rightIso m n e').hom =
      (rightIso m n e).hom ≫ (toFunctor.obj m).map (n ⊴ᵣ f)
  /-- Associativity of the left comparison. -/
  leftIso_assoc (c c' : C) (m : M) (n : N) :
    (leftIso (c ⊗ c') m n).hom ≫
        (toFunctor.map (MonoidalLeftAction.actionAssocIso c c' m).hom).app n =
      (MonoidalLeftAction.actionAssocIso c c' ((toFunctor.obj m).obj n)).hom ≫
        c ⊴ₗ (leftIso c' m n).hom ≫ (leftIso c (c' ⊙ₗ m) n).hom
  /-- Unitality of the left comparison. -/
  leftIso_unit (m : M) (n : N) :
    (leftIso (𝟙_ C) m n).hom ≫
        (toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app n =
      (MonoidalLeftAction.actionUnitIso ((toFunctor.obj m).obj n)).hom
  /-- Associativity of the right comparison. -/
  rightIso_assoc (m : M) (n : N) (e e' : E) :
    (rightIso m n (e ⊗ e')).hom ≫
        (toFunctor.obj m).map (MonoidalRightAction.actionAssocIso n e e').hom =
      (MonoidalRightAction.actionAssocIso ((toFunctor.obj m).obj n) e e').hom ≫
        (rightIso m n e).hom ⊵ᵣ e' ≫ (rightIso m (n ⊙ᵣ e) e').hom
  /-- Unitality of the right comparison. -/
  rightIso_unit (m : M) (n : N) :
    (rightIso m n (𝟙_ E)).hom ≫
        (toFunctor.obj m).map (MonoidalRightAction.actionUnitIso n).hom =
      (MonoidalRightAction.actionUnitIso ((toFunctor.obj m).obj n)).hom
  /-- The left comparison commutes with the balancing. -/
  leftIso_balance (c : C) (m : M) (d : D) (n : N) :
    c ⊴ₗ (balance m d n).hom ≫ (leftIso c m (d ⊙ₗ n)).hom =
      (leftIso c (m ⊙ᵣ d) n).hom ≫
        (toFunctor.map (BimoduleCategory.middle k c m d).inv).app n ≫
          (balance (c ⊙ₗ m) d n).hom
  /-- The right comparison commutes with the balancing. -/
  rightIso_balance (m : M) (d : D) (n : N) (e : E) :
    (balance m d n).hom ⊵ᵣ e ≫ (rightIso m (d ⊙ₗ n) e).hom =
      (rightIso (m ⊙ᵣ d) n e).hom ≫ (balance m d (n ⊙ᵣ e)).hom ≫
        (toFunctor.obj m).map (BimoduleCategory.middle k d n e).inv
  /-- The two comparisons commute. -/
  leftIso_rightIso (c : C) (m : M) (n : N) (e : E) :
    (leftIso c m n).hom ⊵ᵣ e ≫ (rightIso (c ⊙ₗ m) n e).hom =
      (BimoduleCategory.middle k c ((toFunctor.obj m).obj n) e).hom ≫
        c ⊴ₗ (rightIso m n e).hom ≫ (leftIso c m (n ⊙ᵣ e)).hom

/-- The `C`-`E`-bimodule category `P` is a composite of the bimodule categories `M` and `N`:
some balanced functor compatible with the outer actions exhibits it as the relative tensor
product of `M` and `N` over `D`. The outer actions of `C` and `E` are part of a composite of
1-morphisms, so this asks more of `P` than to be a relative tensor product. -/
def IsBimoduleComposite (P : Type u) [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P] : Prop :=
  ∃ B : BimoduleBalancedFunctor k C D E M N P, B.toBalancedFunctor.IsRelativeTensor

end Canon
