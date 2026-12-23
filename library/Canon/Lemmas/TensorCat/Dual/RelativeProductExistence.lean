/-
Existence of the relative Deligne tensor product of finite module categories over a finite
rigid monoidal category.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeUniversal
import Canon.Lemmas.TensorCat.Finite.Injectives
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Existence of relative Deligne tensor products

Let `B` be a finite linear abelian monoidal category that is rigid, acting on finite linear
abelian categories `M` from the right and `N` from the left, by actions that are right exact
linear in each variable. Then `M` and `N` have a relative Deligne tensor product over `B`,
which is a finite linear abelian category and in which every object is a quotient of an
object `T (m, n)` (`TensorCat.exists_isRelativeDeligneProduct`).

The product is the category of modules in `M` over the algebra of internal endomorphisms of a
projective generator `q` of `N`, with `T (m, n) = m ⊙ᵣ Hom(q, n)`
(`Canon.Lemmas.TensorCat.Dual.CompositeUniversal`). This is Douglas, Schommer-Pries and
Snyder, *Dualizable tensor categories*, Theorem 3.2.17 (existence and finiteness of
`M ⊠_B N`).

* `TensorCat.FinBimodCat.exists_isRelativeDeligneProduct`: the case of two finite bimodule
  categories `M : A → B` and `N : B → C` between finite tensor categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section General

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]

/-- A projective object of an abelian category that detects zero objects is a separator. -/
theorem isSeparator_of_projective_detecting {C : Type*} [Category C] [Abelian C] (Z : C)
    [Projective Z] (hdet : ∀ X : C, (∀ g : Z ⟶ X, g = 0) → IsZero X) : IsSeparator Z :=
  (Preadditive.isSeparator_iff Z).2 fun _ _ f h =>
    FiniteModules.eq_zero_of_forall_comp_eq_zero Z hdet f h

/-- Finite module categories `M` and `N`, right and left, over a finite rigid monoidal
category `B` have a relative Deligne tensor product over `B` that is a finite linear abelian
category, generated under quotients by the objects `T (m, n)`. -/
theorem exists_isRelativeDeligneProduct [IsFiniteAbelian k B] [IsFiniteAbelian k M]
    [IsFiniteAbelian k N] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N)) :
    ∃ (P : Type (max u v)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (T : BalancedFunctor k B M N P),
      IsFiniteAbelian k P ∧ IsRelativeDeligneProduct k T ∧
        ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π := by
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  obtain ⟨r⟩ := hB
  -- a projective generator of `N` and one of `M`
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  obtain ⟨q, hqproj, hqdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := N))
    (IsFiniteAbelian.finite_simples (k := k) (C := N))
  have hq : IsSeparator q := isSeparator_of_projective_detecting q hqdet
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := M)
  obtain ⟨Z, hZproj, hZdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := M))
    (IsFiniteAbelian.finite_simples (k := k) (C := M))
  have hfinM : ∀ X Y : M, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hfinN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  -- internal Homs out of `q`; the internal Hom functor is exact
  have hih : ∀ n : N, Nonempty (InternalHom B q n) := fun n =>
    nonempty_internalHom_of_isFiniteAbelian hfinN hN q n
  let ih : ∀ n : N, InternalHom B q n := fun n => (hih n).some
  have hAL : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  have hΨa : (ihom ih).Additive := ihom_additive (k := k) ih
  have hΨl : (ihom ih).Linear k := ihom_linear ih
  have hΨ : IsRightExactLinear k (ihom ih) := ⟨hΨa, hΨl, preservesFiniteColimits_ihom ih⟩
  -- the monad `m ↦ m ⊙ᵣ Hom(q, q)` is right exact linear
  have h1 : Functor.Additive (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih q).obj).1
  have h2 : Functor.Linear k (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih q).obj).2.1
  have h3 : PreservesFiniteColimits (CompositeModel.monad M ih : M ⥤ M) :=
    (hM.1 (ih q).obj).2.2
  exact ⟨(CompositeModel.monad M ih).Algebra, inferInstance, inferInstance,
    MonadAlgebra.linear k (CompositeModel.monad M ih), CompositeModel.balancedFunctor ih hM hΨ,
    MonadAlgebra.isFiniteAbelian k (CompositeModel.monad M ih) hfinM Z hZdet,
    CompositeModel.isRelativeDeligneProduct_balancedFunctor ih hM hΨ hq,
    CompositeModel.exists_epi ih⟩

end General

/-- Two finite bimodule categories `M : A → B` and `N : B → C` between finite tensor
categories have a relative Deligne tensor product over `B` that is a finite linear abelian
category, generated under quotients by the objects `T (m, n)`. -/
theorem FinBimodCat.exists_isRelativeDeligneProduct {k : Type w} [Field k]
    {A B C : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k A B) (N : FinBimodCat k B C) :
    ∃ (P : Type (w + 1)) (_ : Category.{w} P) (_ : Preadditive P) (_ : Linear k P)
      (T : BalancedFunctor k B.carrier M.carrier N.carrier P),
      IsFiniteAbelian k P ∧ IsRelativeDeligneProduct k T ∧
        ∀ p : P, ∃ (m : M.carrier) (n : N.carrier) (π : (T.functor.obj m).obj n ⟶ p), Epi π :=
  TensorCat.exists_isRelativeDeligneProduct.{w, w, w + 1} B.rigid M.rightAction_bilinear
    N.leftAction_bilinear

end TensorCat
