/-
Projective objects of a relative Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.TensorCat.RelativeDeligne.Sanity

/-!
# Projective objects of a relative Deligne tensor product

* `TensorCat.IsRelativeDeligneProduct.projective_obj`: the objects `T (m, n)` with `m` projective
  and `n` a projective generator are projective.
* `TensorCat.preservesFiniteLimits_comp_of_projective`: an exact functor with projective values
  stays exact after any additive functor.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- An exact functor with projective values, followed by an additive functor, is exact. -/
theorem preservesFiniteLimits_comp_of_projective {B V W : Type*} [Category* B] [Abelian B]
    [Category* V] [Abelian V] [Category* W] [Abelian W] (F : B ⥤ V) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (hF : ∀ b, Projective (F.obj b))
    (G : V ⥤ W) [G.Additive] : PreservesFiniteLimits (F ⋙ G) := by
  refine ((F ⋙ G).preservesFiniteLimits_tfae.out 0 3).1 fun S hS => ?_
  have : Projective (S.map F).X₃ := hF S.X₃
  have h : ((S.map F).map G).ShortExact :=
    ((hS.map_of_exact F).splittingOfProjective.map G).shortExact
  exact ⟨h.exact, h.mono_f⟩

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (max u v)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- In a relative Deligne tensor product the objects `T (m, n)` with `m` projective and `n` a
projective generator are projective. -/
theorem IsRelativeDeligneProduct.projective_obj [IsFiniteAbelian k B]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) {m : M} (hm : Projective m)
    {n₀ : N} (hn : Projective n₀) (hn' : ∀ n : N, (∀ g : n₀ ⟶ n, g = 0) → IsZero n) :
    Projective ((T.functor.obj m).obj n₀) := by
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  obtain ⟨r⟩ := hB
  have hfinN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  let ih : ∀ l : N, InternalHom B n₀ l := fun l =>
    (nonempty_internalHom_of_isFiniteAbelian hfinN hN _ l).some
  have hAL : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  have hΨa : (ihom ih).Additive := ihom_additive (k := k) ih
  have hΨl : (ihom ih).Linear k := ihom_linear ih
  have hΨ : IsRightExactLinear k (ihom ih) := ⟨hΨa, hΨl, preservesFiniteColimits_ihom ih⟩
  have h1 : Functor.Additive (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih _).obj).1
  have h2 : Functor.Linear k (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih _).obj).2.1
  have h3 : PreservesFiniteColimits (CompositeModel.monad M ih : M ⥤ M) :=
    (hM.1 (ih _).obj).2.2
  let iL := MonadAlgebra.linear k (CompositeModel.monad M ih)
  have hT₀ := CompositeModel.isRelativeDeligneProduct_balancedFunctor (M := M) ih hM hΨ
    (isSeparator_of_projective_detecting n₀ hn')
  obtain ⟨e, he, ⟨φ⟩⟩ := hT₀.exists_equivalence hT
  let a : e.functor.obj ((CompositeModel.monad M ih).free.obj m) ≅ (T.functor.obj m).obj n₀ :=
    e.functor.mapIso (CompositeModel.freeIso ih m).symm ≪≫
      ((BalancedFunctor.functorIso φ).app m).app n₀
  have := MonadAlgebra.projective_free (CompositeModel.monad M ih) m
  exact Projective.of_iso a ((e.map_projective_iff _).2 this)

end TensorCat
