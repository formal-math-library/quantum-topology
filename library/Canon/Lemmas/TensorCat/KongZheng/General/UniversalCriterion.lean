/-
A criterion for a balanced functor of finite module categories to be universal.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHom
import Canon.Lemmas.TensorCat.KongZheng.General.ProjectiveGenerator
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Recognising a relative Deligne tensor product at projective generators

Let `M` and `N` be finite module categories over a finite rigid category, with projective objects
`m₀` and `n₀` that detect zero objects. A balanced functor `T : M × N → P` into a finite category is
a relative Deligne tensor product as soon as `T (m₀, n₀)` is projective and detects zero objects and
its endomorphisms are the morphisms `m₀ ⟶ m₀ ⊙ᵣ [n₀, n₀]`.

* `TensorCat.isRelativeDeligneProduct_of_projective_generators`: the criterion.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (max u v)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- **A criterion for universality.** Let `m₀` and `n₀` be projective generators of finite module
categories over a finite rigid category, and let `T : M × N → P` be balanced, `P` finite. If
`T (m₀, n₀)` is a projective generator whose endomorphisms are `Hom (m₀, m₀ ⊙ᵣ [n₀, n₀])`, then `T`
is a relative Deligne tensor product. -/
theorem isRelativeDeligneProduct_of_projective_generators [IsFiniteAbelian k B]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] [IsFiniteAbelian k P]
    (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    (T : BalancedFunctor k B M N P) {m₀ : M} (hm : Projective m₀)
    (hm' : ∀ m : M, (∀ g : m₀ ⟶ m, g = 0) → IsZero m) {n₀ : N} (hn : Projective n₀)
    (hn' : ∀ n : N, (∀ g : n₀ ⟶ n, g = 0) → IsZero n)
    (hp : Projective ((T.functor.obj m₀).obj n₀))
    (hp' : ∀ p : P, (∀ g : (T.functor.obj m₀).obj n₀ ⟶ p, g = 0) → IsZero p)
    (h : InternalHom B n₀ n₀) (hom : Function.Bijective (T.homMap (m := m₀) (m' := m₀) h)) :
    IsRelativeDeligneProduct k T := by
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  obtain ⟨aP, haP⟩ := IsLocallyFinite.abelian (k := k) (C := P)
  subst haP
  obtain ⟨r⟩ := hB
  have hfinM : ∀ X Y : M, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hfinN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  -- the model of the product at `n₀`
  have hih : ∀ l : N, Nonempty (InternalHom B n₀ l) := fun l =>
    nonempty_internalHom_of_isFiniteAbelian hfinN hN _ l
  let ih : ∀ l : N, InternalHom B n₀ l := fun l => (hih l).some
  have hAL : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  have hΨa : (ihom ih).Additive := ihom_additive (k := k) ih
  have hΨl : (ihom ih).Linear k := ihom_linear ih
  have hΨ : IsRightExactLinear k (ihom ih) := ⟨hΨa, hΨl, preservesFiniteColimits_ihom ih⟩
  have h1 : Functor.Additive (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih _).obj).1
  have h2 : Functor.Linear k (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih _).obj).2.1
  have h3 : PreservesFiniteColimits (CompositeModel.monad M ih : M ⥤ M) :=
    (hM.1 (ih _).obj).2.2
  let iL := MonadAlgebra.linear k (CompositeModel.monad M ih)
  let T₀ := CompositeModel.balancedFunctor (M := M) ih hM hΨ
  have hT₀ : IsRelativeDeligneProduct k T₀ :=
    CompositeModel.isRelativeDeligneProduct_balancedFunctor ih hM hΨ
      (isSeparator_of_projective_detecting n₀ hn')
  let aL := MonadAlgebra.abelian (CompositeModel.monad M ih)
  -- the functor from the model to `P`
  have := hT₀.isEquivalence P
  let G₀ := (T₀.postcompFunctor P).objPreimage T
  let φ : T₀.postcomp G₀.obj G₀.property ≅ T := (T₀.postcompFunctor P).objObjPreimageIso T
  let G : (CompositeModel.monad M ih).Algebra ⥤ P := G₀.obj
  have : G.Additive := G₀.property.1
  have : PreservesFiniteColimits G := G₀.property.2.2
  let a : G.obj ((T₀.functor.obj m₀).obj n₀) ≅ (T.functor.obj m₀).obj n₀ :=
    ((BalancedFunctor.functorIso φ).app m₀).app n₀
  let b : (T₀.functor.obj m₀).obj n₀ ≅ (CompositeModel.monad M ih).free.obj m₀ :=
    CompositeModel.freeIso ih m₀
  have : Projective ((T₀.functor.obj m₀).obj n₀) :=
    Projective.of_iso b.symm (MonadAlgebra.projective_free _ m₀)
  have : Projective (G.obj ((T₀.functor.obj m₀).obj n₀)) := Projective.of_iso a.symm hp
  have hbij : Function.Bijective (G.map :
      ((T₀.functor.obj m₀).obj n₀ ⟶ (T₀.functor.obj m₀).obj n₀) → _) := by
    have he : (Iso.homCongr a a ∘ G.map) ∘ T₀.homMap (ih n₀) =
        T.homMap (m := m₀) (m' := m₀) (ih n₀) := by
      funext x
      change a.inv ≫ G.map (T₀.homMap (ih n₀) x) ≫ a.hom = T.homMap (ih n₀) x
      rw [Iso.inv_comp_eq]
      exact T₀.map_homMap φ (ih n₀) x
    refine ((Iso.homCongr a a).comp_bijective _).1 ((Function.Bijective.of_comp_iff _
      (CompositeModel.bijective_homMap_balancedFunctor ih hM hΨ m₀ m₀ n₀)).1 ?_)
    rw [he]
    exact T.bijective_homMap_of_retract (𝟙 n₀) (𝟙 n₀) (Category.comp_id _) (ih n₀) h hom
  have : G.IsEquivalence := isEquivalence_of_projective_generator G k
    (fun X Y => have := hfinM X.A Y.A; MonadAlgebra.finite_hom k _ X Y)
    (IsLocallyFinite.finite_hom (k := k))
    (fun X hX => MonadAlgebra.isZero_of_forall_free_eq_zero _ m₀ hm' X fun g => by
      rw [← cancel_epi b.hom, hX (b.hom ≫ g), comp_zero])
    (fun X hX => hp' X fun g => by rw [← cancel_epi a.hom, hX (a.hom ≫ g), comp_zero]) hbij
  exact (hT₀.postcomp_of_isEquivalence G G₀.property).of_iso φ

end TensorCat
