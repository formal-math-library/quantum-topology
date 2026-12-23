/-
A model of the relative Deligne tensor product: modules in one factor over the algebra of
internal endomorphisms of a generator of the other factor.
-/
import Canon.Lemmas.TensorCat.Dual.ActionMonad
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Dual.MonadAlgebra
import Canon.TensorCat.Balanced

/-!
# A model of the relative Deligne tensor product

Let a monoidal category `B` act on `M` from the right and on `N` from the left, and let `ih`
be a choice of internal Homs out of an object `q` of `N`, with internal Hom functor
`Ψ n = Hom(q, n)` and algebra of internal endomorphisms `S = Ψ q`.

* `TensorCat.CompositeModel.monad M ih`: the monad `m ↦ m ⊙ᵣ S` on `M`. Its algebras are the
  right `S`-modules in `M`; they are the model of the relative Deligne tensor product of `M`
  and `N` over `B`.
* `TensorCat.CompositeModel.functor ih`: the functor of two variables
  `(m, n) ↦ m ⊙ᵣ Ψ n`, with `S` acting through its right action on `Ψ n`.
* `TensorCat.CompositeModel.balancingIso ih m b n`: the isomorphism of algebras
  `(m ⊙ᵣ b) ⊙ᵣ Ψ n ≅ m ⊙ᵣ (b ⊗ Ψ n) ≅ m ⊙ᵣ Ψ (b ⊙ₗ n)`, for rigid `B`, by the associator of
  the action and the lineator of `Ψ`.
* `TensorCat.CompositeModel.balancedFunctor`: with it, the functor is a `B`-balanced functor
  that is right exact linear in each variable, when both actions are and `q` is projective.
-/

namespace TensorCat.CompositeModel

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Functor

variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B]
  {M : Type (max u v)} [Category.{v} M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

/-- The algebra structure of the object of internal endomorphisms of `q`. -/
@[reducible]
def monObj : MonObj (ih q).obj :=
  (endMon ih).mon

attribute [local instance] monObj

variable (M) in
/-- The monad `m ↦ m ⊙ᵣ S` on `M`, for the algebra `S` of internal endomorphisms of `q`. -/
abbrev monad : Monad M :=
  rightActionMonad M (ih q).obj

/-- The right action of the algebra of internal endomorphisms of `q` on `Hom(q, n)` is
unital. -/
theorem ract_unit (n : N) :
    (ih n).obj ◁ (MonObj.one : 𝟙_ B ⟶ (ih q).obj) ≫ ract ih n = (ρ_ (ih n).obj).hom :=
  InternalHom.comp_unit (ih q) (ih n)

/-- The right action of the algebra of internal endomorphisms of `q` on `Hom(q, n)` is
associative. -/
theorem ract_assoc (n : N) :
    ract ih n ▷ (ih q).obj ≫ ract ih n =
      (α_ (ih n).obj (ih q).obj (ih q).obj).hom ≫
        (ih n).obj ◁ (MonObj.mul : (ih q).obj ⊗ (ih q).obj ⟶ (ih q).obj) ≫ ract ih n :=
  InternalHom.comp_assoc (ih q) (ih q) (ih n) (ih q) (ih n) (ih n)

/-- The algebra `m ⊙ᵣ Hom(q, n)`, the value of the model functor at `(m, n)`. -/
def obj (m : M) (n : N) : (monad M ih).Algebra :=
  rightActionAlgebra m (ih n).obj (ract ih n) (ract_unit ih n) (ract_assoc ih n)

/-- The model functor `(m, n) ↦ m ⊙ᵣ Hom(q, n)` from `M × N` to the right modules in `M` over
the algebra of internal endomorphisms of `q`. -/
def functor : M ⥤ N ⥤ (monad M ih).Algebra where
  obj m :=
    { obj := fun n => obj ih m n
      map := fun {n n'} g =>
        rightActionAlgebraMapRight m (ihomMap ih g) (ract ih n) (ract_unit ih n)
          (ract_assoc ih n) (ract ih n') (ract_unit ih n') (ract_assoc ih n') (ract_ihomMap ih g)
      map_id := fun n => Monad.Algebra.Hom.ext (by
        change m ⊴ᵣ ihomMap ih (𝟙 n) = 𝟙 _
        rw [ihomMap_id, MonoidalRightAction.actionHomRight_id])
      map_comp := fun f g => Monad.Algebra.Hom.ext (by
        change m ⊴ᵣ ihomMap ih (f ≫ g) = m ⊴ᵣ ihomMap ih f ≫ m ⊴ᵣ ihomMap ih g
        rw [ihomMap_comp, MonoidalRightAction.actionHomRight_comp]) }
  map {m m'} f :=
    { app := fun n =>
        rightActionAlgebraMapLeft f (ih n).obj (ract ih n) (ract_unit ih n) (ract_assoc ih n)
      naturality := fun n n' g => Monad.Algebra.Hom.ext (by
        change m ⊴ᵣ ihomMap ih g ≫ f ⊵ᵣ (ih n').obj = f ⊵ᵣ (ih n).obj ≫ m' ⊴ᵣ ihomMap ih g
        rw [MonoidalRightAction.action_exchange]) }
  map_id m := by
    ext n
    change 𝟙 m ⊵ᵣ (ih n).obj = 𝟙 _
    rw [MonoidalRightAction.id_actionHomLeft]
  map_comp f g := by
    ext n
    change (f ≫ g) ⊵ᵣ (ih n).obj = f ⊵ᵣ (ih n).obj ≫ g ⊵ᵣ (ih n).obj
    rw [MonoidalRightAction.comp_actionHomLeft]

end Functor

section Balancing

variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [RigidCategory B]
  {M : Type (max u v)} [Category.{v} M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

attribute [local instance] monObj

/-- The lineator `b ⊗ Hom(q, n) ≅ Hom(q, b ⊙ₗ n)` of the internal Hom functor, an
isomorphism because the acting category is rigid. -/
noncomputable def tauIso (b : B) (n : N) : b ⊗ (ih n).obj ≅ (ih (b ⊙ₗ n)).obj :=
  haveI := isIso_tau ih b bᘁ n
  asIso (tau ih b n)

/-- The balancing of the model functor on underlying objects:
`(m ⊙ᵣ b) ⊙ᵣ Hom(q, n) ≅ m ⊙ᵣ (b ⊗ Hom(q, n)) ≅ m ⊙ᵣ Hom(q, b ⊙ₗ n)`. -/
noncomputable def balancingIsoAux (m : M) (b : B) (n : N) :
    (m ⊙ᵣ b) ⊙ᵣ (ih n).obj ≅ m ⊙ᵣ (ih (b ⊙ₗ n)).obj where
  hom := (αᵣ m b (ih n).obj).inv ≫ m ⊴ᵣ (tauIso ih b n).hom
  inv := m ⊴ᵣ (tauIso ih b n).inv ≫ (αᵣ m b (ih n).obj).hom
  hom_inv_id := by
    rw [Category.assoc, MonoidalRightAction.actionHomRight_hom_inv_assoc, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, MonoidalRightAction.actionHomRight_inv_hom]

/-- The balancing of the model functor: the isomorphism of algebras
`(m ⊙ᵣ b) ⊙ᵣ Hom(q, n) ≅ m ⊙ᵣ Hom(q, b ⊙ₗ n)`. -/
noncomputable def balancingIso (m : M) (b : B) (n : N) :
    ((functor ih).obj (m ⊙ᵣ b)).obj n ≅ ((functor ih).obj m).obj (b ⊙ₗ n) :=
  Monad.Algebra.isoMk (balancingIsoAux ih m b n) (by
    change ((αᵣ m b (ih n).obj).inv ≫ m ⊴ᵣ tau ih b n) ⊵ᵣ (ih q).obj ≫
        (αᵣ m (ih (b ⊙ₗ n)).obj (ih q).obj).inv ≫ m ⊴ᵣ ract ih (b ⊙ₗ n) =
      ((αᵣ (m ⊙ᵣ b) (ih n).obj (ih q).obj).inv ≫ (m ⊙ᵣ b) ⊴ᵣ ract ih n) ≫
        (αᵣ m b (ih n).obj).inv ≫ m ⊴ᵣ tau ih b n
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      actionHomRight_actionHomLeft_assoc_inv_assoc, action_actionHomRight_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
      tau_ract, reassoc_of% (actionAssocIso_inv_pentagon m b (ih n).obj (ih q).obj)]
    simp only [MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_inv_hom_assoc])

omit [RigidCategory B] in
/-- The lineator of the internal Hom functor is natural in both variables at once. -/
theorem tau_naturality {b b' : B} {n n' : N} (g : b ⟶ b') (h : n ⟶ n') :
    (g ⊗ₘ ihomMap ih h) ≫ tau ih b' n' = tau ih b n ≫ ihomMap ih (g ⊙ₗₘ h) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, tau_naturality_right,
    tau_naturality_left_assoc, ← ihomMap_comp, MonoidalLeftAction.actionHom_def]

end Balancing

section Balanced

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [RigidCategory B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {q : N} (ih : ∀ n : N, InternalHom B q n)

attribute [local instance] monObj MonadAlgebra.linear

variable [Preadditive B] [Linear k B] [Functor.Additive (monad M ih : M ⥤ M)]
  [Functor.Linear k (monad M ih : M ⥤ M)] [PreservesFiniteColimits (monad M ih : M ⥤ M)]

omit [RigidCategory B] in
/-- The model functor is right exact linear in each variable, when the action on `M` is and
the internal Hom functor is right exact linear. -/
theorem isRightExactBilinear_functor
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hΨ : IsRightExactLinear k (ihom ih)) : IsRightExactBilinear k (functor (M := M) ih) := by
  refine ⟨fun m => ?_, fun n => ?_⟩
  · have h : IsRightExactLinear k ((functor ih).obj m ⋙ (monad M ih).forget) := hΨ.comp (hM.2 m)
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨MonadAlgebra.additive_of_comp_forget _ _, MonadAlgebra.linear_of_comp_forget k _ _,
      MonadAlgebra.preservesFiniteColimits_of_comp_forget _ _⟩
  · have h : IsRightExactLinear k ((functor ih).flip.obj n ⋙ (monad M ih).forget) :=
      hM.1 (ih n).obj
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨MonadAlgebra.additive_of_comp_forget _ _, MonadAlgebra.linear_of_comp_forget k _ _,
      MonadAlgebra.preservesFiniteColimits_of_comp_forget _ _⟩

/-- The model of the relative Deligne tensor product as a balanced functor:
`(m, n) ↦ m ⊙ᵣ Hom(q, n)` from `M × N` to the right modules in `M` over the algebra of
internal endomorphisms of `q`, balanced by the lineator of the internal Hom functor. -/
noncomputable def balancedFunctor
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hΨ : IsRightExactLinear k (ihom ih)) :
    BalancedFunctor k B M N (monad M ih).Algebra where
  functor := functor ih
  isRightExactBilinear := isRightExactBilinear_functor ih hM hΨ
  balancing := balancingIso ih
  balancing_naturality {m m' c c' n n'} f g h := Monad.Algebra.Hom.ext (by
    change (f ⊙ᵣₘ g) ⊵ᵣ (ih n).obj ≫ (m' ⊙ᵣ c') ⊴ᵣ ihomMap ih h ≫
        (αᵣ m' c' (ih n').obj).inv ≫ m' ⊴ᵣ tau ih c' n' =
      ((αᵣ m c (ih n).obj).inv ≫ m ⊴ᵣ tau ih c n) ≫ f ⊵ᵣ (ih (c ⊙ₗ n)).obj ≫
        m' ⊴ᵣ ihomMap ih (g ⊙ₗₘ h)
    have h1 := MonoidalRightAction.actionAssocIso_inv_naturality f g (ihomMap ih h)
    rw [MonoidalRightAction.actionHom_def (f ⊙ᵣₘ g) (ihomMap ih h), Category.assoc] at h1
    rw [reassoc_of% h1, MonoidalRightAction.actionHom_def, Category.assoc, Category.assoc,
      ← MonoidalRightAction.actionHomRight_comp, tau_naturality,
      MonoidalRightAction.actionHomRight_comp,
      ← MonoidalRightAction.action_exchange_assoc])
  pentagon m c c' n := Monad.Algebra.Hom.ext (by
    change (αᵣ m c c').hom ⊵ᵣ (ih n).obj ≫
        ((αᵣ (m ⊙ᵣ c) c' (ih n).obj).inv ≫ (m ⊙ᵣ c) ⊴ᵣ tau ih c' n) ≫
          (αᵣ m c (ih (c' ⊙ₗ n)).obj).inv ≫ m ⊴ᵣ tau ih c (c' ⊙ₗ n) =
      ((αᵣ m (c ⊗ c') (ih n).obj).inv ≫ m ⊴ᵣ tau ih (c ⊗ c') n) ≫
        m ⊴ᵣ ihomMap ih (αₗ c c' n).hom
    rw [Category.assoc, action_actionHomRight_assoc_inv_assoc,
      reassoc_of% (actionAssocIso_hom_actionHomLeft_comp_inv m c c' (ih n).obj),
      Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
      ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
      tau_associativity])
  triangle m n := Monad.Algebra.Hom.ext (by
    change ((αᵣ m (𝟙_ B) (ih n).obj).inv ≫ m ⊴ᵣ tau ih (𝟙_ B) n) ≫
        m ⊴ᵣ ihomMap ih (λₗ n).hom = (ρᵣ m).hom ⊵ᵣ (ih n).obj
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, ← tau_unitality,
      MonoidalRightAction.actionHom_leftUnitor, Iso.inv_hom_id_assoc])

end Balanced

end TensorCat.CompositeModel
