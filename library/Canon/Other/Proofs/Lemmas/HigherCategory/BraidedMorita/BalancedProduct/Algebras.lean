import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.InternalEnd
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Preadditive.EilenbergMoore

/-!
# The balanced functor into modules over an internal endomorphism algebra

For a right `A`-module category `M` and a left `A`-module category `N` with an object `g` whose
action functor has a right adjoint `U`, each `m ⊙ᵣ U n` is an algebra for the monad of acting by
`U g`. When the lineator of `U` is invertible this is a balanced functor from `M` and `N` to
those algebras, linear and cocontinuous in each variable.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon.InternalEnd

universe w v u₁ u₂ u₃

variable {k : Type w} [CommRing k]

section Linear

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] (T : Monad C)
  [(T : C ⥤ C).Additive] [(T : C ⥤ C).Linear k]

/-- The scalar multiple of a morphism of algebras. -/
@[simps]
def smulHom {X Y : T.Algebra} (c : k) (f : X ⟶ Y) : X ⟶ Y where
  f := c • f.f
  h := by simp [Functor.map_smul]

variable (k) in
/-- The category of algebras over a linear monad is linear. -/
@[instance_reducible]
def algebraLinear : Linear k T.Algebra where
  homModule _ _ :=
    { smul := smulHom T
      one_smul := fun _ ↦ Monad.Algebra.Hom.ext (one_smul k _)
      mul_smul := fun _ _ _ ↦ Monad.Algebra.Hom.ext (mul_smul _ _ _)
      smul_zero := fun _ ↦ Monad.Algebra.Hom.ext (smul_zero _)
      smul_add := fun _ _ _ ↦ Monad.Algebra.Hom.ext (smul_add _ _ _)
      add_smul := fun _ _ _ ↦ Monad.Algebra.Hom.ext (add_smul _ _ _)
      zero_smul := fun _ ↦ Monad.Algebra.Hom.ext (zero_smul k _) }
  smul_comp _ _ _ _ _ _ := Monad.Algebra.Hom.ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Monad.Algebra.Hom.ext (Linear.comp_smul _ _ _ _ _ _)

end Linear

variable {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {g : N} {U : N ⥤ A} (adj : MonoidalLeftAction.actionRight A g ⊣ U)
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]

/-- The algebra `m ⊙ᵣ U n`. -/
abbrev pureTensor (m : M) (n : N) : (monad adj M).Algebra where
  A := m ⊙ᵣ U.obj n
  a := (αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n
  unit := action_unit adj m n
  assoc := (action_assoc adj m n).symm

/-- The map of algebras induced by a morphism in the second variable. -/
@[simps]
def pureTensorMapRight (m : M) {n n' : N} (h : n ⟶ n') :
    pureTensor adj m n ⟶ pureTensor adj m n' where
  f := m ⊴ᵣ U.map h
  h := by
    change (m ⊴ᵣ U.map h) ⊵ᵣ U.obj g ≫ (αᵣ m _ _).inv ≫ m ⊴ᵣ act adj n' =
      ((αᵣ m _ _).inv ≫ m ⊴ᵣ act adj n) ≫ m ⊴ᵣ U.map h
    have h1 : (m ⊴ᵣ U.map h) ⊵ᵣ U.obj g = (αᵣ m (U.obj n) (U.obj g)).inv ≫
        m ⊴ᵣ (U.map h ▷ U.obj g) ≫ (αᵣ m (U.obj n') (U.obj g)).hom := by simp
    rw [h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalRightAction.actionHomRight_comp,
      ← act_naturality]

/-- The map of algebras induced by a morphism in the first variable. -/
@[simps]
def pureTensorMapLeft {m m' : M} (f : m ⟶ m') (n : N) :
    pureTensor adj m n ⟶ pureTensor adj m' n where
  f := f ⊵ᵣ U.obj n
  h := by
    change (f ⊵ᵣ U.obj n) ⊵ᵣ U.obj g ≫ (αᵣ m' _ _).inv ≫ m' ⊴ᵣ act adj n =
      ((αᵣ m _ _).inv ≫ m ⊴ᵣ act adj n) ≫ f ⊵ᵣ U.obj n
    rw [Category.assoc, MonoidalRightAction.action_exchange]
    simp

/-- The bifunctor `(m, n) ↦ m ⊙ᵣ U n`. -/
@[simps]
def pureTensorFunctor : M ⥤ N ⥤ (monad adj M).Algebra where
  obj m :=
    { obj := pureTensor adj m
      map := pureTensorMapRight adj m
      map_id := fun n ↦ Monad.Algebra.Hom.ext (by simp [pureTensor])
      map_comp := fun h h' ↦ Monad.Algebra.Hom.ext (by
        change m ⊴ᵣ U.map (h ≫ h') = m ⊴ᵣ U.map h ≫ m ⊴ᵣ U.map h'
        simp) }
  map f :=
    { app := pureTensorMapLeft adj f
      naturality := fun n n' h ↦ Monad.Algebra.Hom.ext
        (MonoidalRightAction.action_exchange f (U.map h)) }
  map_id m := NatTrans.ext (funext fun n ↦ Monad.Algebra.Hom.ext (by simp [pureTensor]))
  map_comp f f' := NatTrans.ext (funext fun n ↦ Monad.Algebra.Hom.ext
    (MonoidalRightAction.comp_actionHomLeft f f' (U.obj n)))

/-- The balancing `(m ⊙ᵣ c) ⊙ᵣ U n ≅ m ⊙ᵣ U (c ⊙ₗ n)`. -/
@[simps!]
noncomputable def pureTensorBalance (m : M) (c : A) (n : N) [IsIso (tau adj c n)] :
    pureTensor adj (m ⊙ᵣ c) n ≅ pureTensor adj m (c ⊙ₗ n) :=
  Monad.Algebra.isoMk
    ((αᵣ m c (U.obj n)).symm ≪≫ @asIso _ _ _ _ (m ⊴ᵣ tau adj c n)
      (MonoidalRightAction.isIso_actionHomRight m (tau adj c n)))
    (by
      change ((αᵣ m c (U.obj n)).inv ≫ m ⊴ᵣ tau adj c n) ⊵ᵣ U.obj g ≫
          (αᵣ m _ _).inv ≫ m ⊴ᵣ act adj (c ⊙ₗ n) =
        ((αᵣ (m ⊙ᵣ c) _ _).inv ≫ (m ⊙ᵣ c) ⊴ᵣ act adj n) ≫
          (αᵣ m c (U.obj n)).inv ≫ m ⊴ᵣ tau adj c n
      have h1 : (m ⊴ᵣ tau adj c n) ⊵ᵣ U.obj g = (αᵣ m (c ⊗ U.obj n) (U.obj g)).inv ≫
          m ⊴ᵣ (tau adj c n ▷ U.obj g) ≫ (αᵣ m (U.obj (c ⊙ₗ n)) (U.obj g)).hom := by simp
      rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, h1]
      simp only [Category.assoc, MonoidalRightAction.action_actionHomRight, Iso.hom_inv_id_assoc]
      rw [← MonoidalRightAction.actionHomRight_comp, tau_act,
        MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp,
        ← cancel_epi ((αᵣ m c (U.obj n)).hom ⊵ᵣ U.obj g),
        ← cancel_epi (αᵣ m (c ⊗ U.obj n) (U.obj g)).hom]
      simp only [MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalRightAction.actionHom_associator_assoc c (U.obj n) (U.obj g) m]
      simp only [Iso.hom_inv_id_assoc])

variable (M) in
omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N] in
/-- The monad is cocontinuous and linear when the right action is. -/
lemma monad_isCocontinuousLinear
    (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a)) :
    IsCocontinuousLinear k (monad adj M : M ⥤ M) :=
  hMr (U.obj g)

variable (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
  (hMl : ∀ m, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M))
  (hU : IsCocontinuousLinear k U)
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]

attribute [local instance] algebraLinear

omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N]
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k] in
include hMr in
/-- The category of algebras has the colimits that `M` has, and forgetting preserves them. -/
lemma algebra_colimits [HasColimitsOfSize.{v, v} M] :
    HasColimitsOfSize.{v, v} (monad adj M).Algebra ∧
      PreservesColimitsOfSize.{v, v} (monad adj M).forget := by
  have := (monad_isCocontinuousLinear adj M hMr).preservesColimits
  exact ⟨hasColimits_of_hasColimits_createsColimits (monad adj M).forget, inferInstance⟩

include hMr hMl hU in
/-- The bifunctor of algebras is cocontinuous and linear in each variable. -/
lemma pureTensorFunctor_isCocontinuousBilinear :
    IsCocontinuousBilinear k (pureTensorFunctor adj (M := M)) := by
  have := (monad_isCocontinuousLinear adj M hMr).preservesColimits
  obtain ⟨_, _, _⟩ := hU
  refine ⟨fun m ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨_, _, _⟩ := hMl m
    have h : ((pureTensorFunctor adj).obj m ⋙ (monad adj M).forget) =
        U ⋙ MonoidalRightAction.actionLeft A m := rfl
    have : PreservesColimitsOfSize.{v, v} ((pureTensorFunctor adj).obj m ⋙ (monad adj M).forget) :=
      by rw [h]; infer_instance
    refine ⟨⟨fun {n n' f f'} ↦ Monad.Algebra.Hom.ext ?_⟩, ⟨fun {n n'} f c ↦
      Monad.Algebra.Hom.ext ?_⟩, preservesColimits_of_reflects_of_preserves _ (monad adj M).forget⟩
    · exact (U ⋙ MonoidalRightAction.actionLeft A m).map_add
    · exact (U ⋙ MonoidalRightAction.actionLeft A m).map_smul c f
  · obtain ⟨_, _, _⟩ := hMr (U.obj n)
    have h : ((pureTensorFunctor adj).flip.obj n ⋙ (monad adj M).forget) =
        MonoidalRightAction.actionRight M (U.obj n) := rfl
    have : PreservesColimitsOfSize.{v, v}
        ((pureTensorFunctor adj).flip.obj n ⋙ (monad adj M).forget) := by rw [h]; infer_instance
    refine ⟨⟨fun {m m' f f'} ↦ Monad.Algebra.Hom.ext ?_⟩, ⟨fun {m m'} f c ↦
      Monad.Algebra.Hom.ext ?_⟩, preservesColimits_of_reflects_of_preserves _ (monad adj M).forget⟩
    · exact (MonoidalRightAction.actionRight M (U.obj n)).map_add
    · exact (MonoidalRightAction.actionRight M (U.obj n)).map_smul c f

variable [∀ c n, IsIso (tau adj c n)]

/-- The balanced functor into the algebras of the internal endomorphism monad. -/
noncomputable def balancedPureTensor : BalancedFunctor k A M N (monad adj M).Algebra where
  toFunctor := pureTensorFunctor adj
  rightExactLinear_left m := IsCocontinuousLinear.isRightExactLinear k
    ((pureTensorFunctor_isCocontinuousBilinear adj hMr hMl hU).cocontinuousLinear_left m)
  rightExactLinear_right n := IsCocontinuousLinear.isRightExactLinear k
    ((pureTensorFunctor_isCocontinuousBilinear adj hMr hMl hU).cocontinuousLinear_right n)
  balance m c n := pureTensorBalance adj m c n
  balance_naturality_left {m m'} f c n := Monad.Algebra.Hom.ext (by
    change (f ⊵ᵣ c) ⊵ᵣ U.obj n ≫ (αᵣ m' c _).inv ≫ m' ⊴ᵣ tau adj c n =
      ((αᵣ m c _).inv ≫ m ⊴ᵣ tau adj c n) ≫ f ⊵ᵣ U.obj (c ⊙ₗ n)
    rw [Category.assoc, MonoidalRightAction.action_exchange]
    simp)
  balance_naturality_middle m {c c'} f n := Monad.Algebra.Hom.ext (by
    change (m ⊴ᵣ f) ⊵ᵣ U.obj n ≫ (αᵣ m c' _).inv ≫ m ⊴ᵣ tau adj c' n =
      ((αᵣ m c _).inv ≫ m ⊴ᵣ tau adj c n) ≫ m ⊴ᵣ U.map (f ⊵ₗ n)
    have h1 : (m ⊴ᵣ f) ⊵ᵣ U.obj n = (αᵣ m c (U.obj n)).inv ≫
        m ⊴ᵣ (f ▷ U.obj n) ≫ (αᵣ m c' (U.obj n)).hom := by simp
    rw [h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalRightAction.actionHomRight_comp,
      tau_naturality_left])
  balance_naturality_right m c {n n'} h := Monad.Algebra.Hom.ext (by
    change (m ⊙ᵣ c) ⊴ᵣ U.map h ≫ (αᵣ m c _).inv ≫ m ⊴ᵣ tau adj c n' =
      ((αᵣ m c _).inv ≫ m ⊴ᵣ tau adj c n) ≫ m ⊴ᵣ U.map (c ⊴ₗ h)
    simp only [MonoidalRightAction.action_actionHomRight, Category.assoc, Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.actionHomRight_comp, tau_naturality_right])
  pentagon m c c' n := Monad.Algebra.Hom.ext (by
    change ((αᵣ m (c ⊗ c') _).inv ≫ m ⊴ᵣ tau adj (c ⊗ c') n) ≫ m ⊴ᵣ U.map (αₗ c c' n).hom =
      (αᵣ m c c').hom ⊵ᵣ U.obj n ≫ ((αᵣ (m ⊙ᵣ c) c' _).inv ≫ (m ⊙ᵣ c) ⊴ᵣ tau adj c' n) ≫
        (αᵣ m c _).inv ≫ m ⊴ᵣ tau adj c (c' ⊙ₗ n)
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, tau_assoc]
    simp only [Category.assoc, MonoidalRightAction.action_actionHomRight, Iso.hom_inv_id_assoc,
      MonoidalRightAction.actionHomRight_comp]
    rw [← cancel_epi (αᵣ m (c ⊗ c') (U.obj n)).hom, Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.actionHom_associator_assoc c c' (U.obj n) m]
    simp only [Iso.hom_inv_id_assoc])
  triangle m n := Monad.Algebra.Hom.ext (by
    change ((αᵣ m (𝟙_ A) _).inv ≫ m ⊴ᵣ tau adj (𝟙_ A) n) ≫ m ⊴ᵣ U.map (λₗ n).hom =
      (ρᵣ m).hom ⊵ᵣ U.obj n
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, tau_unit]
    simp)

end Canon.InternalEnd
