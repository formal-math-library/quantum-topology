/-
The left action that a relative Deligne–Kelly tensor product inherits from the left action
on its first factor.
-/
import Canon.Lemmas.PrTensor.BalancedExtension
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UniversalTarget

/-!
# The inherited left action

Let `M` be an `A`–`B`-bimodule category, `N` a left `B`-module category and `U : M × N → Q` a
relative Deligne–Kelly tensor product over `B`. For an object `a` of `A` the balanced functor
`(m, n) ↦ U (a ⊙ₗ m, n)` factors through `U` by a cocontinuous linear endofunctor of `Q`. These
endofunctors form a left action of `A` on `Q`, cocontinuous and linear in each variable, for
which `U` commutes with the actions in the first variable. The action itself needs the universal
property for functors to `Q` only.

* `PrTensorLemmas.leftShift`: the balanced functor `(m, n) ↦ U (a ⊙ₗ m, n)`.
* `PrTensor.IsUniversalFor.leftFunctor`: the endofunctors of `Q` that these functors induce.
* `PrTensor.IsUniversalFor.leftIso`: their values at the objects `U (m, n)`.
* `PrTensor.IsUniversalFor.leftAction`: the left action that the endofunctors form.
* `PrTensorLemmas.exists_inheritedLeftAction`: the inherited action, with its lineators.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {U : TensorCat.BalancedFunctor k B M N Q}

namespace PrTensorLemmas

omit [Preadditive M] in
/-- The inverse middle associator is natural in the middle and the right variable. -/
theorem actionHomRight_comp_middleAssocIso_inv (a : A) {m m' : M} {b b' : B} (f : m ⟶ m')
    (g : b ⟶ b') :
    (a ⊴ₗ (f ⊙ᵣₘ g)) ≫ (TensorCat.BimoduleCategory.middleAssocIso a m' b').inv =
      (TensorCat.BimoduleCategory.middleAssocIso a m b).inv ≫ ((a ⊴ₗ f) ⊙ᵣₘ g) := by
  have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) f g
  simp only [MonoidalLeftAction.id_actionHom] at h
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The balancing of the functors `(m, n) ↦ U (a ⊙ₗ m, n)` is natural and satisfies the pentagon and the
triangle law. -/
theorem leftShift_laws :
    (∀ (a : A) {m m' : M} {b b' : B} {n n' : N} (f : m ⟶ m') (g : b ⟶ b') (h : n ⟶ n'),
      (U.functor.map (a ⊴ₗ (f ⊙ᵣₘ g))).app n ≫ (U.functor.obj (a ⊙ₗ (m' ⊙ᵣ b'))).map h ≫
          (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m' b').inv).app n' ≫
            (U.balancing (a ⊙ₗ m') b' n').hom =
        ((U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv).app n ≫
            (U.balancing (a ⊙ₗ m) b n).hom) ≫
          (U.functor.map (a ⊴ₗ f)).app (b ⊙ₗ n) ≫ (U.functor.obj (a ⊙ₗ m')).map (g ⊙ₗₘ h)) ∧
    (∀ (a : A) (m : M) (b b' : B) (n : N),
      (U.functor.map (a ⊴ₗ (αᵣ m b b').hom)).app n ≫
          ((U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a (m ⊙ᵣ b) b').inv).app n ≫
            (U.balancing (a ⊙ₗ (m ⊙ᵣ b)) b' n).hom) ≫
          (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv).app (b' ⊙ₗ n) ≫
            (U.balancing (a ⊙ₗ m) b (b' ⊙ₗ n)).hom =
        ((U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m (b ⊗ b')).inv).app n ≫
            (U.balancing (a ⊙ₗ m) (b ⊗ b') n).hom) ≫
          (U.functor.obj (a ⊙ₗ m)).map (αₗ b b' n).hom) ∧
    (∀ (a : A) (m : M) (n : N),
      ((U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m (𝟙_ B)).inv).app n ≫
            (U.balancing (a ⊙ₗ m) (𝟙_ B) n).hom) ≫ (U.functor.obj (a ⊙ₗ m)).map (λₗ n).hom =
        (U.functor.map (a ⊴ₗ (ρᵣ m).hom)).app n) ∧
    ∀ {a a' : A} (f : a ⟶ a') (m : M) (b : B) (n : N),
      ((U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv).app n ≫
            (U.balancing (a ⊙ₗ m) b n).hom) ≫ (U.functor.map (f ⊵ₗ m)).app (b ⊙ₗ n) =
        (U.functor.map (f ⊵ₗ (m ⊙ᵣ b))).app n ≫
          (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a' m b).inv).app n ≫
            (U.balancing (a' ⊙ₗ m) b n).hom := by
  refine ⟨fun a {m m' b b' n n'} f g h => ?_, fun a m b b' n => ?_, fun a m n => ?_,
    fun {a a'} f m b n => ?_⟩
  · have h₁ := congrArg (fun t => (U.functor.map t).app n)
      (actionHomRight_comp_middleAssocIso_inv a f g)
    simp only [Functor.map_comp, NatTrans.comp_app] at h₁
    rw [NatTrans.naturality_assoc, reassoc_of% h₁, U.balancing_naturality]
    simp only [Category.assoc]
  · have h₁ : (a ⊴ₗ (αᵣ m b b').hom) ≫
        (TensorCat.BimoduleCategory.middleAssocIso a (m ⊙ᵣ b) b').inv ≫
          ((TensorCat.BimoduleCategory.middleAssocIso a m b).inv ⊵ᵣ b') =
        (TensorCat.BimoduleCategory.middleAssocIso a m (b ⊗ b')).inv ≫
          (αᵣ (a ⊙ₗ m) b b').hom := by
      rw [← Category.assoc, ← cancel_mono
        ((TensorCat.BimoduleCategory.middleAssocIso a m b).hom ⊵ᵣ b' ≫
          (TensorCat.BimoduleCategory.middleAssocIso a (m ⊙ᵣ b) b').hom)]
      simp only [Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]
      rw [← TensorCat.BimoduleCategory.pentagon_right, Iso.inv_hom_id, Category.comp_id,
        Iso.inv_hom_id_assoc]
    have h₂ := U.balancing_naturality (TensorCat.BimoduleCategory.middleAssocIso a m b).inv
      (𝟙 b') (𝟙 n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp] at h₂
    have h₃ := congrArg (fun t => (U.functor.map t).app n) h₁
    simp only [Functor.map_comp, NatTrans.comp_app] at h₃
    simp only [Category.assoc]
    rw [← reassoc_of% h₂, reassoc_of% h₃, U.pentagon]
  · have h₁ := congrArg (fun t => (U.functor.map t).app n)
      (TensorCat.BimoduleCategory.triangle_right (D := B) a m)
    simp only [Functor.map_comp, NatTrans.comp_app] at h₁
    rw [Category.assoc, U.triangle, ← h₁, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  · have h₁ := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 b)
    simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
      MonoidalRightAction.id_actionHomLeft] at h₁
    have h₂ : (f ⊵ₗ (m ⊙ᵣ b)) ≫ (TensorCat.BimoduleCategory.middleAssocIso a' m b).inv =
        (TensorCat.BimoduleCategory.middleAssocIso a m b).inv ≫ ((f ⊵ₗ m) ⊵ᵣ b) := by
      rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    have h₃ := congrArg (fun t => (U.functor.map t).app n) h₂
    simp only [Functor.map_comp, NatTrans.comp_app] at h₃
    have h₄ := U.balancing_naturality (f ⊵ₗ m) (𝟙 b) (𝟙 n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp] at h₄
    rw [reassoc_of% h₃, h₄, Category.assoc]

/-- The balanced functor `(m, n) ↦ U (a ⊙ₗ m, n)`, balanced by the middle associator and the
balancing of `U`. -/
@[reducible]
def leftShift (hU : IsCocontinuousBilinear k U.functor)
    (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a)) (a : A) :
    TensorCat.BalancedFunctor k B M N Q where
  functor := MonoidalLeftAction.actionLeft M a ⋙ U.functor
  isRightExactBilinear :=
    ⟨fun m => (hU.1 (a ⊙ₗ m)).isRightExactLinear,
      fun n => ((hM a).comp k (hU.2 n)).isRightExactLinear⟩
  balancing m b n :=
    (U.functor.mapIso (TensorCat.BimoduleCategory.middleAssocIso a m b).symm).app n ≪≫
      U.balancing (a ⊙ₗ m) b n
  balancing_naturality := leftShift_laws.1 a
  pentagon := leftShift_laws.2.1 a
  triangle := leftShift_laws.2.2.1 a

/-- The shifts form a family of cocontinuous balanced functors, parametrised by `A`. -/
@[reducible]
def leftShiftFamily (hU : IsCocontinuousBilinear k U.functor)
    (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a)) :
    A ⥤ (cocontinuousBalanced k B M N Q).FullSubcategory where
  obj a := ⟨leftShift hU hM a, fun m => hU.1 (a ⊙ₗ m), fun n => (hM a).comp k (hU.2 n)⟩
  map f := ObjectProperty.homMk
    { natTrans := Functor.whiskerRight ((MonoidalLeftAction.curriedAction A M).map f) U.functor
      comm := leftShift_laws.2.2.2 f }
  map_id a := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    dsimp
    rw [CategoryTheory.Functor.map_id, Functor.whiskerRight_id']
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    dsimp
    rw [Functor.map_comp, Functor.whiskerRight_comp]
    rfl

end PrTensorLemmas

namespace PrTensor.IsUniversalFor

open PrTensorLemmas

variable (hU : IsUniversalFor U Q)
  (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a))

/-- The endofunctors of `Q` by which the objects of `A` act: the functor of `a` is the one that the
balanced functor `(m, n) ↦ U (a ⊙ₗ m, n)` induces. -/
noncomputable def leftFunctor : A ⥤ Q ⥤ Q :=
  leftShiftFamily hU.isCocontinuousBilinear hM ⋙ hU.extend

/-- The endofunctor of `a` has the value `U (a ⊙ₗ m, n)` at `U (m, n)`. -/
noncomputable def leftIso (a : A) (m : M) (n : N) :
    ((hU.leftFunctor hM).obj a).obj ((U.functor.obj m).obj n) ≅ (U.functor.obj (a ⊙ₗ m)).obj n :=
  hU.extendIso ((leftShiftFamily hU.isCocontinuousBilinear hM).obj a) m n

/-- The endofunctors are cocontinuous and linear. -/
theorem isCocontinuousLinear_leftFunctor (a : A) :
    IsCocontinuousLinear k ((hU.leftFunctor hM).obj a) :=
  hU.isCocontinuousLinear_extend _

/-- The values of the endofunctors are natural in the acting object. -/
theorem leftFunctor_map_app {a a' : A} (f : a ⟶ a') (m : M) (n : N) :
    ((hU.leftFunctor hM).map f).app ((U.functor.obj m).obj n) =
      (hU.leftIso hM a m n).hom ≫ (U.functor.map (f ⊵ₗ m)).app n ≫ (hU.leftIso hM a' m n).inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_naturality _ m n)).trans (Category.assoc _ _ _)

/-- The values of the endofunctors are natural in the object of `M`. -/
theorem leftFunctor_map_fst (a : A) {m m' : M} (f : m ⟶ m') (n : N) :
    ((hU.leftFunctor hM).obj a).map ((U.functor.map f).app n) =
      (hU.leftIso hM a m n).hom ≫ (U.functor.map (a ⊴ₗ f)).app n ≫ (hU.leftIso hM a m' n).inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_naturality_left _ f n)).trans (Category.assoc _ _ _)

/-- The values of the endofunctors are natural in the object of `N`. -/
theorem leftFunctor_map_snd (a : A) (m : M) {n n' : N} (g : n ⟶ n') :
    ((hU.leftFunctor hM).obj a).map ((U.functor.obj m).map g) =
      (hU.leftIso hM a m n).hom ≫ (U.functor.obj (a ⊙ₗ m)).map g ≫ (hU.leftIso hM a m n').inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_naturality_right _ m g)).trans (Category.assoc _ _ _)

/-- The values of the endofunctors are compatible with the balancing. -/
theorem leftFunctor_map_balancing (a : A) (m : M) (b : B) (n : N) :
    ((hU.leftFunctor hM).obj a).map (U.balancing m b n).hom =
      (hU.leftIso hM a (m ⊙ᵣ b) n).hom ≫
        (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv).app n ≫
          (U.balancing (a ⊙ₗ m) b n).hom ≫ (hU.leftIso hM a m (b ⊙ₗ n)).inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_balancing _ m b n)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- There is exactly one natural isomorphism between the endofunctor of `a ⊗ a'` and that of `a'`
followed by that of `a` that comes from the associator of `M` at the objects `U (m, n)`. -/
theorem existsUnique_leftAssociator (a a' : A) :
    ∃! α : (hU.leftFunctor hM).obj (a ⊗ a') ≅
        (hU.leftFunctor hM).obj a' ⋙ (hU.leftFunctor hM).obj a,
      ∀ (m : M) (n : N), α.hom.app ((U.functor.obj m).obj n) =
        (hU.leftIso hM (a ⊗ a') m n).hom ≫ (U.functor.map (αₗ a a' m).hom).app n ≫
          (hU.leftIso hM a (a' ⊙ₗ m) n).inv ≫
            ((hU.leftFunctor hM).obj a).map (hU.leftIso hM a' m n).inv := by
  refine hU.existsUnique_natIso (hU.isCocontinuousLinear_leftFunctor hM _)
    ((hU.isCocontinuousLinear_leftFunctor hM a').comp k
      (hU.isCocontinuousLinear_leftFunctor hM a))
    (fun m n => hU.leftIso hM (a ⊗ a') m n ≪≫ (U.functor.mapIso (αₗ a a' m)).app n ≪≫
      (hU.leftIso hM a (a' ⊙ₗ m) n).symm ≪≫
        ((hU.leftFunctor hM).obj a).mapIso (hU.leftIso hM a' m n).symm)
    (fun m n n' g => ?_) (fun m m' f n => ?_) (fun m b n => ?_)
  · dsimp
    rw [leftFunctor_map_snd, leftFunctor_map_snd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, leftFunctor_map_snd,
      Iso.map_inv_hom_id_assoc]
    simp only [NatTrans.naturality_assoc]
  · dsimp
    rw [leftFunctor_map_fst, leftFunctor_map_fst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, leftFunctor_map_fst,
      Iso.map_inv_hom_id_assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp,
      show ((a ⊗ a') ⊴ₗ f) ≫ (αₗ a a' m').hom = (αₗ a a' m).hom ≫ (a ⊴ₗ (a' ⊴ₗ f)) by simp]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  · dsimp
    rw [leftFunctor_map_balancing, leftFunctor_map_balancing]
    have h₁ : (TensorCat.BimoduleCategory.middleAssocIso (a ⊗ a') m b).inv ≫
        ((αₗ a a' m).hom ⊵ᵣ b) = (αₗ a a' (m ⊙ᵣ b)).hom ≫
          (a ⊴ₗ (TensorCat.BimoduleCategory.middleAssocIso a' m b).inv) ≫
            (TensorCat.BimoduleCategory.middleAssocIso a (a' ⊙ₗ m) b).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% TensorCat.BimoduleCategory.pentagon_left a a' m b]
      simp
    have h₂ := congrArg (fun t => (U.functor.map t).app n) h₁
    simp only [Functor.map_comp, NatTrans.comp_app] at h₂
    have h₃ := U.balancing_naturality (αₗ a a' m).hom (𝟙 b) (𝟙 n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp] at h₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, leftFunctor_map_fst,
      leftFunctor_map_balancing, Iso.map_inv_hom_id_assoc]
    rw [← reassoc_of% h₃, reassoc_of% h₂]

/-- There is exactly one natural isomorphism between the endofunctor of the unit and the identity functor
that comes from the unitor of `M` at the objects `U (m, n)`. -/
theorem existsUnique_leftUnitor :
    ∃! υ : (hU.leftFunctor hM).obj (𝟙_ A) ≅ 𝟭 Q, ∀ (m : M) (n : N),
      υ.hom.app ((U.functor.obj m).obj n) =
        (hU.leftIso hM (𝟙_ A) m n).hom ≫ (U.functor.map (λₗ m).hom).app n := by
  refine hU.existsUnique_natIso (hU.isCocontinuousLinear_leftFunctor hM _)
    (isCocontinuousLinear_id k)
    (fun m n => hU.leftIso hM (𝟙_ A) m n ≪≫ (U.functor.mapIso (λₗ[A] m)).app n)
    (fun m n n' g => ?_) (fun m m' f n => ?_) (fun m b n => ?_)
  · dsimp
    rw [leftFunctor_map_snd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatTrans.naturality]
  · dsimp
    rw [leftFunctor_map_fst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality, Functor.map_comp, NatTrans.comp_app]
  · dsimp
    rw [leftFunctor_map_balancing]
    have h₁ : (TensorCat.BimoduleCategory.middleAssocIso (𝟙_ A) m b).inv ≫
        ((λₗ[A] m).hom ⊵ᵣ b) = (λₗ[A] (m ⊙ᵣ b)).hom := by
      rw [← TensorCat.BimoduleCategory.triangle_left (C := A) m b, Iso.inv_hom_id_assoc]
    have h₂ := congrArg (fun t => (U.functor.map t).app n) h₁
    simp only [Functor.map_comp, NatTrans.comp_app] at h₂
    have h₃ := U.balancing_naturality (λₗ[A] m).hom (𝟙 b) (𝟙 n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp] at h₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← h₃, reassoc_of% h₂]

/-- The value of a transformation at the image of `U (m, n)` under the endofunctor of `a`. -/
theorem app_leftFunctor_obj {G H : Q ⥤ Q} (γ : G ⟶ H) (a : A) (m : M) (n : N) :
    γ.app (((hU.leftFunctor hM).obj a).obj ((U.functor.obj m).obj n)) =
      G.map (hU.leftIso hM a m n).hom ≫ γ.app ((U.functor.obj (a ⊙ₗ m)).obj n) ≫
        H.map (hU.leftIso hM a m n).inv := by
  rw [γ.naturality_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

section Coherence

variable {hU hM} {α : ∀ a a' : A, (hU.leftFunctor hM).obj (a ⊗ a') ≅
    (hU.leftFunctor hM).obj a' ⋙ (hU.leftFunctor hM).obj a}
  (hα : ∀ (a a' : A) (m : M) (n : N), (α a a').hom.app ((U.functor.obj m).obj n) =
    (hU.leftIso hM (a ⊗ a') m n).hom ≫ (U.functor.map (αₗ a a' m).hom).app n ≫
      (hU.leftIso hM a (a' ⊙ₗ m) n).inv ≫
        ((hU.leftFunctor hM).obj a).map (hU.leftIso hM a' m n).inv)
  {υ : (hU.leftFunctor hM).obj (𝟙_ A) ≅ 𝟭 Q}
  (hυ : ∀ (m : M) (n : N), υ.hom.app ((U.functor.obj m).obj n) =
    (hU.leftIso hM (𝟙_ A) m n).hom ≫ (U.functor.map (λₗ m).hom).app n)

include hα

/-- Isomorphisms that come from the associators of `M` are natural in the acting objects. -/
theorem leftFunctor_map_tensorHom {a₁ a₂ a₃ a₄ : A} (f : a₁ ⟶ a₂) (g : a₃ ⟶ a₄) (q : Q) :
    ((hU.leftFunctor hM).map (f ⊗ₘ g)).app q ≫ (α a₂ a₄).hom.app q = (α a₁ a₃).hom.app q ≫
      ((hU.leftFunctor hM).map f).app (((hU.leftFunctor hM).obj a₃).obj q) ≫
        ((hU.leftFunctor hM).obj a₂).map (((hU.leftFunctor hM).map g).app q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_leftFunctor hM _)
    ((hU.isCocontinuousLinear_leftFunctor hM a₄).comp k
      (hU.isCocontinuousLinear_leftFunctor hM a₂))
    ((hU.leftFunctor hM).map (f ⊗ₘ g) ≫ (α a₂ a₄).hom) ((α a₁ a₃).hom ≫
      Functor.whiskerLeft ((hU.leftFunctor hM).obj a₃) ((hU.leftFunctor hM).map f) ≫
        Functor.whiskerRight ((hU.leftFunctor hM).map g) ((hU.leftFunctor hM).obj a₂))
    fun m n => ?_)
  dsimp
  rw [hα, hα, hU.app_leftFunctor_obj hM ((hU.leftFunctor hM).map f), leftFunctor_map_app,
    leftFunctor_map_app, leftFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    leftFunctor_map_fst]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp,
    show ((f ⊗ₘ g) ⊵ₗ m) ≫ (αₗ a₂ a₄ m).hom =
      (αₗ a₁ a₃ m).hom ≫ (f ⊵ₗ (a₃ ⊙ₗ m)) ≫ (a₂ ⊴ₗ (g ⊵ₗ m)) by
      rw [← MonoidalLeftAction.actionHom_def, ← MonoidalLeftAction.actionHom_id,
        ← MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionAssocIso_hom_naturality]]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- Isomorphisms that come from the associators of `M` are natural in the three variables. -/
theorem leftFunctor_associator_naturality {a₁ a₂ a₃ a₄ : A} {q q' : Q} (f : a₁ ⟶ a₂) (g : a₃ ⟶ a₄)
    (x : q ⟶ q') :
    (((hU.leftFunctor hM).map (f ⊗ₘ g)).app q ≫ ((hU.leftFunctor hM).obj (a₂ ⊗ a₄)).map x) ≫
        (α a₂ a₄).hom.app q' =
      (α a₁ a₃).hom.app q ≫ ((hU.leftFunctor hM).map f).app (((hU.leftFunctor hM).obj a₃).obj q) ≫
        ((hU.leftFunctor hM).obj a₂).map
          (((hU.leftFunctor hM).map g).app q ≫ ((hU.leftFunctor hM).obj a₄).map x) := by
  rw [Category.assoc, (α a₂ a₄).hom.naturality, ← Category.assoc, leftFunctor_map_tensorHom hα,
    Functor.map_comp, Category.assoc, Category.assoc]
  rfl

/-- Isomorphisms that come from the associators of `M` are natural in the second acting object. -/
theorem leftFunctor_map_whiskerLeft (a : A) {b b' : A} (f : b ⟶ b') (q : Q) :
    ((hU.leftFunctor hM).map (a ◁ f)).app q = (α a b).hom.app q ≫
      ((hU.leftFunctor hM).obj a).map (((hU.leftFunctor hM).map f).app q) ≫
        (α a b').inv.app q := by
  have h := leftFunctor_map_tensorHom hα (𝟙 a) f q
  rw [id_tensorHom] at h
  rw [← cancel_mono ((α a b').hom.app q), h]
  simp

/-- Isomorphisms that come from the associators of `M` are natural in the first acting object. -/
theorem leftFunctor_map_whiskerRight {a a' : A} (b : A) (f : a ⟶ a') (q : Q) :
    ((hU.leftFunctor hM).map (f ▷ b)).app q = (α a b).hom.app q ≫
      ((hU.leftFunctor hM).map f).app (((hU.leftFunctor hM).obj b).obj q) ≫
        (α a' b).inv.app q := by
  have h := leftFunctor_map_tensorHom hα f (𝟙 b) q
  rw [tensorHom_id] at h
  rw [← cancel_mono ((α a' b).hom.app q), h]
  simp

/-- Isomorphisms that come from the associators of `M` satisfy the pentagon law. -/
theorem leftFunctor_associator_pentagon (a b c : A) (q : Q) :
    ((hU.leftFunctor hM).map (α_ a b c).hom).app q ≫ (α a (b ⊗ c)).hom.app q ≫
        ((hU.leftFunctor hM).obj a).map ((α b c).hom.app q) =
      (α (a ⊗ b) c).hom.app q ≫ (α a b).hom.app (((hU.leftFunctor hM).obj c).obj q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_leftFunctor hM _)
    (((hU.isCocontinuousLinear_leftFunctor hM c).comp k
      (hU.isCocontinuousLinear_leftFunctor hM b)).comp k
        (hU.isCocontinuousLinear_leftFunctor hM a))
    ((hU.leftFunctor hM).map (α_ a b c).hom ≫ (α a (b ⊗ c)).hom ≫
      Functor.whiskerRight (α b c).hom ((hU.leftFunctor hM).obj a))
    ((α (a ⊗ b) c).hom ≫ Functor.whiskerLeft ((hU.leftFunctor hM).obj c) (α a b).hom)
    fun m n => ?_)
  dsimp
  rw [hα, hα, hU.app_leftFunctor_obj hM (α a b).hom, hα, hα, leftFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    leftFunctor_map_fst, Functor.comp_map]
  have h₁ := congrArg (fun t => (U.functor.map t).app n)
    (MonoidalLeftAction.associator_actionHom a b c m)
  simp only [Functor.map_comp, NatTrans.comp_app] at h₁
  rw [reassoc_of% h₁]

include hυ

/-- Isomorphisms that come from the associators and the unitor of `M` satisfy the left unit law. -/
theorem leftFunctor_leftUnitor (a : A) (q : Q) :
    ((hU.leftFunctor hM).map (λ_ a).hom).app q =
      (α (𝟙_ A) a).hom.app q ≫ υ.hom.app (((hU.leftFunctor hM).obj a).obj q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_leftFunctor hM _)
    (hU.isCocontinuousLinear_leftFunctor hM a) ((hU.leftFunctor hM).map (λ_ a).hom)
    ((α (𝟙_ A) a).hom ≫ Functor.whiskerLeft ((hU.leftFunctor hM).obj a) υ.hom) fun m n => ?_)
  dsimp
  rw [hα, hU.app_leftFunctor_obj hM υ.hom, hυ, leftFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Functor.id_map]
  rw [MonoidalLeftAction.leftUnitor_actionHom, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]

/-- Isomorphisms that come from the associators and the unitor of `M` satisfy the right unit law. -/
theorem leftFunctor_rightUnitor (a : A) (q : Q) :
    ((hU.leftFunctor hM).map (ρ_ a).hom).app q =
      (α a (𝟙_ A)).hom.app q ≫ ((hU.leftFunctor hM).obj a).map (υ.hom.app q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_leftFunctor hM _)
    (hU.isCocontinuousLinear_leftFunctor hM a) ((hU.leftFunctor hM).map (ρ_ a).hom)
    ((α a (𝟙_ A)).hom ≫ Functor.whiskerRight υ.hom ((hU.leftFunctor hM).obj a)) fun m n => ?_)
  dsimp
  rw [hα, hυ, leftFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    leftFunctor_map_fst]
  rw [MonoidalLeftAction.rightUnitor_actionHom, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]

end Coherence

/-- The associators of the induced action at the objects `U (m, n)`. -/
theorem leftAssociator_hom_app (a a' : A) (m : M) (n : N) :
    (hU.existsUnique_leftAssociator hM a a').choose.hom.app ((U.functor.obj m).obj n) =
      (hU.leftIso hM (a ⊗ a') m n).hom ≫ (U.functor.map (αₗ a a' m).hom).app n ≫
        (hU.leftIso hM a (a' ⊙ₗ m) n).inv ≫
          ((hU.leftFunctor hM).obj a).map (hU.leftIso hM a' m n).inv :=
  (hU.existsUnique_leftAssociator hM a a').choose_spec.1 m n

/-- The unitors of the induced action at the objects `U (m, n)`. -/
theorem leftUnitor_hom_app (m : M) (n : N) :
    (hU.existsUnique_leftUnitor hM).choose.hom.app ((U.functor.obj m).obj n) =
      (hU.leftIso hM (𝟙_ A) m n).hom ≫ (U.functor.map (λₗ m).hom).app n :=
  (hU.existsUnique_leftUnitor hM).choose_spec.1 m n

/-- The left action of `A` on `Q` that is *induced* by the one on `M`: an object `a` acts by the functor
that the balanced functor `(m, n) ↦ U (a ⊙ₗ m, n)` induces, and the associators and unitors come from
those of `M`. -/
@[reducible]
noncomputable def leftAction : MonoidalLeftAction A Q where
  actionObj a q := ((hU.leftFunctor hM).obj a).obj q
  actionHomLeft f q := ((hU.leftFunctor hM).map f).app q
  actionHomRight a _ _ g := ((hU.leftFunctor hM).obj a).map g
  actionAssocIso a a' q := (hU.existsUnique_leftAssociator hM a a').choose.app q
  actionUnitIso q := (hU.existsUnique_leftUnitor hM).choose.app q
  actionHomRight_id _ _ := by simp
  id_actionHomLeft _ _ := by simp
  actionHom_comp _ _ _ _ := by simp
  actionAssocIso_hom_naturality := leftFunctor_associator_naturality (hU.leftAssociator_hom_app hM)
  actionUnitIso_hom_naturality g :=
    ((hU.existsUnique_leftUnitor hM).choose.hom.naturality g).symm
  whiskerLeft_actionHomLeft := leftFunctor_map_whiskerLeft (hU.leftAssociator_hom_app hM)
  whiskerRight_actionHomLeft := leftFunctor_map_whiskerRight (hU.leftAssociator_hom_app hM)
  associator_actionHom := leftFunctor_associator_pentagon (hU.leftAssociator_hom_app hM)
  leftUnitor_actionHom :=
    leftFunctor_leftUnitor (hU.leftAssociator_hom_app hM) (hU.leftUnitor_hom_app hM)
  rightUnitor_actionHom :=
    leftFunctor_rightUnitor (hU.leftAssociator_hom_app hM) (hU.leftUnitor_hom_app hM)

/-- The isomorphisms `a ⊙ₗ U (m, n) ≅ U (a ⊙ₗ m, n)` for the induced action are natural in the three
variables. -/
theorem leftIso_naturality {a a' : A} {m m' : M} {n n' : N} (x : a ⟶ a') (f : m ⟶ m')
    (g : n ⟶ n') :
    letI := hU.leftAction hM
    (x ⊙ₗₘ ((U.functor.map f).app n ≫ (U.functor.obj m').map g)) ≫ (hU.leftIso hM a' m' n').hom =
      (hU.leftIso hM a m n).hom ≫ (U.functor.map (x ⊙ₗₘ f)).app n ≫
        (U.functor.obj (a' ⊙ₗ m')).map g := by
  change (((hU.leftFunctor hM).map x).app ((U.functor.obj m).obj n) ≫ ((hU.leftFunctor hM).obj a').map
      ((U.functor.map f).app n ≫ (U.functor.obj m').map g)) ≫ (hU.leftIso hM a' m' n').hom = _
  rw [Functor.map_comp, leftFunctor_map_fst, leftFunctor_map_snd, leftFunctor_map_app,
    MonoidalLeftAction.actionHom_def]
  simp

/-- For the induced action, `U` is a module functor in the first variable: the isomorphisms
`U (a ⊙ₗ m, n) ≅ a ⊙ₗ U (m, n)` are natural in the three variables, satisfy the laws of lineators and
commute with the balancing up to the middle associator of `M`. -/
theorem leftAction_laws :
    letI := hU.leftAction hM
    (∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
      (U.functor.map (f ⊵ₗ m)).app n ≫ (hU.leftIso hM a' m n).inv =
        (hU.leftIso hM a m n).inv ≫ f ⊵ₗ (U.functor.obj m).obj n) ∧
    (∀ (a : A) {m m' : M} (f : m ⟶ m') (n : N),
      (U.functor.map (a ⊴ₗ f)).app n ≫ (hU.leftIso hM a m' n).inv =
        (hU.leftIso hM a m n).inv ≫ a ⊴ₗ (U.functor.map f).app n) ∧
    (∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (U.functor.obj (a ⊙ₗ m)).map g ≫ (hU.leftIso hM a m n').inv =
        (hU.leftIso hM a m n).inv ≫ a ⊴ₗ (U.functor.obj m).map g) ∧
    (∀ (a a' : A) (m : M) (n : N),
      (hU.leftIso hM (a ⊗ a') m n).inv ≫ (αₗ a a' ((U.functor.obj m).obj n)).hom =
        (U.functor.map (αₗ a a' m).hom).app n ≫ (hU.leftIso hM a (a' ⊙ₗ m) n).inv ≫
          a ⊴ₗ (hU.leftIso hM a' m n).inv) ∧
    (∀ (m : M) (n : N),
      (hU.leftIso hM (𝟙_ A) m n).inv ≫ (λₗ[A] ((U.functor.obj m).obj n)).hom =
        (U.functor.map (λₗ[A] m).hom).app n) ∧
    ∀ (a : A) (m : M) (b : B) (n : N),
      (U.balancing (a ⊙ₗ m) b n).hom ≫ (hU.leftIso hM a m (b ⊙ₗ n)).inv =
        (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).hom).app n ≫
          (hU.leftIso hM a (m ⊙ᵣ b) n).inv ≫ a ⊴ₗ (U.balancing m b n).hom := by
  refine ⟨fun f m n => ?_, fun a _ _ f n => ?_, fun a m _ _ g => ?_, fun a a' m n => ?_,
    fun m n => ?_, fun a m b n => ?_⟩
  · exact (Iso.eq_inv_comp _).2 (hU.leftFunctor_map_app hM f m n).symm
  · exact (Iso.eq_inv_comp _).2 (hU.leftFunctor_map_fst hM a f n).symm
  · exact (Iso.eq_inv_comp _).2 (hU.leftFunctor_map_snd hM a m g).symm
  · exact (Iso.inv_comp_eq _).2 (hU.leftAssociator_hom_app hM a a' m n)
  · exact (Iso.inv_comp_eq _).2 (hU.leftUnitor_hom_app hM m n)
  · change (U.balancing (a ⊙ₗ m) b n).hom ≫ (hU.leftIso hM a m (b ⊙ₗ n)).inv =
      (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).hom).app n ≫
        (hU.leftIso hM a (m ⊙ᵣ b) n).inv ≫
          ((hU.leftFunctor hM).obj a).map (U.balancing m b n).hom
    rw [leftFunctor_map_balancing, Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]

end PrTensor.IsUniversalFor

namespace PrTensorLemmas

/-- For a relative Deligne–Kelly tensor product, the endofunctors by which the objects of `A` act depend
cocontinuously and linearly on the object. -/
theorem isCocontinuousBilinear_leftFunctor [Preadditive A] [Linear k A]
    (hU : IsRelativeDeligneKellyProduct k U) (hQ : IsUniversalFor U Q)
    (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A M)) :
    IsCocontinuousBilinear k (hQ.leftFunctor hM.1) := by
  have := hU.isLocallyPresentable
  refine ⟨hQ.isCocontinuousLinear_leftFunctor hM.1, hU.isCocontinuousLinear_flip_obj _
    (hQ.isCocontinuousLinear_leftFunctor hM.1) fun m n => ?_⟩
  exact ((hM.2 m).comp k (hQ.isCocontinuousBilinear.2 n)).of_iso
    (NatIso.ofComponents (fun a => (hQ.leftIso hM.1 a m n).symm) fun x =>
      (Iso.eq_inv_comp _).2 (hQ.leftFunctor_map_app hM.1 x m n).symm)

/-- The left action that a relative Deligne–Kelly tensor product inherits from the action on
its first factor: it is cocontinuous and linear in each variable, and the isomorphisms
`e a m n : U (a ⊙ₗ m, n) ≅ a ⊙ₗ U (m, n)` are natural in the three variables, satisfy the laws
of lineators and commute with the balancing up to the middle associator of `M`. -/
theorem exists_inheritedLeftAction [Preadditive A] [Linear k A]
    (hU : IsRelativeDeligneKellyProduct k U)
    (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A M)) :
    ∃ (_ : MonoidalLeftAction A Q) (e : ∀ (a : A) (m : M) (n : N),
        (U.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (U.functor.obj m).obj n),
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A Q) ∧
      (∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
        (U.functor.map (f ⊵ₗ m)).app n ≫ (e a' m n).hom =
          (e a m n).hom ≫ f ⊵ₗ (U.functor.obj m).obj n) ∧
      (∀ (a : A) {m m' : M} (f : m ⟶ m') (n : N),
        (U.functor.map (a ⊴ₗ f)).app n ≫ (e a m' n).hom =
          (e a m n).hom ≫ a ⊴ₗ (U.functor.map f).app n) ∧
      (∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
        (U.functor.obj (a ⊙ₗ m)).map g ≫ (e a m n').hom =
          (e a m n).hom ≫ a ⊴ₗ (U.functor.obj m).map g) ∧
      (∀ (a a' : A) (m : M) (n : N),
        (e (a ⊗ a') m n).hom ≫ (αₗ a a' ((U.functor.obj m).obj n)).hom =
          (U.functor.map (αₗ a a' m).hom).app n ≫ (e a (a' ⊙ₗ m) n).hom ≫
            a ⊴ₗ (e a' m n).hom) ∧
      (∀ (m : M) (n : N), (e (𝟙_ A) m n).hom ≫ (λₗ[A] ((U.functor.obj m).obj n)).hom =
        (U.functor.map (λₗ[A] m).hom).app n) ∧
      ∀ (a : A) (m : M) (b : B) (n : N),
        (U.balancing (a ⊙ₗ m) b n).hom ≫ (e a m (b ⊙ₗ n)).hom =
          (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).hom).app n ≫
            (e a (m ⊙ᵣ b) n).hom ≫ a ⊴ₗ (U.balancing m b n).hom := by
  have := hU.isLocallyPresentable
  have hQ : IsUniversalFor U Q := hU.isUniversalFor
  exact ⟨hQ.leftAction hM.1, fun a m n => (hQ.leftIso hM.1 a m n).symm,
    isCocontinuousBilinear_leftFunctor hU hQ hM, hQ.leftAction_laws hM.1⟩

end PrTensorLemmas
