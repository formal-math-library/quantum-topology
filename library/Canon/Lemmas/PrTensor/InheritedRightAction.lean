/-
The right action that a relative Deligne–Kelly tensor product inherits from the right action
on its second factor.
-/
import Canon.Lemmas.PrTensor.BalancedExtension
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UniversalTarget

/-!
# The inherited right action

Let `M` be a right `B`-module category, `N` a `B`–`C`-bimodule category and `U : M × N → Q` a
relative Deligne–Kelly tensor product over `B`. For an object `c` of `C` the balanced functor
`(m, n) ↦ U (m, n ⊙ᵣ c)` factors through `U` by a cocontinuous linear endofunctor of `Q`. These
endofunctors form a right action of `C` on `Q`, cocontinuous and linear in each variable, for
which `U` commutes with the actions in the second variable. The action itself needs the universal
property for functors to `Q` only.

* `PrTensorLemmas.rightShift`: the balanced functor `(m, n) ↦ U (m, n ⊙ᵣ c)`.
* `PrTensor.IsUniversalFor.rightFunctor`: the endofunctors of `Q` that these functors induce.
* `PrTensor.IsUniversalFor.rightIso`: their values at the objects `U (m, n)`.
* `PrTensor.IsUniversalFor.rightAction`: the right action that the endofunctors form.
* `PrTensorLemmas.exists_inheritedRightAction`: the inherited action, with its lineators.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {U : TensorCat.BalancedFunctor k B M N Q}

namespace PrTensorLemmas

omit [Preadditive N] in
/-- The inverse middle associator is natural in the left and the middle variable. -/
theorem actionHom_actionHomLeft_comp_middleAssocIso_inv {b b' : B} {n n' : N} (g : b ⟶ b')
    (h : n ⟶ n') (c : C) :
    (g ⊙ₗₘ (h ⊵ᵣ c)) ≫ (TensorCat.BimoduleCategory.middleAssocIso b' n' c).inv =
      (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫ ((g ⊙ₗₘ h) ⊵ᵣ c) := by
  have e := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality g h (𝟙 c)
  simp only [MonoidalRightAction.actionHom_id] at e
  rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]

/-- The balancing of the functors `(m, n) ↦ U (m, n ⊙ᵣ c)` is natural and satisfies the pentagon and the
triangle law. -/
theorem rightShift_laws :
    (∀ (c : C) {m m' : M} {b b' : B} {n n' : N} (f : m ⟶ m') (g : b ⟶ b') (h : n ⟶ n'),
      (U.functor.map (f ⊙ᵣₘ g)).app (n ⊙ᵣ c) ≫ (U.functor.obj (m' ⊙ᵣ b')).map (h ⊵ᵣ c) ≫
          (U.balancing m' b' (n' ⊙ᵣ c)).hom ≫
            (U.functor.obj m').map (TensorCat.BimoduleCategory.middleAssocIso b' n' c).inv =
        ((U.balancing m b (n ⊙ᵣ c)).hom ≫
            (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv) ≫
          (U.functor.map f).app ((b ⊙ₗ n) ⊙ᵣ c) ≫
            (U.functor.obj m').map ((g ⊙ₗₘ h) ⊵ᵣ c)) ∧
    (∀ (c : C) (m : M) (b b' : B) (n : N),
      (U.functor.map (αᵣ m b b').hom).app (n ⊙ᵣ c) ≫
          ((U.balancing (m ⊙ᵣ b) b' (n ⊙ᵣ c)).hom ≫
            (U.functor.obj (m ⊙ᵣ b)).map
              (TensorCat.BimoduleCategory.middleAssocIso b' n c).inv) ≫
          (U.balancing m b ((b' ⊙ₗ n) ⊙ᵣ c)).hom ≫
            (U.functor.obj m).map
              (TensorCat.BimoduleCategory.middleAssocIso b (b' ⊙ₗ n) c).inv =
        ((U.balancing m (b ⊗ b') (n ⊙ᵣ c)).hom ≫
            (U.functor.obj m).map
              (TensorCat.BimoduleCategory.middleAssocIso (b ⊗ b') n c).inv) ≫
          (U.functor.obj m).map ((αₗ b b' n).hom ⊵ᵣ c)) ∧
    (∀ (c : C) (m : M) (n : N),
      ((U.balancing m (𝟙_ B) (n ⊙ᵣ c)).hom ≫
            (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso (𝟙_ B) n c).inv) ≫
          (U.functor.obj m).map ((λₗ n).hom ⊵ᵣ c) = (U.functor.map (ρᵣ m).hom).app (n ⊙ᵣ c)) ∧
    ∀ {c c' : C} (f : c ⟶ c') (m : M) (b : B) (n : N),
      ((U.balancing m b (n ⊙ᵣ c)).hom ≫
            (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv) ≫
          (U.functor.obj m).map ((b ⊙ₗ n) ⊴ᵣ f) =
        (U.functor.obj (m ⊙ᵣ b)).map (n ⊴ᵣ f) ≫ (U.balancing m b (n ⊙ᵣ c')).hom ≫
          (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c').inv := by
  refine ⟨fun c {m m' b b' n n'} f g h => ?_, fun c m b b' n => ?_, fun c m n => ?_,
    fun {c c'} f m b n => ?_⟩
  · have h₁ := congrArg (fun t => (U.functor.obj m').map t)
      (actionHom_actionHomLeft_comp_middleAssocIso_inv g h c)
    simp only [Functor.map_comp] at h₁
    simp only [Category.assoc]
    rw [reassoc_of% U.balancing_naturality f g (h ⊵ᵣ c), h₁]
    simp only [NatTrans.naturality_assoc]
  · have h₁ : (TensorCat.BimoduleCategory.middleAssocIso (b ⊗ b') n c).inv ≫
        ((αₗ b b' n).hom ⊵ᵣ c) = (αₗ b b' (n ⊙ᵣ c)).hom ≫
          (b ⊴ₗ (TensorCat.BimoduleCategory.middleAssocIso b' n c).inv) ≫
            (TensorCat.BimoduleCategory.middleAssocIso b (b' ⊙ₗ n) c).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% TensorCat.BimoduleCategory.pentagon_left b b' n c]
      simp
    have h₂ := U.balancing_naturality (𝟙 m) (𝟙 b)
      (TensorCat.BimoduleCategory.middleAssocIso b' n c).inv
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h₂
    simp only [Category.assoc]
    rw [reassoc_of% h₂, reassoc_of% U.pentagon m b b' (n ⊙ᵣ c), ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← h₁]
  · rw [Category.assoc, ← Functor.map_comp,
      ← TensorCat.BimoduleCategory.triangle_left (C := B) n c, Iso.inv_hom_id_assoc, U.triangle]
  · have h₁ := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 b) (𝟙 n) f
    simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
      MonoidalRightAction.id_actionHom, MonoidalLeftAction.id_actionHom] at h₁
    have h₂ : (b ⊴ₗ (n ⊴ᵣ f)) ≫ (TensorCat.BimoduleCategory.middleAssocIso b n c').inv =
        (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫ ((b ⊙ₗ n) ⊴ᵣ f) := by
      rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    have h₃ := U.balancing_naturality (𝟙 m) (𝟙 b) (n ⊴ᵣ f)
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h₃
    rw [reassoc_of% h₃, Category.assoc, ← Functor.map_comp, ← h₂, Functor.map_comp]

/-- The balanced functor `(m, n) ↦ U (m, n ⊙ᵣ c)`, balanced by the balancing of `U` and the
middle associator. -/
@[reducible]
def rightShift (hU : IsCocontinuousBilinear k U.functor)
    (hN : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight N c)) (c : C) :
    TensorCat.BalancedFunctor k B M N Q where
  functor := U.functor ⋙ (Functor.whiskeringLeft N N Q).obj (MonoidalRightAction.actionRight N c)
  isRightExactBilinear :=
    ⟨fun m => ((hN c).comp k (hU.1 m)).isRightExactLinear,
      fun n => (hU.2 (n ⊙ᵣ c)).isRightExactLinear⟩
  balancing m b n := U.balancing m b (n ⊙ᵣ c) ≪≫
    (U.functor.obj m).mapIso (TensorCat.BimoduleCategory.middleAssocIso b n c).symm
  balancing_naturality := rightShift_laws.1 c
  pentagon := rightShift_laws.2.1 c
  triangle := rightShift_laws.2.2.1 c

/-- The shifts form a family of cocontinuous balanced functors, parametrised by `C`. -/
@[reducible]
def rightShiftFamily (hU : IsCocontinuousBilinear k U.functor)
    (hN : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight N c)) :
    C ⥤ (cocontinuousBalanced k B M N Q).FullSubcategory where
  obj c := ⟨rightShift hU hN c, fun m => (hN c).comp k (hU.1 m), fun n => hU.2 (n ⊙ᵣ c)⟩
  map f := ObjectProperty.homMk
    { natTrans := Functor.whiskerLeft U.functor ((Functor.whiskeringLeft N N Q).map
        ((MonoidalRightAction.curriedAction C N).map f))
      comm := rightShift_laws.2.2.2 f }
  map_id c := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    change (U.functor.obj m).map (n ⊴ᵣ 𝟙 c) = 𝟙 _
    rw [MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    change (U.functor.obj m).map (n ⊴ᵣ (f ≫ g)) =
      (U.functor.obj m).map (n ⊴ᵣ f) ≫ (U.functor.obj m).map (n ⊴ᵣ g)
    rw [MonoidalRightAction.actionHomRight_comp, Functor.map_comp]

end PrTensorLemmas

namespace PrTensor.IsUniversalFor

open PrTensorLemmas

variable (hU : IsUniversalFor U Q)
  (hN : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight N c))

/-- The endofunctors of `Q` by which the objects of `C` act: the functor of `c` is the one that the
balanced functor `(m, n) ↦ U (m, n ⊙ᵣ c)` induces. -/
noncomputable def rightFunctor : C ⥤ Q ⥤ Q :=
  rightShiftFamily hU.isCocontinuousBilinear hN ⋙ hU.extend

/-- The endofunctor of `c` has the value `U (m, n ⊙ᵣ c)` at `U (m, n)`. -/
noncomputable def rightIso (c : C) (m : M) (n : N) :
    ((hU.rightFunctor hN).obj c).obj ((U.functor.obj m).obj n) ≅ (U.functor.obj m).obj (n ⊙ᵣ c) :=
  hU.extendIso ((rightShiftFamily hU.isCocontinuousBilinear hN).obj c) m n

/-- The endofunctors are cocontinuous and linear. -/
theorem isCocontinuousLinear_rightFunctor (c : C) :
    IsCocontinuousLinear k ((hU.rightFunctor hN).obj c) :=
  hU.isCocontinuousLinear_extend _

/-- The values of the endofunctors are natural in the acting object. -/
theorem rightFunctor_map_app {c c' : C} (f : c ⟶ c') (m : M) (n : N) :
    ((hU.rightFunctor hN).map f).app ((U.functor.obj m).obj n) =
      (hU.rightIso hN c m n).hom ≫ (U.functor.obj m).map (n ⊴ᵣ f) ≫ (hU.rightIso hN c' m n).inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_naturality _ m n)).trans (Category.assoc _ _ _)

/-- The values of the endofunctors are natural in the object of `M`. -/
theorem rightFunctor_map_fst (c : C) {m m' : M} (f : m ⟶ m') (n : N) :
    ((hU.rightFunctor hN).obj c).map ((U.functor.map f).app n) =
      (hU.rightIso hN c m n).hom ≫ (U.functor.map f).app (n ⊙ᵣ c) ≫ (hU.rightIso hN c m' n).inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_naturality_left _ f n)).trans (Category.assoc _ _ _)

/-- The values of the endofunctors are natural in the object of `N`. -/
theorem rightFunctor_map_snd (c : C) (m : M) {n n' : N} (g : n ⟶ n') :
    ((hU.rightFunctor hN).obj c).map ((U.functor.obj m).map g) =
      (hU.rightIso hN c m n).hom ≫ (U.functor.obj m).map (g ⊵ᵣ c) ≫ (hU.rightIso hN c m n').inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_naturality_right _ m g)).trans (Category.assoc _ _ _)

/-- The values of the endofunctors are compatible with the balancing. -/
theorem rightFunctor_map_balancing (c : C) (m : M) (b : B) (n : N) :
    ((hU.rightFunctor hN).obj c).map (U.balancing m b n).hom =
      (hU.rightIso hN c (m ⊙ᵣ b) n).hom ≫ (U.balancing m b (n ⊙ᵣ c)).hom ≫
        (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫
          (hU.rightIso hN c m (b ⊙ₗ n)).inv :=
  ((Iso.eq_comp_inv _).2 (hU.extendIso_balancing _ m b n)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- There is exactly one natural isomorphism between the endofunctor of `c ⊗ c'` and that of `c`
followed by that of `c'` that comes from the associator of `N` at the objects `U (m, n)`. -/
theorem existsUnique_rightAssociator (c c' : C) :
    ∃! α : (hU.rightFunctor hN).obj (c ⊗ c') ≅
        (hU.rightFunctor hN).obj c ⋙ (hU.rightFunctor hN).obj c',
      ∀ (m : M) (n : N), α.hom.app ((U.functor.obj m).obj n) =
        (hU.rightIso hN (c ⊗ c') m n).hom ≫ (U.functor.obj m).map (αᵣ n c c').hom ≫
          (hU.rightIso hN c' m (n ⊙ᵣ c)).inv ≫
            ((hU.rightFunctor hN).obj c').map (hU.rightIso hN c m n).inv := by
  refine hU.existsUnique_natIso (hU.isCocontinuousLinear_rightFunctor hN _)
    ((hU.isCocontinuousLinear_rightFunctor hN c).comp k
      (hU.isCocontinuousLinear_rightFunctor hN c'))
    (fun m n => hU.rightIso hN (c ⊗ c') m n ≪≫ (U.functor.obj m).mapIso (αᵣ n c c') ≪≫
      (hU.rightIso hN c' m (n ⊙ᵣ c)).symm ≪≫
        ((hU.rightFunctor hN).obj c').mapIso (hU.rightIso hN c m n).symm)
    (fun m n n' g => ?_) (fun m m' f n => ?_) (fun m b n => ?_)
  · dsimp
    rw [rightFunctor_map_snd, rightFunctor_map_snd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, rightFunctor_map_snd,
      Iso.map_inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc,
      show (g ⊵ᵣ (c ⊗ c')) ≫ (αᵣ n' c c').hom = (αᵣ n c c').hom ≫ ((g ⊵ᵣ c) ⊵ᵣ c') by simp]
    simp only [Functor.map_comp, Category.assoc]
  · dsimp
    rw [rightFunctor_map_fst, rightFunctor_map_fst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, rightFunctor_map_fst,
      Iso.map_inv_hom_id_assoc]
    simp only [← NatTrans.naturality_assoc]
  · dsimp
    rw [rightFunctor_map_balancing, rightFunctor_map_balancing]
    have h₁ : (TensorCat.BimoduleCategory.middleAssocIso b n (c ⊗ c')).inv ≫
        (αᵣ (b ⊙ₗ n) c c').hom = (b ⊴ₗ (αᵣ n c c').hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso b (n ⊙ᵣ c) c').inv ≫
            ((TensorCat.BimoduleCategory.middleAssocIso b n c).inv ⊵ᵣ c') := by
      rw [Iso.inv_comp_eq, reassoc_of% TensorCat.BimoduleCategory.pentagon_right b n c c']
      simp
    have h₂ := congrArg (fun t => (U.functor.obj m).map t) h₁
    simp only [Functor.map_comp] at h₂
    have h₃ := U.balancing_naturality (𝟙 m) (𝟙 b) (αᵣ n c c').hom
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, rightFunctor_map_snd,
      rightFunctor_map_balancing, Iso.map_inv_hom_id_assoc]
    rw [reassoc_of% h₃, reassoc_of% h₂]

/-- There is exactly one natural isomorphism between the endofunctor of the unit and the identity functor
that comes from the unitor of `N` at the objects `U (m, n)`. -/
theorem existsUnique_rightUnitor :
    ∃! υ : (hU.rightFunctor hN).obj (𝟙_ C) ≅ 𝟭 Q, ∀ (m : M) (n : N),
      υ.hom.app ((U.functor.obj m).obj n) =
        (hU.rightIso hN (𝟙_ C) m n).hom ≫ (U.functor.obj m).map (ρᵣ n).hom := by
  refine hU.existsUnique_natIso (hU.isCocontinuousLinear_rightFunctor hN _)
    (isCocontinuousLinear_id k)
    (fun m n => hU.rightIso hN (𝟙_ C) m n ≪≫ (U.functor.obj m).mapIso (ρᵣ[C] n))
    (fun m n n' g => ?_) (fun m m' f n => ?_) (fun m b n => ?_)
  · dsimp
    rw [rightFunctor_map_snd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, ← MonoidalRightAction.actionUnitIso_hom_naturality,
      Functor.map_comp]
  · dsimp
    rw [rightFunctor_map_fst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatTrans.naturality]
  · dsimp
    rw [rightFunctor_map_balancing]
    have h₁ : (TensorCat.BimoduleCategory.middleAssocIso b n (𝟙_ C)).inv ≫
        (ρᵣ[C] (b ⊙ₗ n)).hom = b ⊴ₗ (ρᵣ[C] n).hom := by
      rw [← TensorCat.BimoduleCategory.triangle_right (D := C) b n, Iso.inv_hom_id_assoc]
    have h₃ := U.balancing_naturality (𝟙 m) (𝟙 b) (ρᵣ[C] n).hom
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h₃, ← Functor.map_comp, h₁]

/-- The value of a transformation at the image of `U (m, n)` under the endofunctor of `c`. -/
theorem app_rightFunctor_obj {G H : Q ⥤ Q} (γ : G ⟶ H) (c : C) (m : M) (n : N) :
    γ.app (((hU.rightFunctor hN).obj c).obj ((U.functor.obj m).obj n)) =
      G.map (hU.rightIso hN c m n).hom ≫ γ.app ((U.functor.obj m).obj (n ⊙ᵣ c)) ≫
        H.map (hU.rightIso hN c m n).inv := by
  rw [γ.naturality_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

section Coherence

variable {hU hN} {α : ∀ c c' : C, (hU.rightFunctor hN).obj (c ⊗ c') ≅
    (hU.rightFunctor hN).obj c ⋙ (hU.rightFunctor hN).obj c'}
  (hα : ∀ (c c' : C) (m : M) (n : N), (α c c').hom.app ((U.functor.obj m).obj n) =
    (hU.rightIso hN (c ⊗ c') m n).hom ≫ (U.functor.obj m).map (αᵣ n c c').hom ≫
      (hU.rightIso hN c' m (n ⊙ᵣ c)).inv ≫
        ((hU.rightFunctor hN).obj c').map (hU.rightIso hN c m n).inv)
  {υ : (hU.rightFunctor hN).obj (𝟙_ C) ≅ 𝟭 Q}
  (hυ : ∀ (m : M) (n : N), υ.hom.app ((U.functor.obj m).obj n) =
    (hU.rightIso hN (𝟙_ C) m n).hom ≫ (U.functor.obj m).map (ρᵣ n).hom)

include hα

/-- Isomorphisms that come from the associators of `N` are natural in the acting objects. -/
theorem rightFunctor_map_tensorHom {c₁ c₂ c₃ c₄ : C} (f : c₁ ⟶ c₂) (g : c₃ ⟶ c₄) (q : Q) :
    ((hU.rightFunctor hN).map (f ⊗ₘ g)).app q ≫ (α c₂ c₄).hom.app q = (α c₁ c₃).hom.app q ≫
      ((hU.rightFunctor hN).obj c₃).map (((hU.rightFunctor hN).map f).app q) ≫
        ((hU.rightFunctor hN).map g).app (((hU.rightFunctor hN).obj c₂).obj q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_rightFunctor hN _)
    ((hU.isCocontinuousLinear_rightFunctor hN c₂).comp k
      (hU.isCocontinuousLinear_rightFunctor hN c₄))
    ((hU.rightFunctor hN).map (f ⊗ₘ g) ≫ (α c₂ c₄).hom) ((α c₁ c₃).hom ≫
      Functor.whiskerRight ((hU.rightFunctor hN).map f) ((hU.rightFunctor hN).obj c₃) ≫
        Functor.whiskerLeft ((hU.rightFunctor hN).obj c₂) ((hU.rightFunctor hN).map g))
    fun m n => ?_)
  dsimp
  rw [hα, hα, hU.app_rightFunctor_obj hN ((hU.rightFunctor hN).map g), rightFunctor_map_app,
    rightFunctor_map_app, rightFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    rightFunctor_map_snd]
  rw [← Functor.map_comp_assoc,
    show (n ⊴ᵣ (f ⊗ₘ g)) ≫ (αᵣ n c₂ c₄).hom =
      (αᵣ n c₁ c₃).hom ≫ ((n ⊴ᵣ f) ⊵ᵣ c₃) ≫ ((n ⊙ᵣ c₂) ⊴ᵣ g) by
      rw [← MonoidalRightAction.actionHom_def, ← MonoidalRightAction.id_actionHom,
        ← MonoidalRightAction.id_actionHom, MonoidalRightAction.actionAssocIso_hom_naturality]]
  simp only [Functor.map_comp, Category.assoc]

/-- Isomorphisms that come from the associators of `N` are natural in the three variables. -/
theorem rightFunctor_associator_naturality {q q' : Q} {c₁ c₂ c₃ c₄ : C} (x : q ⟶ q') (f : c₁ ⟶ c₂)
    (g : c₃ ⟶ c₄) :
    (((hU.rightFunctor hN).obj (c₁ ⊗ c₃)).map x ≫ ((hU.rightFunctor hN).map (f ⊗ₘ g)).app q') ≫
        (α c₂ c₄).hom.app q' =
      (α c₁ c₃).hom.app q ≫ ((hU.rightFunctor hN).obj c₃).map
          (((hU.rightFunctor hN).obj c₁).map x ≫ ((hU.rightFunctor hN).map f).app q') ≫
        ((hU.rightFunctor hN).map g).app (((hU.rightFunctor hN).obj c₂).obj q') := by
  rw [Category.assoc, rightFunctor_map_tensorHom hα, Functor.map_comp, Category.assoc]
  exact (α c₁ c₃).hom.naturality_assoc x _

/-- Isomorphisms that come from the associators of `N` are natural in the first acting object. -/
theorem rightFunctor_map_whiskerRight {c c' : C} (f : c ⟶ c') (d : C) (q : Q) :
    ((hU.rightFunctor hN).map (f ▷ d)).app q = (α c d).hom.app q ≫
      ((hU.rightFunctor hN).obj d).map (((hU.rightFunctor hN).map f).app q) ≫
        (α c' d).inv.app q := by
  have h := rightFunctor_map_tensorHom hα f (𝟙 d) q
  rw [tensorHom_id] at h
  rw [← cancel_mono ((α c' d).hom.app q), h]
  simp

/-- Isomorphisms that come from the associators of `N` are natural in the second acting object. -/
theorem rightFunctor_map_whiskerLeft (c : C) {d d' : C} (f : d ⟶ d') (q : Q) :
    ((hU.rightFunctor hN).map (c ◁ f)).app q = (α c d).hom.app q ≫
      ((hU.rightFunctor hN).map f).app (((hU.rightFunctor hN).obj c).obj q) ≫
        (α c d').inv.app q := by
  have h := rightFunctor_map_tensorHom hα (𝟙 c) f q
  rw [id_tensorHom] at h
  rw [← cancel_mono ((α c d').hom.app q), h]
  simp

/-- Isomorphisms that come from the associators of `N` satisfy the pentagon law. -/
theorem rightFunctor_associator_pentagon (a b c : C) (q : Q) :
    ((hU.rightFunctor hN).map (α_ a b c).hom).app q ≫ (α a (b ⊗ c)).hom.app q ≫
        (α b c).hom.app (((hU.rightFunctor hN).obj a).obj q) =
      (α (a ⊗ b) c).hom.app q ≫ ((hU.rightFunctor hN).obj c).map ((α a b).hom.app q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_rightFunctor hN _)
    ((hU.isCocontinuousLinear_rightFunctor hN a).comp k
      ((hU.isCocontinuousLinear_rightFunctor hN b).comp k
        (hU.isCocontinuousLinear_rightFunctor hN c)))
    ((hU.rightFunctor hN).map (α_ a b c).hom ≫ (α a (b ⊗ c)).hom ≫
      Functor.whiskerLeft ((hU.rightFunctor hN).obj a) (α b c).hom)
    ((α (a ⊗ b) c).hom ≫ Functor.whiskerRight (α a b).hom ((hU.rightFunctor hN).obj c))
    fun m n => ?_)
  dsimp
  rw [hα, hα, hU.app_rightFunctor_obj hN (α b c).hom, hα, hα, rightFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    rightFunctor_map_snd, Functor.comp_map]
  have h₁ := congrArg (fun t => (U.functor.obj m).map t)
    (MonoidalRightAction.actionHom_associator a b c n)
  simp only [Functor.map_comp] at h₁
  rw [reassoc_of% h₁]

include hυ

/-- Isomorphisms that come from the associators and the unitor of `N` satisfy the left unit law. -/
theorem rightFunctor_leftUnitor (c : C) (q : Q) :
    ((hU.rightFunctor hN).map (λ_ c).hom).app q =
      (α (𝟙_ C) c).hom.app q ≫ ((hU.rightFunctor hN).obj c).map (υ.hom.app q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_rightFunctor hN _)
    (hU.isCocontinuousLinear_rightFunctor hN c) ((hU.rightFunctor hN).map (λ_ c).hom)
    ((α (𝟙_ C) c).hom ≫ Functor.whiskerRight υ.hom ((hU.rightFunctor hN).obj c)) fun m n => ?_)
  dsimp
  rw [hα, hυ, rightFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    rightFunctor_map_snd]
  rw [MonoidalRightAction.actionHom_leftUnitor, Functor.map_comp]
  simp only [Category.assoc]

/-- Isomorphisms that come from the associators and the unitor of `N` satisfy the right unit law. -/
theorem rightFunctor_rightUnitor (c : C) (q : Q) :
    ((hU.rightFunctor hN).map (ρ_ c).hom).app q =
      (α c (𝟙_ C)).hom.app q ≫ υ.hom.app (((hU.rightFunctor hN).obj c).obj q) := by
  refine congrArg (fun t => t.app q) (hU.natTrans_ext (hU.isCocontinuousLinear_rightFunctor hN _)
    (hU.isCocontinuousLinear_rightFunctor hN c) ((hU.rightFunctor hN).map (ρ_ c).hom)
    ((α c (𝟙_ C)).hom ≫ Functor.whiskerLeft ((hU.rightFunctor hN).obj c) υ.hom) fun m n => ?_)
  dsimp
  rw [hα, hU.app_rightFunctor_obj hN υ.hom, hυ, rightFunctor_map_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Functor.id_map]
  rw [MonoidalRightAction.actionHom_rightUnitor, Functor.map_comp]

end Coherence

/-- The associators of the induced action at the objects `U (m, n)`. -/
theorem rightAssociator_hom_app (c c' : C) (m : M) (n : N) :
    (hU.existsUnique_rightAssociator hN c c').choose.hom.app ((U.functor.obj m).obj n) =
      (hU.rightIso hN (c ⊗ c') m n).hom ≫ (U.functor.obj m).map (αᵣ n c c').hom ≫
        (hU.rightIso hN c' m (n ⊙ᵣ c)).inv ≫
          ((hU.rightFunctor hN).obj c').map (hU.rightIso hN c m n).inv :=
  (hU.existsUnique_rightAssociator hN c c').choose_spec.1 m n

/-- The unitors of the induced action at the objects `U (m, n)`. -/
theorem rightUnitor_hom_app (m : M) (n : N) :
    (hU.existsUnique_rightUnitor hN).choose.hom.app ((U.functor.obj m).obj n) =
      (hU.rightIso hN (𝟙_ C) m n).hom ≫ (U.functor.obj m).map (ρᵣ n).hom :=
  (hU.existsUnique_rightUnitor hN).choose_spec.1 m n

/-- The right action of `C` on `Q` that is *induced* by the one on `N`: an object `c` acts by the functor
that the balanced functor `(m, n) ↦ U (m, n ⊙ᵣ c)` induces, and the associators and unitors come from
those of `N`. -/
@[reducible]
noncomputable def rightAction : MonoidalRightAction C Q where
  actionObj q c := ((hU.rightFunctor hN).obj c).obj q
  actionHomLeft g c := ((hU.rightFunctor hN).obj c).map g
  actionHomRight q _ _ f := ((hU.rightFunctor hN).map f).app q
  actionAssocIso q c c' := (hU.existsUnique_rightAssociator hN c c').choose.app q
  actionUnitIso q := (hU.existsUnique_rightUnitor hN).choose.app q
  actionHomRight_id _ _ := by simp
  id_actionHomLeft _ _ := by simp
  actionHom_comp _ _ _ _ := by simp
  actionAssocIso_hom_naturality := rightFunctor_associator_naturality (hU.rightAssociator_hom_app hN)
  actionUnitIso_hom_naturality g :=
    ((hU.existsUnique_rightUnitor hN).choose.hom.naturality g).symm
  actionHomRight_whiskerRight := rightFunctor_map_whiskerRight (hU.rightAssociator_hom_app hN)
  whiskerRight_actionHomLeft := rightFunctor_map_whiskerLeft (hU.rightAssociator_hom_app hN)
  actionHom_associator := rightFunctor_associator_pentagon (hU.rightAssociator_hom_app hN)
  actionHom_leftUnitor :=
    rightFunctor_leftUnitor (hU.rightAssociator_hom_app hN) (hU.rightUnitor_hom_app hN)
  actionHom_rightUnitor :=
    rightFunctor_rightUnitor (hU.rightAssociator_hom_app hN) (hU.rightUnitor_hom_app hN)

/-- The isomorphisms `U (m, n) ⊙ᵣ c ≅ U (m, n ⊙ᵣ c)` for the induced action are natural in the three
variables. -/
theorem rightIso_naturality {c c' : C} {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n')
    (x : c ⟶ c') :
    letI := hU.rightAction hN
    (((U.functor.map f).app n ≫ (U.functor.obj m').map g) ⊙ᵣₘ x) ≫ (hU.rightIso hN c' m' n').hom =
      (hU.rightIso hN c m n).hom ≫ (U.functor.map f).app (n ⊙ᵣ c) ≫
        (U.functor.obj m').map (g ⊙ᵣₘ x) := by
  change (((hU.rightFunctor hN).obj c).map ((U.functor.map f).app n ≫ (U.functor.obj m').map g) ≫
      ((hU.rightFunctor hN).map x).app ((U.functor.obj m').obj n')) ≫ (hU.rightIso hN c' m' n').hom = _
  rw [Functor.map_comp, rightFunctor_map_fst, rightFunctor_map_snd, rightFunctor_map_app,
    MonoidalRightAction.actionHom_def]
  simp

/-- For the induced action, `U` is a module functor in the second variable: the isomorphisms
`U (m, n ⊙ᵣ c) ≅ U (m, n) ⊙ᵣ c` are natural in the three variables, satisfy the laws of lineators and
commute with the balancing up to the middle associator of `N`. -/
theorem rightAction_laws :
    letI := hU.rightAction hN
    (∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c'),
      (U.functor.obj m).map (n ⊴ᵣ f) ≫ (hU.rightIso hN c' m n).inv =
        (hU.rightIso hN c m n).inv ≫ (U.functor.obj m).obj n ⊴ᵣ f) ∧
    (∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (U.functor.map f).app (n ⊙ᵣ c) ≫ (hU.rightIso hN c m' n).inv =
        (hU.rightIso hN c m n).inv ≫ (U.functor.map f).app n ⊵ᵣ c) ∧
    (∀ (m : M) {n n' : N} (g : n ⟶ n') (c : C),
      (U.functor.obj m).map (g ⊵ᵣ c) ≫ (hU.rightIso hN c m n').inv =
        (hU.rightIso hN c m n).inv ≫ (U.functor.obj m).map g ⊵ᵣ c) ∧
    (∀ (m : M) (n : N) (c c' : C),
      (hU.rightIso hN (c ⊗ c') m n).inv ≫ (αᵣ ((U.functor.obj m).obj n) c c').hom =
        (U.functor.obj m).map (αᵣ n c c').hom ≫ (hU.rightIso hN c' m (n ⊙ᵣ c)).inv ≫
          (hU.rightIso hN c m n).inv ⊵ᵣ c') ∧
    (∀ (m : M) (n : N),
      (hU.rightIso hN (𝟙_ C) m n).inv ≫ (ρᵣ[C] ((U.functor.obj m).obj n)).hom =
        (U.functor.obj m).map (ρᵣ[C] n).hom) ∧
    ∀ (m : M) (b : B) (n : N) (c : C),
      (U.balancing m b (n ⊙ᵣ c)).hom ≫
          (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫
            (hU.rightIso hN c m (b ⊙ₗ n)).inv =
        (hU.rightIso hN c (m ⊙ᵣ b) n).inv ≫ (U.balancing m b n).hom ⊵ᵣ c := by
  refine ⟨fun m n _ _ f => ?_, fun f n c => ?_, fun m _ _ g c => ?_, fun m n c c' => ?_,
    fun m n => ?_, fun m b n c => ?_⟩
  · exact (Iso.eq_inv_comp _).2 (hU.rightFunctor_map_app hN f m n).symm
  · exact (Iso.eq_inv_comp _).2 (hU.rightFunctor_map_fst hN c f n).symm
  · exact (Iso.eq_inv_comp _).2 (hU.rightFunctor_map_snd hN c m g).symm
  · exact (Iso.inv_comp_eq _).2 (hU.rightAssociator_hom_app hN c c' m n)
  · exact (Iso.inv_comp_eq _).2 (hU.rightUnitor_hom_app hN m n)
  · exact (Iso.eq_inv_comp _).2 (hU.rightFunctor_map_balancing hN c m b n).symm

end PrTensor.IsUniversalFor

namespace PrTensorLemmas

/-- For a relative Deligne–Kelly tensor product, the endofunctors by which the objects of `C` act depend
cocontinuously and linearly on the object. -/
theorem isCocontinuousBilinear_rightFunctor [Preadditive C] [Linear k C]
    (hU : IsRelativeDeligneKellyProduct k U) (hQ : IsUniversalFor U Q)
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C N)) :
    IsCocontinuousBilinear k (hQ.rightFunctor hN.1) := by
  have := hU.isLocallyPresentable
  refine ⟨hQ.isCocontinuousLinear_rightFunctor hN.1, hU.isCocontinuousLinear_flip_obj _
    (hQ.isCocontinuousLinear_rightFunctor hN.1) fun m n => ?_⟩
  exact ((hN.2 n).comp k (hQ.isCocontinuousBilinear.1 m)).of_iso
    (NatIso.ofComponents (fun c => (hQ.rightIso hN.1 c m n).symm) fun x =>
      (Iso.eq_inv_comp _).2 (hQ.rightFunctor_map_app hN.1 x m n).symm)

/-- The right action that a relative Deligne–Kelly tensor product inherits from the action on
its second factor: it is cocontinuous and linear in each variable, and the isomorphisms
`e m n c : U (m, n ⊙ᵣ c) ≅ U (m, n) ⊙ᵣ c` are natural in the three variables, satisfy the laws
of lineators and commute with the balancing up to the middle associator of `N`. -/
theorem exists_inheritedRightAction [Preadditive C] [Linear k C]
    (hU : IsRelativeDeligneKellyProduct k U)
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C N)) :
    ∃ (_ : MonoidalRightAction C Q) (e : ∀ (m : M) (n : N) (c : C),
        (U.functor.obj m).obj (n ⊙ᵣ c) ≅ (U.functor.obj m).obj n ⊙ᵣ c),
      IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C Q) ∧
      (∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c'),
        (U.functor.obj m).map (n ⊴ᵣ f) ≫ (e m n c').hom =
          (e m n c).hom ≫ (U.functor.obj m).obj n ⊴ᵣ f) ∧
      (∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
        (U.functor.map f).app (n ⊙ᵣ c) ≫ (e m' n c).hom =
          (e m n c).hom ≫ (U.functor.map f).app n ⊵ᵣ c) ∧
      (∀ (m : M) {n n' : N} (g : n ⟶ n') (c : C),
        (U.functor.obj m).map (g ⊵ᵣ c) ≫ (e m n' c).hom =
          (e m n c).hom ≫ (U.functor.obj m).map g ⊵ᵣ c) ∧
      (∀ (m : M) (n : N) (c c' : C),
        (e m n (c ⊗ c')).hom ≫ (αᵣ ((U.functor.obj m).obj n) c c').hom =
          (U.functor.obj m).map (αᵣ n c c').hom ≫ (e m (n ⊙ᵣ c) c').hom ≫
            (e m n c).hom ⊵ᵣ c') ∧
      (∀ (m : M) (n : N), (e m n (𝟙_ C)).hom ≫ (ρᵣ[C] ((U.functor.obj m).obj n)).hom =
        (U.functor.obj m).map (ρᵣ[C] n).hom) ∧
      ∀ (m : M) (b : B) (n : N) (c : C),
        (U.balancing m b (n ⊙ᵣ c)).hom ≫
          (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫
            (e m (b ⊙ₗ n) c).hom =
        (e (m ⊙ᵣ b) n c).hom ≫ (U.balancing m b n).hom ⊵ᵣ c := by
  have := hU.isLocallyPresentable
  have hQ : IsUniversalFor U Q := hU.isUniversalFor
  exact ⟨hQ.rightAction hN.1, fun m n c => (hQ.rightIso hN.1 c m n).symm,
    isCocontinuousBilinear_rightFunctor hU hQ hN, hQ.rightAction_laws hN.1⟩

end PrTensorLemmas
