import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Basic
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Basic

/-!
# The Yoneda lemma for module functors

If acting on an object `g` of a module category `M` over `C` has a right adjoint `U` with
invertible lineators that is cocontinuous, then evaluation at `g` of cocontinuous module functors
into a module category `L` has a left adjoint, sending `x` to `m ↦ U m ⊙ₗ x`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.10.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  {g : M} {U : M ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)

omit [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] [Preadditive L] [Linear k L] in
/-- Internal morphisms out of `g` followed by acting on `x`, as a lax linear functor. -/
@[instance_reducible]
def freeLaxLeftLinear (x : L) : (U ⋙ MonoidalLeftAction.actionRight C x).LaxLeftLinear C where
  μₗ c m := (αₗ c (U.obj m) x).inv ≫ InternalEnd.tau adj c m ⊵ₗ x
  μₗ_naturality_left {c c'} f m := by
    change f ⊵ₗ (U.obj m ⊙ₗ x) ≫ (αₗ c' _ x).inv ≫ InternalEnd.tau adj c' m ⊵ₗ x =
      ((αₗ c _ x).inv ≫ InternalEnd.tau adj c m ⊵ₗ x) ≫ U.map (f ⊵ₗ m) ⊵ₗ x
    rw [Category.assoc, ← comp_actionHomLeft, ← InternalEnd.tau_naturality_left,
      comp_actionHomLeft]
    simp
  μₗ_naturality_right c {m m'} f := by
    change c ⊴ₗ (U.map f ⊵ₗ x) ≫ (αₗ c _ x).inv ≫ InternalEnd.tau adj c m' ⊵ₗ x =
      ((αₗ c _ x).inv ≫ InternalEnd.tau adj c m ⊵ₗ x) ≫ U.map (c ⊴ₗ f) ⊵ₗ x
    rw [Category.assoc, ← comp_actionHomLeft, ← InternalEnd.tau_naturality_right,
      comp_actionHomLeft]
    simp
  μₗ_associativity c c' m := by
    change ((αₗ (c ⊗ c') _ x).inv ≫ InternalEnd.tau adj (c ⊗ c') m ⊵ₗ x) ≫
        U.map (αₗ c c' m).hom ⊵ₗ x =
      (αₗ c c' (U.obj m ⊙ₗ x)).hom ≫ c ⊴ₗ ((αₗ c' _ x).inv ≫ InternalEnd.tau adj c' m ⊵ₗ x) ≫
        (αₗ c _ x).inv ≫ InternalEnd.tau adj c (c' ⊙ₗ m) ⊵ₗ x
    rw [Category.assoc, ← comp_actionHomLeft, InternalEnd.tau_assoc]
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, actionHomRight_comp, Category.assoc]
    rw [← cancel_epi (αₗ (c ⊗ c') (U.obj m) x).hom, Iso.hom_inv_id_assoc,
      ← associator_actionHom_assoc]
    simp
  μₗ_unitality m := by
    change (λₗ (U.obj m ⊙ₗ x)).hom =
      ((αₗ (𝟙_ C) _ x).inv ≫ InternalEnd.tau adj (𝟙_ C) m ⊵ₗ x) ≫ U.map (λₗ m).hom ⊵ₗ x
    rw [Category.assoc, ← comp_actionHomLeft, InternalEnd.tau_unit]
    simp

variable [∀ c m, IsIso (InternalEnd.tau adj c m)]

omit [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] [Preadditive L] [Linear k L] in
/-- Internal morphisms out of `g` followed by acting on `x`, as a linear functor. -/
@[instance_reducible]
noncomputable def freeLeftLinear (x : L) :
    (U ⋙ MonoidalLeftAction.actionRight C x).LeftLinear C :=
  letI := freeLaxLeftLinear adj x
  leftLinearOfIsIsoμ _ fun c m ↦
    inferInstanceAs (IsIso ((αₗ c (U.obj m) x).inv ≫ InternalEnd.tau adj c m ⊵ₗ x))

variable (hU : IsCocontinuousLinear k U)
  (hL : ∀ x : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C x : C ⥤ L))

omit [∀ c m, IsIso (InternalEnd.tau adj c m)] [MonoidalLeftAction C M] in
include hU hL in
theorem isCocontinuousLinear_free (x : L) :
    IsCocontinuousLinear k (U ⋙ MonoidalLeftAction.actionRight C x) := by
  obtain ⟨_, _, _⟩ := hU
  obtain ⟨_, _, _⟩ := hL x
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The module functor `m ↦ U m ⊙ₗ x`. -/
noncomputable def free (x : L) : CocontinuousModuleFunctor k C M L :=
  letI := freeLeftLinear adj x
  of (U ⋙ MonoidalLeftAction.actionRight C x) (isCocontinuousLinear_free hU hL x)

/-- The transformation out of `free x` given by an element at `g`. -/
noncomputable def freeDesc {x : L} {F : CocontinuousModuleFunctor k C M L}
    (h : x ⟶ F.obj.functor.obj g) : free adj hU hL x ⟶ F :=
  homMk
    { app := fun m ↦ U.obj m ⊴ₗ h ≫ μₗ F.obj.functor (U.obj m) g ≫
        F.obj.functor.map (InternalEnd.ev adj m)
      naturality := fun m m' f ↦ by
        change U.map f ⊵ₗ x ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ _
        rw [← action_exchange_assoc, μₗ_naturality_left_assoc, ← Functor.map_comp,
          InternalEnd.map_ev]
        simp }
    fun c m ↦ by
      change ((αₗ c (U.obj m) x).inv ≫ InternalEnd.tau adj c m ⊵ₗ x) ≫ _ ≫ _ ≫ _ =
        c ⊴ₗ (_ ≫ _ ≫ _) ≫ _
      simp only [Category.assoc, actionHomRight_comp, μₗ_naturality_right]
      rw [← action_exchange_assoc, μₗ_naturality_left_assoc, ← Functor.map_comp,
        InternalEnd.tau_ev, Functor.map_comp, μₗ_associativity_assoc,
        tensor_actionHomRight_assoc]
      simp

/-- Morphisms out of `free x` are morphisms from `x` into the value at `g`. -/
noncomputable def freeHomEquiv (x : L) (F : CocontinuousModuleFunctor k C M L) :
    (free adj hU hL x ⟶ F) ≃ (x ⟶ F.obj.functor.obj g) where
  toFun α := (λₗ x).inv ≫ InternalEnd.one adj ⊵ₗ x ≫ app α g
  invFun := freeDesc adj hU hL
  left_inv α := by
    ext m
    change U.obj m ⊴ₗ ((λₗ x).inv ≫ InternalEnd.one adj ⊵ₗ x ≫ app α g) ≫
      μₗ F.obj.functor (U.obj m) g ≫ F.obj.functor.map (InternalEnd.ev adj m) = app α m
    let a : U.obj g ⊙ₗ x ⟶ F.obj.functor.obj g := app α g
    change U.obj m ⊴ₗ ((λₗ x).inv ≫ InternalEnd.one adj ⊵ₗ x ≫ a) ≫ _ ≫ _ = _
    rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc]
    refine (congrArg (fun t ↦ _ ≫ _ ≫ t) ((app_μₗ_assoc α (U.obj m) g _).symm.trans
      (congrArg (_ ≫ ·) (α.hom.natTrans.naturality (InternalEnd.ev adj m)).symm))).trans ?_
    change _ ≫ _ ≫ ((αₗ _ _ x).inv ≫ _) ≫ U.map (InternalEnd.ev adj m) ⊵ₗ x ≫ app α m = _
    have h : InternalEnd.tau adj (U.obj m) g ⊵ₗ x ≫ U.map (InternalEnd.ev adj m) ⊵ₗ x =
        InternalEnd.act adj m ⊵ₗ x := (comp_actionHomLeft _ _ x).symm
    let b : U.obj m ⊙ₗ x ⟶ F.obj.functor.obj m := app α m
    change _ ≫ _ ≫ ((αₗ _ _ x).inv ≫ _) ≫ U.map (InternalEnd.ev adj m) ⊵ₗ x ≫ b = b
    rw [Category.assoc, reassoc_of% h]
    have h2 : U.obj m ⊴ₗ (λₗ x).inv ≫ U.obj m ⊴ₗ (InternalEnd.one adj ⊵ₗ x) ≫
        (αₗ (U.obj m) (U.obj g) x).inv ≫ InternalEnd.act adj m ⊵ₗ x = 𝟙 _ := by
      have h3 := congrArg (fun t ↦ t ⊵ₗ x) (InternalEnd.act_one adj m)
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, rightUnitor_actionHom,
        Category.assoc] at h3
      rw [(cancel_epi (αₗ (U.obj m) (𝟙_ C) x).hom).1 h3, ← actionHomRight_comp, Iso.inv_hom_id,
        actionHomRight_id]
    rw [reassoc_of% h2]
  right_inv h := by
    change (λₗ x).inv ≫ InternalEnd.one adj ⊵ₗ x ≫ U.obj g ⊴ₗ h ≫
      μₗ F.obj.functor (U.obj g) g ≫ F.obj.functor.map (InternalEnd.ev adj g) = h
    rw [← action_exchange_assoc, μₗ_naturality_left_assoc, ← Functor.map_comp,
      InternalEnd.one_ev, ← μₗ_unitality, ← actionUnitIso_hom_naturality, Iso.inv_hom_id_assoc]

theorem freeHomEquiv_naturality_right {x : L} {F G : CocontinuousModuleFunctor k C M L}
    (α : free adj hU hL x ⟶ F) (β : F ⟶ G) :
    freeHomEquiv adj hU hL x G (α ≫ β) = freeHomEquiv adj hU hL x F α ≫ app β g := by
  let a : U.obj g ⊙ₗ x ⟶ F.obj.functor.obj g := app α g
  change (λₗ x).inv ≫ InternalEnd.one adj ⊵ₗ x ≫ a ≫ app β g =
    ((λₗ x).inv ≫ InternalEnd.one adj ⊵ₗ x ≫ a) ≫ app β g
  simp

/-- A morphism of `L` as a transformation of free module functors. -/
noncomputable def freeMap {x y : L} (h : x ⟶ y) : free adj hU hL x ⟶ free adj hU hL y :=
  homMk
    { app := fun m ↦ U.obj m ⊴ₗ h
      naturality := fun _ _ f ↦ (action_exchange (U.map f) h).symm }
    fun c m ↦ by
      change ((αₗ c (U.obj m) x).inv ≫ InternalEnd.tau adj c m ⊵ₗ x) ≫ _ =
        c ⊴ₗ (U.obj m ⊴ₗ h) ≫ (αₗ c (U.obj m) y).inv ≫ InternalEnd.tau adj c m ⊵ₗ y
      rw [Category.assoc, ← action_exchange, tensor_actionHomRight]
      simp

/-- The functor `x ↦ free x`. -/
noncomputable def freeFunctor : L ⥤ CocontinuousModuleFunctor k C M L where
  obj := free adj hU hL
  map := freeMap adj hU hL
  map_id _ := hom_ext fun _ ↦ actionHomRight_id _ _
  map_comp f g := hom_ext fun _ ↦ actionHomRight_comp _ f g

/-- The Yoneda adjunction: `freeFunctor` is left adjoint to evaluation at `g`. -/
noncomputable def freeAdjunction :
    freeFunctor adj hU hL ⊣ forget k C M L ⋙ (evaluation M L).obj g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv adj hU hL
      homEquiv_naturality_left_symm := fun {x y F} f h ↦ hom_ext fun m ↦ by
        change U.obj m ⊴ₗ (f ≫ h) ≫ _ ≫ _ = U.obj m ⊴ₗ f ≫ U.obj m ⊴ₗ h ≫ _ ≫ _
        rw [actionHomRight_comp, Category.assoc]
      homEquiv_naturality_right := fun α β ↦
        freeHomEquiv_naturality_right adj hU hL α β }

end Canon.CocontinuousModuleFunctor
