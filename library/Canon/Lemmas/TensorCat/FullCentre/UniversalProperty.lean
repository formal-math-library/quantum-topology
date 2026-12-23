/-
The universal property of the full centre.
-/
import Canon.Lemmas.TensorCat.FullCentre.Basic
import Canon.TensorCat.FullCentre

/-!
# The universal property of the full centre

* `TensorCat.IsFullCentre.of_isEquivalence`: equivalent module categories have the same full
  centres.
* `TensorCat.isFullCentre_iff_exists_isCounit`: over a linear category a full centre is the same
  as an algebra with a universal morphism from its action to the identity module endofunctor.
-/

universe w v u v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat

open DrinfeldCenter (forget halfBraiding)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The exchange of two objects acting on `n` is natural in `n`. -/
theorem actionExchange_naturality {X c : C} (b : X ⊗ c ⟶ c ⊗ X) {m m' : M} (f : m ⟶ m') :
    X ⊴ₗ c ⊴ₗ f ≫ (αₗ X c m').inv ≫ b ⊵ₗ m' ≫ (αₗ c X m').hom =
      (αₗ X c m).inv ≫ b ⊵ₗ m ≫ (αₗ c X m).hom ≫ c ⊴ₗ X ⊴ₗ f := by
  have h1 : X ⊴ₗ c ⊴ₗ f ≫ (αₗ X c m').inv = (αₗ X c m).inv ≫ (X ⊗ c) ⊴ₗ f := by simp
  have h2 : (c ⊗ X) ⊴ₗ f ≫ (αₗ c X m').hom = (αₗ c X m).hom ≫ c ⊴ₗ X ⊴ₗ f := by simp
  rw [reassoc_of% h1, action_exchange_assoc, h2]

/-- A module functor carries an exchange of two objects acting to the exchange. -/
theorem μₗ_map_actionExchange (F : M ⥤ N) [F.LeftLinear C] {X c : C} (b : X ⊗ c ⟶ c ⊗ X)
    (m : M) :
    μₗ F X (c ⊙ₗ m) ≫ F.map ((αₗ X c m).inv ≫ b ⊵ₗ m ≫ (αₗ c X m).hom) ≫ δₗ F c (X ⊙ₗ m) =
      X ⊴ₗ δₗ F c m ≫ ((αₗ X c (F.obj m)).inv ≫ b ⊵ₗ F.obj m ≫ (αₗ c X (F.obj m)).hom) ≫
        c ⊴ₗ μₗ F X m := by
  have h : F.map ((αₗ X c m).inv ≫ b ⊵ₗ m ≫ (αₗ c X m).hom) ≫ δₗ F c (X ⊙ₗ m) ≫
      c ⊴ₗ δₗ F X m = δₗ F X (c ⊙ₗ m) ≫ X ⊴ₗ δₗ F c m ≫
        (αₗ X c (F.obj m)).inv ≫ b ⊵ₗ F.obj m ≫ (αₗ c X (F.obj m)).hom := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← reassoc_of% δₗ_associativity_inv]
  have h' := congrArg (fun g => μₗ F X (c ⊙ₗ m) ≫ g ≫ c ⊴ₗ μₗ F X m) h
  simp only [Category.assoc, ← actionHomRight_comp, δₗ_comp_μₗ, actionHomRight_id,
    Category.comp_id, μₗ_comp_δₗ_assoc] at h' ⊢
  exact h'

namespace IsModuleTrace

variable {Z : DrinfeldCenter C} {φ : ∀ m : M, (forget C).obj Z ⊙ₗ m ⟶ m}

/-- The restriction of a trace along a morphism of the centre is a trace. -/
theorem comp (hφ : IsModuleTrace Z φ) {Z' : DrinfeldCenter C} (g : Z' ⟶ Z) :
    IsModuleTrace Z' fun m => (forget C).map g ⊵ₗ m ≫ φ m := by
  refine ⟨fun m m' f => ?_, fun c m => ?_⟩
  · rw [action_exchange_assoc, hφ.1, Category.assoc]
  · have h : (αₗ ((forget C).obj Z') c m).inv ≫ ((forget C).map g ▷ c) ⊵ₗ m =
        (forget C).map g ⊵ₗ (c ⊙ₗ m) ≫ (αₗ ((forget C).obj Z) c m).inv := by simp
    beta_reduce
    rw [hφ.2, ← reassoc_of% h, ← comp_actionHomLeft_assoc, DrinfeldCenter.halfBraiding_comm,
      comp_actionHomLeft_assoc]
    simp

end IsModuleTrace

section Equivalence

variable (F : M ⥤ N) [F.LeftLinear C] [F.IsEquivalence] {X : C}

/-- A family `X ⊙ₗ m ⟶ m` on `M` obtained from one on `N` along `F`. -/
def pullTrace (φ : ∀ n : N, X ⊙ₗ n ⟶ n) (m : M) : X ⊙ₗ m ⟶ m :=
  F.preimage (δₗ F X m ≫ φ (F.obj m))

/-- The image of a family obtained along `F`. -/
theorem map_pullTrace (φ : ∀ n : N, X ⊙ₗ n ⟶ n) (m : M) :
    F.map (pullTrace F φ m) = δₗ F X m ≫ φ (F.obj m) :=
  F.map_preimage _

/-- A family `X ⊙ₗ n ⟶ n` on `N` obtained from one on `M` along `F`. -/
def pushTrace (ψ : ∀ m : M, X ⊙ₗ m ⟶ m) (n : N) : X ⊙ₗ n ⟶ n :=
  X ⊴ₗ (F.objObjPreimageIso n).inv ≫ μₗ F X (F.objPreimage n) ≫ F.map (ψ (F.objPreimage n)) ≫
    (F.objObjPreimageIso n).hom

/-- The extension of a natural family on morphisms out of a value of `F`. -/
theorem actionHomRight_comp_pushTrace {ψ : ∀ m : M, X ⊙ₗ m ⟶ m}
    (hψ : ∀ (m m' : M) (f : m ⟶ m'), X ⊴ₗ f ≫ ψ m' = ψ m ≫ f) {m : M} {n : N}
    (g : F.obj m ⟶ n) : X ⊴ₗ g ≫ pushTrace F ψ n = μₗ F X m ≫ F.map (ψ m) ≫ g := by
  obtain ⟨f, hf⟩ := F.map_surjective (g ≫ (F.objObjPreimageIso n).inv)
  have hg : g = F.map f ≫ (F.objObjPreimageIso n).hom := by
    rw [hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [pushTrace, ← actionHomRight_comp_assoc, ← hf, μₗ_naturality_right_assoc, hg,
    ← F.map_comp_assoc, hψ, F.map_comp_assoc]

/-- Traces on `N` give traces on `M`. -/
theorem IsModuleTrace.pull {Z : DrinfeldCenter C} {φ : ∀ n : N, (forget C).obj Z ⊙ₗ n ⟶ n}
    (hφ : IsModuleTrace Z φ) : IsModuleTrace Z (pullTrace F φ) := by
  refine ⟨fun m m' f => F.map_injective ?_, fun c m => F.map_injective ?_⟩
  · rw [F.map_comp, F.map_comp, map_pullTrace, map_pullTrace, Category.assoc,
      δₗ_naturality_right_assoc, hφ.1]
  · have h := congrArg (fun g => δₗ F ((forget C).obj Z) (c ⊙ₗ m) ≫ g ≫ c ⊴ₗ δₗ F _ m ≫
        c ⊴ₗ φ (F.obj m) ≫ μₗ F c m) (μₗ_map_actionExchange F (halfBraiding Z c).hom m)
    simp only [Category.assoc, δₗ_comp_μₗ_assoc, ← actionHomRight_comp_assoc, μₗ_comp_δₗ_assoc]
      at h
    rw [map_pullTrace, ← Category.comp_id (φ (F.obj (c ⊙ₗ m))), ← δₗ_comp_μₗ F c m,
      ← reassoc_of% hφ.1, hφ.2]
    simp only [Category.assoc]
    rw [← h]
    simp only [F.map_comp, Category.assoc]
    rw [← map_pullTrace, ← δₗ_naturality_right_assoc, δₗ_comp_μₗ, Category.comp_id]

/-- Traces on `M` give traces on `N`. -/
theorem IsModuleTrace.push {Z : DrinfeldCenter C} {ψ : ∀ m : M, (forget C).obj Z ⊙ₗ m ⟶ m}
    (hψ : IsModuleTrace Z ψ) : IsModuleTrace Z (pushTrace F ψ) := by
  refine ⟨fun n n' f => ?_, fun c n => ?_⟩
  · rw [← cancel_epi ((forget C).obj Z ⊴ₗ (F.objObjPreimageIso n).hom),
      ← actionHomRight_comp_assoc, actionHomRight_comp_pushTrace F hψ.1,
      ← Category.assoc (_ ⊴ₗ _), actionHomRight_comp_pushTrace F hψ.1]
    simp only [Category.assoc]
  · have : IsIso (δₗ F c (F.objPreimage n)) :=
      ⟨μₗ F c (F.objPreimage n), δₗ_comp_μₗ _ _ _, μₗ_comp_δₗ _ _ _⟩
    have hg : IsIso (δₗ F c (F.objPreimage n) ≫ c ⊴ₗ (F.objObjPreimageIso n).hom) :=
      inferInstance
    rw [← cancel_epi ((forget C).obj Z ⊴ₗ
        (δₗ F c (F.objPreimage n) ≫ c ⊴ₗ (F.objObjPreimageIso n).hom)),
      actionHomRight_comp_pushTrace F hψ.1, hψ.2, actionHomRight_comp, Category.assoc,
      reassoc_of% actionExchange_naturality, ← actionHomRight_comp,
      actionHomRight_comp_pushTrace F hψ.1, actionHomRight_comp, actionHomRight_comp]
    simp only [F.map_comp, Category.assoc]
    rw [δₗ_naturality_right_assoc]
    have h := congrArg (· ≫ c ⊴ₗ F.map (ψ (F.objPreimage n)) ≫
        c ⊴ₗ (F.objObjPreimageIso n).hom)
      (μₗ_map_actionExchange F (halfBraiding Z c).hom (F.objPreimage n))
    simp only [F.map_comp, Category.assoc] at h
    exact h

end Equivalence

namespace IsFullCentre

variable {L : DrinfeldCenter C} [MonObj L]

/-- **A full centre of a module category is a full centre of every equivalent one.** -/
theorem of_isEquivalence (h : IsFullCentre C N L) (F : M ⥤ N) [F.LeftLinear C]
    [F.IsEquivalence] : IsFullCentre C M L := by
  obtain ⟨ev, htr, huniv, hmul, hone⟩ := h
  refine ⟨pullTrace F ev, htr.pull F, fun Z ψ hψ => ?_, fun m => F.map_injective ?_,
    fun m => F.map_injective ?_⟩
  · obtain ⟨g, hg, huni⟩ := huniv Z _ (hψ.push F)
    refine ⟨g, fun m => F.map_injective ?_, fun g' hg' => huni g' fun n => ?_⟩
    · have h1 := actionHomRight_comp_pushTrace F hψ.1 (𝟙 (F.obj m))
      rw [actionHomRight_id, Category.id_comp, Category.comp_id] at h1
      rw [F.map_comp, map_pullTrace, δₗ_naturality_left_assoc, hg, h1, δₗ_comp_μₗ_assoc]
    · rw [← cancel_epi ((forget C).obj Z ⊴ₗ (F.objObjPreimageIso n).hom),
        actionHomRight_comp_pushTrace F hψ.1, action_exchange_assoc, htr.1,
        ← hg' (F.objPreimage n), F.map_comp, map_pullTrace]
      simp
  · simp only [F.map_comp, map_pullTrace]
    rw [δₗ_naturality_left_assoc, hmul, δₗ_naturality_right_assoc, map_pullTrace,
      actionHomRight_comp, Category.assoc]
    exact δₗ_associativity_assoc F _ _ m _
  · simp only [F.map_comp, map_pullTrace]
    rw [δₗ_naturality_left_assoc, hone]
    exact δₗ_unitality_hom (C := C) F m

end IsFullCentre

section Counit

open ModFunctor (toCenter)
open FullCentre (IsCounit toNat)
open KongZheng (natApp natApp_ext)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive M] [Linear k M]
  [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

variable (k) in
/-- The morphism of module endofunctors given by a trace. -/
def IsModuleTrace.toHom {Z : DrinfeldCenter C} {φ : ∀ m : M, (forget C).obj Z ⊙ₗ m ⟶ m}
    (hφ : IsModuleTrace Z φ) : centerObj k M (toCenter Z) ⟶ 𝟙_ (ModuleEnd k C M) :=
  ⟨{ app := φ, naturality := fun m m' f => hφ.1 m m' f }, fun c m => by
    have h : φ (c ⊙ₗ m) = (centerAction (toCenter Z) c m).inv ≫ c ⊴ₗ φ m := by
      rw [hφ.2 c m, centerAction_inv]
      simp
      rfl
    exact (h.trans rfl).symm.trans (Category.comp_id _).symm⟩

omit [Preadditive C] [Preadditive M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)] in
/-- An identity before a morphism of `C` disappears from its action. -/
theorem id_comp_actionHomLeft_comp {A B : C} (f : A ⟶ B) {p q : M} (g : B ⊙ₗ p ⟶ q) :
    (𝟙 A ≫ f) ⊵ₗ p ≫ g = f ⊵ₗ p ≫ g := by
  rw [Category.id_comp]

/-- The components of a morphism from the action of a central object to the identity form a
trace. -/
theorem isModuleTrace_natApp {Z : DrinfeldCenter C}
    (e : centerObj k M (toCenter Z) ⟶ 𝟙_ (ModuleEnd k C M)) :
    IsModuleTrace Z fun m => natApp (toNat e) m := by
  refine ⟨fun m m' f => (toNat e).naturality f, fun c m => ?_⟩
  have h : natApp (toNat e) (c ⊙ₗ m) =
      (centerAction (toCenter Z) c m).inv ≫ c ⊴ₗ natApp (toNat e) m :=
    ((ModuleEnd.δₗ_natTrans e c m).trans (Category.comp_id _)).symm
  refine h.trans ?_
  rw [centerAction_inv]
  simp only [Category.assoc]
  rfl

variable (k) in
/-- **A full centre is the same as an algebra with a universal action.** -/
theorem isFullCentre_iff_exists_isCounit (L : DrinfeldCenter C) [MonObj L] :
    IsFullCentre C M L ↔
      ∃ e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M), IsCounit L e := by
  constructor
  · rintro ⟨ev, htr, huniv, hmul, hone⟩
    refine ⟨htr.toHom k, ⟨fun Z => ⟨fun g g' hgg => ?_, fun e' => ?_⟩,
      natApp_ext fun p => ?_, fun p => ?_⟩⟩
    · exact (huniv Z _ (htr.comp g)).unique (fun _ => rfl) fun p =>
        (congrArg (fun x => (ModuleEnd.natTrans x).app p) hgg).symm
    · obtain ⟨g, hg, -⟩ := huniv Z _ (isModuleTrace_natApp e')
      exact ⟨g, ModuleEnd.hom_ext hg⟩
    · exact (id_comp_actionHomLeft_comp _ _).symm.trans (hmul p)
    · exact (id_comp_actionHomLeft_comp _ _).symm.trans (hone p)
  · rintro ⟨e, he⟩
    refine ⟨fun m => natApp (toNat e) m, isModuleTrace_natApp e, fun Z φ hφ => ?_, fun m => ?_,
      fun m => ?_⟩
    · obtain ⟨g, hg⟩ := (he.bijective Z).2 (hφ.toHom k)
      refine ⟨g, fun m => congrArg (fun x => (ModuleEnd.natTrans x).app m) hg,
        fun g' hg' => (he.bijective Z).1 (Eq.trans ?_ hg.symm)⟩
      exact ModuleEnd.hom_ext hg'
    · exact (id_comp_actionHomLeft_comp _ _).trans (congrArg (natApp · m) he.map_mul)
    · exact (id_comp_actionHomLeft_comp _ _).trans (he.map_one m)

end Counit

end TensorCat
