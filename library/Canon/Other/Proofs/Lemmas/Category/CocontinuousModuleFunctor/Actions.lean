import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Basic

/-!
# Module functors out of and into bimodule categories

For a `C`-`D`-bimodule category `M` and a `C`-`E`-bimodule category `L`, the cocontinuous module
functors from `M` to `L` carry a left action of `D`, by the right action on `M` before the functor,
and a right action of `E`, by the right action on `L` after it.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃ u₄ u₅

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- An isomorphism from a natural isomorphism compatible with the lineators. -/
@[simps]
def isoMk {F G : CocontinuousModuleFunctor k C M L} (e : F.obj.functor ≅ G.obj.functor)
    (h : ∀ (c : C) (m : M),
      μₗ F.obj.functor c m ≫ e.hom.app (c ⊙ₗ m) = c ⊴ₗ e.hom.app m ≫ μₗ G.obj.functor c m) :
    F ≅ G where
  hom := homMk e.hom h
  inv := homMk e.inv fun c m ↦ by
    rw [← cancel_mono (e.hom.app (c ⊙ₗ m)), Category.assoc, Category.assoc, h,
      e.inv_hom_id_app, Category.comp_id, ← MonoidalLeftAction.actionHomRight_comp_assoc,
      e.inv_hom_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  hom_inv_id := hom_ext fun m ↦ e.hom_inv_id_app m
  inv_hom_id := hom_ext fun m ↦ e.inv_hom_id_app m

section Precomp

variable [MonoidalRightAction D M] [BimoduleCategory k C D M]

/-- The lineator of a module functor after the right action of an object. -/
def precompμ (d : D) (F : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    c ⊙ₗ F.obj.functor.obj (m ⊙ᵣ d) ⟶ F.obj.functor.obj ((c ⊙ₗ m) ⊙ᵣ d) :=
  μₗ F.obj.functor c (m ⊙ᵣ d) ≫ F.obj.functor.map (BimoduleCategory.middle k c m d).inv

theorem precompμ_naturality_left (d : D) (F : CocontinuousModuleFunctor k C M L) {c c' : C}
    (f : c ⟶ c') (m : M) :
    f ⊵ₗ F.obj.functor.obj (m ⊙ᵣ d) ≫ precompμ d F c' m =
      precompμ d F c m ≫ F.obj.functor.map ((f ⊵ₗ m) ⊵ᵣ d) := by
  have h : f ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middle k c' m d).inv =
      (BimoduleCategory.middle k c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
    rw [Iso.eq_inv_comp, ← reassoc_of% BimoduleCategory.middle_naturality_left (k := k) f m d]
    simp
  rw [precompμ, precompμ, μₗ_naturality_left_assoc, ← Functor.map_comp, h, Category.assoc,
    ← Functor.map_comp]

theorem precompμ_naturality_right (d : D) (F : CocontinuousModuleFunctor k C M L) (c : C)
    {m m' : M} (g : m ⟶ m') :
    c ⊴ₗ F.obj.functor.map (g ⊵ᵣ d) ≫ precompμ d F c m' =
      precompμ d F c m ≫ F.obj.functor.map ((c ⊴ₗ g) ⊵ᵣ d) := by
  have h : c ⊴ₗ (g ⊵ᵣ d) ≫ (BimoduleCategory.middle k c m' d).inv =
      (BimoduleCategory.middle k c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d := by
    rw [Iso.eq_inv_comp, ← reassoc_of% BimoduleCategory.middle_naturality (k := k) c g d]
    simp
  rw [precompμ, precompμ, μₗ_naturality_right_assoc, ← Functor.map_comp, h, Category.assoc,
    ← Functor.map_comp]

theorem precompμ_assoc (d : D) (F : CocontinuousModuleFunctor k C M L) (c c' : C) (m : M) :
    precompμ d F (c ⊗ c') m ≫ F.obj.functor.map ((αₗ c c' m).hom ⊵ᵣ d) =
      (αₗ c c' (F.obj.functor.obj (m ⊙ᵣ d))).hom ≫ c ⊴ₗ precompμ d F c' m ≫
        precompμ d F c (c' ⊙ₗ m) := by
  have h : (BimoduleCategory.middle k (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d =
      (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (BimoduleCategory.middle k c' m d).inv ≫
        (BimoduleCategory.middle k c (c' ⊙ₗ m) d).inv := by
    rw [Iso.inv_comp_eq, reassoc_of% BimoduleCategory.pentagon_left (k := k) c c' m d,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  simp only [precompμ]
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, μₗ_associativity_assoc,
    Functor.map_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    μₗ_naturality_right_assoc]

theorem precompμ_unit (d : D) (F : CocontinuousModuleFunctor k C M L) (m : M) :
    (λₗ (F.obj.functor.obj (m ⊙ᵣ d))).hom =
      precompμ d F (𝟙_ C) m ≫ F.obj.functor.map ((λₗ m).hom ⊵ᵣ d) := by
  have h : (BimoduleCategory.middle k (𝟙_ C) m d).inv ≫ (λₗ m).hom ⊵ᵣ d =
      (λₗ (m ⊙ᵣ d)).hom := by
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
  rw [precompμ, Category.assoc, ← Functor.map_comp, h, ← μₗ_unitality]

theorem precompμ_actionHomLeft {d d' : D} (f : d ⟶ d') (F : CocontinuousModuleFunctor k C M L)
    (c : C) (m : M) :
    precompμ d F c m ≫ F.obj.functor.map ((c ⊙ₗ m) ⊴ᵣ f) =
      c ⊴ₗ F.obj.functor.map (m ⊴ᵣ f) ≫ precompμ d' F c m := by
  have h : (BimoduleCategory.middle k c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ f =
      c ⊴ₗ (m ⊴ᵣ f) ≫ (BimoduleCategory.middle k c m d').inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% BimoduleCategory.middle_naturality_right (k := k) c m f]
    simp
  rw [precompμ, precompμ, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    μₗ_naturality_right_assoc]

theorem precompμ_app (d : D) {F G : CocontinuousModuleFunctor k C M L} (α : F ⟶ G) (c : C)
    (m : M) : precompμ d F c m ≫ app α ((c ⊙ₗ m) ⊙ᵣ d) =
      c ⊴ₗ app α (m ⊙ᵣ d) ≫ precompμ d G c m := by
  rw [precompμ, precompμ, Category.assoc, α.hom.natTrans.naturality, app_μₗ_assoc]

theorem precompμ_actionAssoc (d d' : D) (F : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    precompμ (d ⊗ d') F c m ≫ F.obj.functor.map (αᵣ (c ⊙ₗ m) d d').hom =
      c ⊴ₗ F.obj.functor.map (αᵣ m d d').hom ≫ precompμ d' F c (m ⊙ᵣ d) ≫
        F.obj.functor.map ((BimoduleCategory.middle k c m d).inv ⊵ᵣ d') := by
  have h : (BimoduleCategory.middle k c m (d ⊗ d')).inv ≫ (αᵣ (c ⊙ₗ m) d d').hom =
      c ⊴ₗ (αᵣ m d d').hom ≫ (BimoduleCategory.middle k c (m ⊙ᵣ d) d').inv ≫
        (BimoduleCategory.middle k c m d).inv ⊵ᵣ d' := by
    rw [Iso.inv_comp_eq, reassoc_of% BimoduleCategory.pentagon_right (k := k) c m d d']
    simp [← MonoidalRightAction.comp_actionHomLeft]
  rw [precompμ, precompμ, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    Functor.map_comp, Category.assoc, μₗ_naturality_right_assoc]

theorem precompμ_actionUnit (F : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    precompμ (𝟙_ D) F c m ≫ F.obj.functor.map (ρᵣ (c ⊙ₗ m)).hom =
      c ⊴ₗ F.obj.functor.map (ρᵣ m).hom ≫ μₗ F.obj.functor c m := by
  have h : (BimoduleCategory.middle k c m (𝟙_ D)).inv ≫ (ρᵣ (c ⊙ₗ m)).hom =
      c ⊴ₗ (ρᵣ m).hom := by
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]
  rw [precompμ, Category.assoc, ← Functor.map_comp, h, μₗ_naturality_right]

/-- A module functor after the right action of an object, as a lax linear functor. -/
@[instance_reducible]
def precompLaxLeftLinear (d : D) (F : CocontinuousModuleFunctor k C M L) :
    (MonoidalRightAction.actionRight M d ⋙ F.obj.functor).LaxLeftLinear C where
  μₗ := precompμ d F
  μₗ_naturality_left := precompμ_naturality_left d F
  μₗ_naturality_right c {_ _} g := precompμ_naturality_right d F c g
  μₗ_associativity := precompμ_assoc d F
  μₗ_unitality := precompμ_unit d F

/-- A module functor after the right action of an object, as a linear functor. -/
@[instance_reducible]
noncomputable def precompLeftLinear (d : D) (F : CocontinuousModuleFunctor k C M L) :
    (MonoidalRightAction.actionRight M d ⋙ F.obj.functor).LeftLinear C :=
  letI := precompLaxLeftLinear d F
  leftLinearOfIsIsoμ _ fun c m ↦ inferInstanceAs
    (IsIso (μₗ F.obj.functor c (m ⊙ᵣ d) ≫
      F.obj.functor.map (BimoduleCategory.middle k c m d).inv))

variable [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [BimoduleCategory k C D M] in
theorem isCocontinuousLinear_precomp {d : D} (hd : IsRightExactLinear k
      (MonoidalRightAction.actionRight M (C := D) d))
    (F : CocontinuousModuleFunctor k C M L) :
    IsCocontinuousLinear k (MonoidalRightAction.actionRight M d ⋙ F.obj.functor) := by
  obtain ⟨_, _, -⟩ := hd
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A module functor after the right action of an object. -/
noncomputable def precomp (d : D) (F : CocontinuousModuleFunctor k C M L) :
    CocontinuousModuleFunctor k C M L :=
  letI := precompLeftLinear d F
  of (MonoidalRightAction.actionRight M d ⋙ F.obj.functor)
    (isCocontinuousLinear_precomp (BimoduleCategory.right_actionRight (C := C) d) F)

/-- The right action of `D` on `M`, before module functors, is a left action on module functors. -/
noncomputable instance precompActionStruct :
    MonoidalLeftActionStruct D (CocontinuousModuleFunctor k C M L) where
  actionObj := precomp
  actionHomLeft {d d'} f F := homMk
    { app := fun m ↦ F.obj.functor.map (m ⊴ᵣ f)
      naturality := fun m m' g ↦ by
        exact (F.obj.functor.map_comp _ _).symm.trans ((congrArg F.obj.functor.map
          (MonoidalRightAction.action_exchange g f).symm).trans (F.obj.functor.map_comp _ _)) }
    fun c m ↦ precompμ_actionHomLeft f F c m
  actionHomRight d {F G} α := homMk
    { app := fun m ↦ app α (m ⊙ᵣ d)
      naturality := fun m m' g ↦ α.hom.natTrans.naturality (g ⊵ᵣ d) }
    fun c m ↦ precompμ_app d α c m
  actionAssocIso d d' F := isoMk
    (NatIso.ofComponents (fun m ↦ F.obj.functor.mapIso (αᵣ m d d')) fun {m m'} g ↦ by
      exact (F.obj.functor.map_comp _ _).symm.trans ((congrArg F.obj.functor.map (by
        change g ⊵ᵣ (d ⊗ d') ≫ (αᵣ m' d d').hom = (αᵣ m d d').hom ≫ (g ⊵ᵣ d) ⊵ᵣ d'
        rw [MonoidalRightAction.actionHomLeft_tensor]
        simp)).trans (F.obj.functor.map_comp _ _)))
    fun c m ↦ (precompμ_actionAssoc d d' F c m).trans (by rfl)
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun m ↦ F.obj.functor.mapIso (ρᵣ m)) fun {m m'} g ↦ by
      exact (F.obj.functor.map_comp _ _).symm.trans ((congrArg F.obj.functor.map
        (MonoidalRightAction.actionUnitIso_hom_naturality g).symm).trans
          (F.obj.functor.map_comp _ _)))
    fun c m ↦ precompμ_actionUnit F c m

/-- The left action of `D` on module functors out of a `C`-`D`-bimodule category. -/
noncomputable instance precompAction :
    MonoidalLeftAction D (CocontinuousModuleFunctor k C M L) where
  actionHom_def _ _ := rfl
  actionHomRight_id d F := hom_ext fun m ↦ rfl
  id_actionHomLeft d F := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ 𝟙 d) = 𝟙 _
    rw [MonoidalRightAction.actionHomRight_id]
    exact F.obj.functor.map_id _
  actionHom_comp {d d' d'' F G H} f₁ f₂ g₁ g₂ := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ (f₁ ≫ f₂)) ≫ app g₁ (m ⊙ᵣ d'') ≫ app g₂ (m ⊙ᵣ d'') =
      (F.obj.functor.map (m ⊴ᵣ f₁) ≫ app g₁ (m ⊙ᵣ d')) ≫
        G.obj.functor.map (m ⊴ᵣ f₂) ≫ app g₂ (m ⊙ᵣ d'')
    rw [MonoidalRightAction.actionHomRight_comp, Functor.map_comp, Category.assoc, Category.assoc,
      g₁.hom.natTrans.naturality_assoc]
  actionAssocIso_hom_naturality {d₁ d₂ d₃ d₄ F G} f g h := hom_ext fun m ↦ by
    change (F.obj.functor.map (m ⊴ᵣ (f ⊗ₘ g)) ≫ app h (m ⊙ᵣ (d₂ ⊗ d₄))) ≫
        G.obj.functor.map (αᵣ m d₂ d₄).hom =
      F.obj.functor.map (αᵣ m d₁ d₃).hom ≫ F.obj.functor.map ((m ⊴ᵣ f) ⊵ᵣ d₃) ≫
        F.obj.functor.map ((m ⊙ᵣ d₂) ⊴ᵣ g) ≫ app h ((m ⊙ᵣ d₂) ⊙ᵣ d₄)
    rw [Category.assoc, ← h.hom.natTrans.naturality, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    congr 2
    simpa [MonoidalRightAction.actionHom_def] using
      MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 m) f g
  actionUnitIso_hom_naturality {F G} g := hom_ext fun m ↦ by
    change F.obj.functor.map (ρᵣ m).hom ≫ app g m =
      app g (m ⊙ᵣ 𝟙_ D) ≫ G.obj.functor.map (ρᵣ m).hom
    exact g.hom.natTrans.naturality _
  whiskerLeft_actionHomLeft d {d' d''} f F := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ (d ◁ f)) = F.obj.functor.map (αᵣ m d d').hom ≫
      F.obj.functor.map ((m ⊙ᵣ d) ⊴ᵣ f) ≫ F.obj.functor.map (αᵣ m d d'').inv
    rw [MonoidalRightAction.whiskerRight_actionHomLeft, Functor.map_comp, Functor.map_comp]
  whiskerRight_actionHomLeft {d d'} d'' f F := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ (f ▷ d'')) = F.obj.functor.map (αᵣ m d d'').hom ≫
      F.obj.functor.map ((m ⊴ᵣ f) ⊵ᵣ d'') ≫ F.obj.functor.map (αᵣ m d' d'').inv
    rw [MonoidalRightAction.actionHomRight_whiskerRight, Functor.map_comp, Functor.map_comp]
  associator_actionHom d₁ d₂ d₃ F := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ (α_ d₁ d₂ d₃).hom) ≫
        F.obj.functor.map (αᵣ m d₁ (d₂ ⊗ d₃)).hom ≫
          F.obj.functor.map (αᵣ (m ⊙ᵣ d₁) d₂ d₃).hom =
      F.obj.functor.map (αᵣ m (d₁ ⊗ d₂) d₃).hom ≫
        F.obj.functor.map ((αᵣ m d₁ d₂).hom ⊵ᵣ d₃)
    rw [← Functor.map_comp, ← Functor.map_comp, MonoidalRightAction.actionHom_associator,
      Functor.map_comp]
  leftUnitor_actionHom d F := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ (λ_ d).hom) =
      F.obj.functor.map (αᵣ m (𝟙_ D) d).hom ≫ F.obj.functor.map ((ρᵣ m).hom ⊵ᵣ d)
    rw [MonoidalRightAction.actionHom_leftUnitor, Functor.map_comp]
  rightUnitor_actionHom d F := hom_ext fun m ↦ by
    change F.obj.functor.map (m ⊴ᵣ (ρ_ d).hom) =
      F.obj.functor.map (αᵣ m d (𝟙_ D)).hom ≫ F.obj.functor.map (ρᵣ (m ⊙ᵣ d)).hom
    rw [MonoidalRightAction.actionHom_rightUnitor, Functor.map_comp]

end Precomp

section Postcomp

variable [MonoidalRightAction E L] [BimoduleCategory k C E L]

/-- The lineator of a module functor followed by the right action of an object. -/
def postcompμ (e : E) (F : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    c ⊙ₗ (F.obj.functor.obj m ⊙ᵣ e) ⟶ F.obj.functor.obj (c ⊙ₗ m) ⊙ᵣ e :=
  (BimoduleCategory.middle k c (F.obj.functor.obj m) e).inv ≫ μₗ F.obj.functor c m ⊵ᵣ e

theorem postcompμ_naturality_left (e : E) (F : CocontinuousModuleFunctor k C M L) {c c' : C}
    (f : c ⟶ c') (m : M) :
    f ⊵ₗ (F.obj.functor.obj m ⊙ᵣ e) ≫ postcompμ e F c' m =
      postcompμ e F c m ≫ F.obj.functor.map (f ⊵ₗ m) ⊵ᵣ e := by
  rw [postcompμ, postcompμ, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← μₗ_naturality_left, MonoidalRightAction.comp_actionHomLeft, ← cancel_epi
      (BimoduleCategory.middle k c (F.obj.functor.obj m) e).hom,
    ← reassoc_of% BimoduleCategory.middle_naturality_left (k := k) f (F.obj.functor.obj m) e]
  simp

theorem postcompμ_naturality_right (e : E) (F : CocontinuousModuleFunctor k C M L) (c : C)
    {m m' : M} (g : m ⟶ m') :
    c ⊴ₗ (F.obj.functor.map g ⊵ᵣ e) ≫ postcompμ e F c m' =
      postcompμ e F c m ≫ F.obj.functor.map (c ⊴ₗ g) ⊵ᵣ e := by
  rw [postcompμ, postcompμ, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← μₗ_naturality_right, MonoidalRightAction.comp_actionHomLeft, ← cancel_epi
      (BimoduleCategory.middle k c (F.obj.functor.obj m) e).hom,
    ← reassoc_of% BimoduleCategory.middle_naturality (k := k) c (F.obj.functor.map g) e]
  simp

theorem postcompμ_assoc (e : E) (F : CocontinuousModuleFunctor k C M L) (c c' : C) (m : M) :
    postcompμ e F (c ⊗ c') m ≫ F.obj.functor.map (αₗ c c' m).hom ⊵ᵣ e =
      (αₗ c c' (F.obj.functor.obj m ⊙ᵣ e)).hom ≫ c ⊴ₗ postcompμ e F c' m ≫
        postcompμ e F c (c' ⊙ₗ m) := by
  have h : c ⊴ₗ (μₗ F.obj.functor c' m ⊵ᵣ e) ≫
      (BimoduleCategory.middle k c (F.obj.functor.obj (c' ⊙ₗ m)) e).inv =
      (BimoduleCategory.middle k c (c' ⊙ₗ F.obj.functor.obj m) e).inv ≫
        (c ⊴ₗ μₗ F.obj.functor c' m) ⊵ᵣ e := by
    rw [Iso.eq_inv_comp,
      ← reassoc_of% BimoduleCategory.middle_naturality (k := k) c (μₗ F.obj.functor c' m) e]
    simp
  rw [postcompμ, postcompμ, postcompμ, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    μₗ_associativity, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    reassoc_of% h, Iso.inv_comp_eq,
    reassoc_of% BimoduleCategory.pentagon_left (k := k) c c' (F.obj.functor.obj m) e]
  simp

theorem postcompμ_unit (e : E) (F : CocontinuousModuleFunctor k C M L) (m : M) :
    (λₗ (F.obj.functor.obj m ⊙ᵣ e)).hom =
      postcompμ e F (𝟙_ C) m ≫ F.obj.functor.map (λₗ m).hom ⊵ᵣ e := by
  rw [postcompμ, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, ← μₗ_unitality,
    Iso.eq_inv_comp, BimoduleCategory.triangle_left]

theorem postcompμ_actionHomRight {e e' : E} (f : e ⟶ e') (F : CocontinuousModuleFunctor k C M L)
    (c : C) (m : M) :
    postcompμ e F c m ≫ F.obj.functor.obj (c ⊙ₗ m) ⊴ᵣ f =
      c ⊴ₗ (F.obj.functor.obj m ⊴ᵣ f) ≫ postcompμ e' F c m := by
  rw [postcompμ, postcompμ, Category.assoc, ← MonoidalRightAction.action_exchange,
    Iso.inv_comp_eq,
    ← reassoc_of% BimoduleCategory.middle_naturality_right (k := k) c (F.obj.functor.obj m) f]
  simp

theorem postcompμ_app (e : E) {F G : CocontinuousModuleFunctor k C M L} (α : F ⟶ G) (c : C)
    (m : M) : postcompμ e F c m ≫ app α (c ⊙ₗ m) ⊵ᵣ e =
      c ⊴ₗ (app α m ⊵ᵣ e) ≫ postcompμ e G c m := by
  rw [postcompμ, postcompμ, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, app_μₗ,
    MonoidalRightAction.comp_actionHomLeft, Iso.inv_comp_eq,
    ← reassoc_of% BimoduleCategory.middle_naturality (k := k) c (app α m) e]
  simp

theorem postcompμ_actionAssoc (e e' : E) (F : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    postcompμ (e ⊗ e') F c m ≫ (αᵣ (F.obj.functor.obj (c ⊙ₗ m)) e e').hom =
      c ⊴ₗ (αᵣ (F.obj.functor.obj m) e e').hom ≫
        (BimoduleCategory.middle k c (F.obj.functor.obj m ⊙ᵣ e) e').inv ≫
          postcompμ e F c m ⊵ᵣ e' := by
  rw [postcompμ, postcompμ, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_comp_eq,
    reassoc_of% BimoduleCategory.pentagon_right (k := k) c (F.obj.functor.obj m) e e']
  simp [← MonoidalRightAction.comp_actionHomLeft_assoc]

theorem postcompμ_actionUnit (F : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    postcompμ (𝟙_ E) F c m ≫ (ρᵣ (F.obj.functor.obj (c ⊙ₗ m))).hom =
      c ⊴ₗ (ρᵣ (F.obj.functor.obj m)).hom ≫ μₗ F.obj.functor c m := by
  rw [postcompμ, Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
    Iso.inv_comp_eq, reassoc_of% BimoduleCategory.triangle_right (k := k) c (F.obj.functor.obj m)]

/-- A module functor followed by the right action of an object, as a lax linear functor. -/
@[instance_reducible]
def postcompLaxLeftLinear (e : E) (F : CocontinuousModuleFunctor k C M L) :
    (F.obj.functor ⋙ MonoidalRightAction.actionRight L e).LaxLeftLinear C where
  μₗ := postcompμ e F
  μₗ_naturality_left := postcompμ_naturality_left e F
  μₗ_naturality_right c {_ _} g := postcompμ_naturality_right e F c g
  μₗ_associativity := postcompμ_assoc e F
  μₗ_unitality := postcompμ_unit e F

/-- A module functor followed by the right action of an object, as a linear functor. -/
@[instance_reducible]
noncomputable def postcompLeftLinear (e : E) (F : CocontinuousModuleFunctor k C M L) :
    (F.obj.functor ⋙ MonoidalRightAction.actionRight L e).LeftLinear C :=
  letI := postcompLaxLeftLinear e F
  leftLinearOfIsIsoμ _ fun c m ↦ inferInstanceAs
    (IsIso ((BimoduleCategory.middle k c (F.obj.functor.obj m) e).inv ≫
      μₗ F.obj.functor c m ⊵ᵣ e))

variable [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]

omit [Preadditive C] [Linear k C] [Preadditive E] [Linear k E] [BimoduleCategory k C E L] in
theorem isCocontinuousLinear_postcomp {e : E} (he : IsRightExactLinear k
      (MonoidalRightAction.actionRight L (C := E) e))
    (F : CocontinuousModuleFunctor k C M L) :
    IsCocontinuousLinear k (F.obj.functor ⋙ MonoidalRightAction.actionRight L e) := by
  obtain ⟨_, _, -⟩ := he
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A module functor followed by the right action of an object. -/
noncomputable def postcomp (F : CocontinuousModuleFunctor k C M L) (e : E) :
    CocontinuousModuleFunctor k C M L :=
  letI := postcompLeftLinear e F
  of (F.obj.functor ⋙ MonoidalRightAction.actionRight L e)
    (isCocontinuousLinear_postcomp (BimoduleCategory.right_actionRight (C := C) e) F)

/-- The right action of `E` on `L`, after module functors, as a right action on module functors. -/
noncomputable instance postcompActionStruct :
    MonoidalRightActionStruct E (CocontinuousModuleFunctor k C M L) where
  actionObj := postcomp
  actionHomRight F {e e'} f := homMk
    { app := fun m ↦ F.obj.functor.obj m ⊴ᵣ f
      naturality := fun _ _ g ↦
        (MonoidalRightAction.action_exchange (F.obj.functor.map g) f).symm }
    fun c m ↦ postcompμ_actionHomRight f F c m
  actionHomLeft {F G} α e := homMk
    { app := fun m ↦ app α m ⊵ᵣ e
      naturality := fun m m' g ↦ (MonoidalRightAction.comp_actionHomLeft _ _ e).symm.trans
        ((congrArg (· ⊵ᵣ e) (α.hom.natTrans.naturality g)).trans
          (MonoidalRightAction.comp_actionHomLeft _ _ e)) }
    fun c m ↦ postcompμ_app e α c m
  actionAssocIso F e e' := isoMk
    (NatIso.ofComponents (fun m ↦ αᵣ (F.obj.functor.obj m) e e') fun {m m'} g ↦ by
      change F.obj.functor.map g ⊵ᵣ (e ⊗ e') ≫ (αᵣ (F.obj.functor.obj m') e e').hom =
        (αᵣ (F.obj.functor.obj m) e e').hom ≫ (F.obj.functor.map g ⊵ᵣ e) ⊵ᵣ e'
      rw [MonoidalRightAction.actionHomLeft_tensor]
      simp)
    fun c m ↦ postcompμ_actionAssoc e e' F c m
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun m ↦ ρᵣ (F.obj.functor.obj m)) fun {m m'} g ↦
      (MonoidalRightAction.actionUnitIso_hom_naturality (F.obj.functor.map g)).symm)
    fun c m ↦ postcompμ_actionUnit F c m

/-- The right action of `E` on module functors into a `C`-`E`-bimodule category. -/
noncomputable instance postcompAction :
    MonoidalRightAction E (CocontinuousModuleFunctor k C M L) where
  actionHom_def _ _ := rfl
  actionHomRight_id e F := hom_ext fun m ↦ MonoidalRightAction.actionHomRight_id e _
  id_actionHomLeft e F := hom_ext fun m ↦ MonoidalRightAction.id_actionHomLeft e _
  actionHom_comp {e e' e'' F G H} f₁ f₂ g₁ g₂ := hom_ext fun m ↦ by
    change (app f₁ m ≫ app f₂ m) ⊵ᵣ e ≫ H.obj.functor.obj m ⊴ᵣ (g₁ ≫ g₂) =
      (app f₁ m ⊵ᵣ e ≫ G.obj.functor.obj m ⊴ᵣ g₁) ≫ app f₂ m ⊵ᵣ e' ≫ H.obj.functor.obj m ⊴ᵣ g₂
    simp only [← MonoidalRightAction.actionHom_def, ← MonoidalRightAction.actionHom_comp]
  actionAssocIso_hom_naturality {F G e₁ e₂ e₃ e₄} f g h := hom_ext fun m ↦ by
    change (app f m ⊵ᵣ (e₁ ⊗ e₃) ≫ G.obj.functor.obj m ⊴ᵣ (g ⊗ₘ h)) ≫
        (αᵣ (G.obj.functor.obj m) e₂ e₄).hom =
      (αᵣ (F.obj.functor.obj m) e₁ e₃).hom ≫
        (app f m ⊵ᵣ e₁ ≫ G.obj.functor.obj m ⊴ᵣ g) ⊵ᵣ e₃ ≫ (G.obj.functor.obj m ⊙ᵣ e₂) ⊴ᵣ h
    simp only [← MonoidalRightAction.actionHom_def,
      MonoidalRightAction.actionAssocIso_hom_naturality]
  actionUnitIso_hom_naturality {F G} g := hom_ext fun m ↦
    MonoidalRightAction.actionUnitIso_hom_naturality (app g m)
  actionHomRight_whiskerRight f e F := hom_ext fun m ↦
    MonoidalRightAction.actionHomRight_whiskerRight f e _
  whiskerRight_actionHomLeft e {_ _} f F := hom_ext fun m ↦
    MonoidalRightAction.whiskerRight_actionHomLeft e f _
  actionHom_associator e₁ e₂ e₃ F := hom_ext fun m ↦
    MonoidalRightAction.actionHom_associator e₁ e₂ e₃ _
  actionHom_leftUnitor e F := hom_ext fun m ↦ MonoidalRightAction.actionHom_leftUnitor e _
  actionHom_rightUnitor e F := hom_ext fun m ↦ MonoidalRightAction.actionHom_rightUnitor e _

end Postcomp

section Middle

variable [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]

/-- The two actions on module functors commute. -/
noncomputable def middleIso (d : D) (F : CocontinuousModuleFunctor k C M L) (e : E) :
    (d ⊙ₗ F) ⊙ᵣ e ≅ d ⊙ₗ (F ⊙ᵣ e) :=
  isoMk (Iso.refl (MonoidalRightAction.actionRight M d ⋙ F.obj.functor ⋙
      MonoidalRightAction.actionRight L e)) fun c m ↦ by
    change ((BimoduleCategory.middle k c (F.obj.functor.obj (m ⊙ᵣ d)) e).inv ≫
        precompμ d F c m ⊵ᵣ e) ≫ 𝟙 _ = c ⊴ₗ 𝟙 _ ≫
      postcompμ e F c (m ⊙ᵣ d) ≫
        F.obj.functor.map (BimoduleCategory.middle k c m d).inv ⊵ᵣ e
    rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp, precompμ,
      postcompμ, Category.assoc, MonoidalRightAction.comp_actionHomLeft]

end Middle

end Canon.CocontinuousModuleFunctor
