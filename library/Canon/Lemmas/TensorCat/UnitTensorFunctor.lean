import Canon.Lemmas.TensorCat.TensorFunctorModels
import Canon.TensorCat.RightModule.TensorFunctor

/-!
# Tensoring modules over the unit

Modules over the unit are objects, every presentation of a bimodule over two units is tensoring
with its object, and every module functor between them is of this kind.

* `TensorCat.UnitTensorFunctor.presentation`: the presentation of an object.
* `TensorCat.UnitTensorFunctor.isIso_proj`: the projections of any presentation are isomorphisms.
* `TensorCat.UnitTensorFunctor.ofFunctor`: a module functor is tensoring with its value at the unit.
-/

universe v u

namespace TensorCat.UnitTensorFunctor

open CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction TensorFunctorModels
open Functor.OplaxLeftLinear Functor.LaxLeftLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem act_eq (M : RightMod (𝟙_ C)) : M.act = (ρ_ M.X).hom := by
  have h : M.X ◁ 𝟙 (𝟙_ C) ≫ M.act = (ρ_ M.X).hom := M.act_one
  rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

/-- A morphism between modules over the unit. -/
def hom {M N : RightMod (𝟙_ C)} (f : M.X ⟶ N.X) : M ⟶ N :=
  ⟨f, by rw [act_eq, act_eq, rightUnitor_naturality]⟩

/-- An isomorphism between modules over the unit. -/
@[simps]
def iso {M N : RightMod (𝟙_ C)} (e : M.X ≅ N.X) : M ≅ N where
  hom := hom e.hom
  inv := hom e.inv
  hom_inv_id := RightMod.hom_ext e.hom_inv_id
  inv_hom_id := RightMod.hom_ext e.inv_hom_id

/-- The unit as a module over itself. -/
abbrev unit : RightMod (𝟙_ C) where
  X := 𝟙_ C
  act := (ρ_ (𝟙_ C)).hom
  act_one := by simp
  act_mul := by simp [unitors_equal]

theorem bimodule_actLeft {B X : C} [MonObj B] (P : BimoduleStructure (𝟙_ C) B X) :
    P.actLeft = (λ_ X).hom := by
  have h : 𝟙 (𝟙_ C) ▷ X ≫ P.actLeft = (λ_ X).hom := P.one_actLeft
  rwa [id_whiskerRight, Category.id_comp] at h

/-- Tensoring with the object is a presentation of a bimodule over two units. -/
def presentation {X : C} (P : BimoduleStructure (𝟙_ C) (𝟙_ C) X) :
    RightMod.TensorFunctor P where
  functor := tensorRightFunctor X
  leftLinear := tensorRightLeftLinear X
  proj N := 𝟙 (N.X ⊗ X)
  proj_natural f := (Category.comp_id _).trans (Category.id_comp _).symm
  condition N := by
    change N.act ▷ X ≫ 𝟙 _ = ((α_ N.X (𝟙_ C) X).hom ≫ N.X ◁ P.actLeft) ≫ 𝟙 _
    rw [act_eq, bimodule_actLeft]
    simp
  isCoequalizer N :=
    ⟨Cofork.IsColimit.mk _ (fun s => s.π) (fun s => Category.id_comp _)
      fun s m hm => (Category.id_comp m).symm.trans hm⟩
  proj_act N := by
    have h : P.actRight = (ρ_ X).hom := by
      have h : X ◁ 𝟙 (𝟙_ C) ≫ P.actRight = (ρ_ X).hom := P.actRight_one
      rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    change 𝟙 (N.X ⊗ X) ▷ 𝟙_ C ≫ (ρ_ (N.X ⊗ X)).hom =
      (α_ N.X X (𝟙_ C)).hom ≫ N.X ◁ P.actRight ≫ 𝟙 _
    rw [h]
    simp
  proj_lineator c N := by
    change 𝟙 _ ≫ (α_ c N.X X).hom = (α_ c N.X X).hom ≫ c ◁ 𝟙 _
    simp

theorem isIso_proj {X G : C} [MonObj G] {P : BimoduleStructure (𝟙_ C) G X}
    (S : RightMod.TensorFunctor P) (N : RightMod (𝟙_ C)) : IsIso (S.proj N) := by
  obtain ⟨hc⟩ := S.isCoequalizer N
  have hq : N.act ▷ X ≫ 𝟙 (N.X ⊗ X) = ((α_ N.X (𝟙_ C) X).hom ≫ N.X ◁ P.actLeft) ≫ 𝟙 _ := by
    rw [act_eq, bimodule_actLeft]
    simp
  have hid : IsColimit (Cofork.ofπ (𝟙 (N.X ⊗ X)) hq) :=
    Cofork.IsColimit.mk _ (fun s => s.π) (fun s => Category.id_comp _)
      fun s m hm => (Category.id_comp m).symm.trans hm
  have h : 𝟙 (N.X ⊗ X) ≫ (hid.coconePointUniqueUpToIso hc).hom = S.proj N :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hid hc WalkingParallelPair.one
  rw [← h, Category.id_comp]
  infer_instance

section Functor

variable (G : RightMod (𝟙_ C) ⥤ RightMod (𝟙_ C)) [G.LeftLinear C]

/-- A module is the action of its object on the unit. -/
def actUnitIso (N : RightMod (𝟙_ C)) : N.X ⊙ₗ (unit : RightMod (𝟙_ C)) ≅ N :=
  iso (ρ_ N.X)

/-- A module functor is tensoring with its value at the unit. -/
noncomputable def ofFunctor : tensorRightFunctor (G.obj unit).X ≅ G :=
  NatIso.ofComponents
    (fun N => iso (M := tensorRightObj (G.obj unit).X N) (N := N.X ⊙ₗ G.obj unit)
        (Iso.refl (N.X ⊗ (G.obj unit).X)) ≪≫
      Functor.LeftLinear.μₗIso G N.X unit ≪≫ G.mapIso (actUnitIso N))
    fun {N N'} f => by
      apply RightMod.hom_ext
      change (f.1 ▷ (G.obj unit).X) ≫ 𝟙 _ ≫ (μₗ G N'.X unit).1 ≫ (G.map (actUnitIso N').hom).1 =
        (𝟙 _ ≫ (μₗ G N.X unit).1 ≫ (G.map (actUnitIso N).hom).1) ≫ (G.map f).1
      simp only [Category.id_comp, Category.assoc]
      have h1 := congrArg Subtype.val (μₗ_naturality_left G f.1 (unit : RightMod (𝟙_ C)))
      change f.1 ▷ (G.obj unit).X ≫ (μₗ G N'.X unit).1 =
        (μₗ G N.X unit).1 ≫ (G.map (f.1 ⊵ₗ (unit : RightMod (𝟙_ C)))).1 at h1
      have h2 : (f.1 ⊵ₗ (unit : RightMod (𝟙_ C))) ≫ (actUnitIso N').hom =
          (actUnitIso N).hom ≫ f := RightMod.hom_ext (rightUnitor_naturality f.1)
      have h3 := congrArg (fun t => (G.map t).1) h2
      simp only [Functor.map_comp] at h3
      rw [reassoc_of% h1]
      exact congrArg ((μₗ G N.X unit).1 ≫ ·) h3

theorem ofFunctor_linear (c : C) (N : RightMod (𝟙_ C)) :
    δₗ (tensorRightFunctor (G.obj unit).X) c N ≫ c ⊴ₗ (ofFunctor G).hom.app N =
      (ofFunctor G).hom.app (c ⊙ₗ N) ≫ δₗ G c N := by
  rw [← cancel_mono (μₗ G c N), Category.assoc, Category.assoc,
    Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
  apply RightMod.hom_ext
  change (α_ c N.X (G.obj unit).X).hom ≫
      c ◁ (𝟙 _ ≫ (μₗ G N.X unit).1 ≫ (G.map (actUnitIso N).hom).1) ≫ (μₗ G c N).1 =
    𝟙 _ ≫ (μₗ G (c ⊗ N.X) unit).1 ≫ (G.map (actUnitIso (c ⊙ₗ N)).hom).1
  simp only [Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h1 := congrArg Subtype.val (μₗ_naturality_right G c (actUnitIso N).hom)
  change c ◁ (G.map (actUnitIso N).hom).1 ≫ (μₗ G c N).1 =
    (μₗ G c (N.X ⊙ₗ (unit : RightMod (𝟙_ C)))).1 ≫ (G.map (c ⊴ₗ (actUnitIso N).hom)).1 at h1
  have h2 := congrArg Subtype.val (μₗ_associativity G c N.X (unit : RightMod (𝟙_ C)))
  change (μₗ G (c ⊗ N.X) unit).1 ≫ (G.map (αₗ c N.X (unit : RightMod (𝟙_ C))).hom).1 =
    (α_ c N.X (G.obj unit).X).hom ≫ c ◁ (μₗ G N.X unit).1 ≫
      (μₗ G c (N.X ⊙ₗ (unit : RightMod (𝟙_ C)))).1 at h2
  rw [h1, ← reassoc_of% h2]
  have h3 : (αₗ c N.X (unit : RightMod (𝟙_ C))).hom ≫ c ⊴ₗ (actUnitIso N).hom =
      (actUnitIso (c ⊙ₗ N)).hom := RightMod.hom_ext (rightUnitor_tensor_hom c N.X).symm
  rw [← h3, Functor.map_comp]
  rfl

end Functor

section Morphisms

variable {P P' : C} {p : BimoduleStructure (𝟙_ C) (𝟙_ C) P}
  {p' : BimoduleStructure (𝟙_ C) (𝟙_ C) P'} (S : RightMod.TensorFunctor p)
  (S' : RightMod.TensorFunctor p')

/-- The natural transformation of a morphism of objects. -/
noncomputable def ofHom (f : P ⟶ P') : S.functor ⟶ S'.functor where
  app N := haveI := isIso_proj S N; hom (inv (S.proj N) ≫ N.X ◁ f ≫ S'.proj N)
  naturality {N N'} g := by
    have := isIso_proj S N
    have := isIso_proj S N'
    apply RightMod.hom_ext
    change (S.functor.map g).1 ≫ inv (S.proj N') ≫ N'.X ◁ f ≫ S'.proj N' =
      (inv (S.proj N) ≫ N.X ◁ f ≫ S'.proj N) ≫ (S'.functor.map g).1
    rw [← cancel_epi (S.proj N), ← reassoc_of% (S.proj_natural g)]
    simp [S'.proj_natural g, ← whisker_exchange_assoc]

theorem proj_ofHom (f : P ⟶ P') (N : RightMod (𝟙_ C)) :
    S.proj N ≫ ((ofHom S S' f).app N).1 = N.X ◁ f ≫ S'.proj N := by
  have := isIso_proj S N
  exact IsIso.hom_inv_id_assoc (S.proj N) _

theorem ofHom_linear (f : P ⟶ P') (c : C) (N : RightMod (𝟙_ C)) :
    δₗ S.functor c N ≫ c ⊴ₗ (ofHom S S' f).app N =
      (ofHom S S' f).app (c ⊙ₗ N) ≫ δₗ S'.functor c N := by
  have := isIso_proj S (c ⊙ₗ N)
  apply RightMod.hom_ext
  rw [← cancel_epi (S.proj (c ⊙ₗ N))]
  change S.proj (c ⊙ₗ N) ≫ (δₗ S.functor c N).1 ≫ c ◁ ((ofHom S S' f).app N).1 =
    S.proj (c ⊙ₗ N) ≫ ((ofHom S S' f).app (c ⊙ₗ N)).1 ≫ (δₗ S'.functor c N).1
  rw [reassoc_of% (S.proj_lineator c N), reassoc_of% (proj_ofHom S S' f (c ⊙ₗ N)),
    S'.proj_lineator, ← MonoidalCategory.whiskerLeft_comp, proj_ofHom,
    MonoidalCategory.whiskerLeft_comp]
  exact (associator_naturality_right_assoc c N.X f _).symm

theorem existsUnique_hom (τ : S.functor ⟶ S'.functor)
    (hτ : ∀ (c : C) (N : RightMod (𝟙_ C)), δₗ S.functor c N ≫ c ⊴ₗ τ.app N =
      τ.app (c ⊙ₗ N) ≫ δₗ S'.functor c N) :
    ∃! f : P ⟶ P', ∀ N : RightMod (𝟙_ C), S.proj N ≫ (τ.app N).1 = N.X ◁ f ≫ S'.proj N := by
  have hS := isIso_proj S' (unit : RightMod (𝟙_ C))
  refine ⟨(λ_ P).inv ≫ S.proj unit ≫ (τ.app unit).1 ≫ inv (S'.proj unit) ≫ (λ_ P').hom,
    fun N => ?_, fun f hf => ?_⟩
  · let U : RightMod (𝟙_ C) := unit
    let f : P ⟶ P' := (λ_ P).inv ≫ S.proj U ≫ (τ.app U).1 ≫ inv (S'.proj U) ≫ (λ_ P').hom
    have hU : S.proj U ≫ (τ.app U).1 = 𝟙_ C ◁ f ≫ S'.proj U := by
      simp [f, U]
    let i : N.X ⊙ₗ U ⟶ N := (actUnitIso N).hom
    have hl := congrArg Subtype.val (hτ N.X U)
    change (δₗ S.functor N.X U).1 ≫ N.X ◁ (τ.app U).1 =
      (τ.app (N.X ⊙ₗ U)).1 ≫ (δₗ S'.functor N.X U).1 at hl
    have h1 : S.proj (N.X ⊙ₗ U) ≫ (τ.app (N.X ⊙ₗ U)).1 =
        (N.X ⊗ 𝟙_ C) ◁ f ≫ S'.proj (N.X ⊙ₗ U) := by
      have hd : IsIso (δₗ S'.functor N.X U) := inferInstance
      have hm : Mono (δₗ S'.functor N.X U).1 :=
        ⟨fun a b hab => by
          have := congrArg (fun t => t ≫ (inv (δₗ S'.functor N.X U)).1) hab
          simpa only [Category.assoc, ← RightMod.comp_val, IsIso.hom_inv_id, RightMod.id_val,
            Category.comp_id] using this⟩
      rw [← cancel_mono (δₗ S'.functor N.X U).1, Category.assoc, Category.assoc, ← hl,
        reassoc_of% (S.proj_lineator N.X U), S'.proj_lineator, ← MonoidalCategory.whiskerLeft_comp,
        hU, MonoidalCategory.whiskerLeft_comp]
      exact (associator_naturality_right_assoc N.X (𝟙_ C) f _).symm
    have hn := congrArg Subtype.val (τ.naturality i)
    change (S.functor.map i).1 ≫ (τ.app N).1 =
      (τ.app (N.X ⊙ₗ U)).1 ≫ (S'.functor.map i).1 at hn
    have : IsIso i.1 := inferInstanceAs (IsIso (ρ_ N.X).hom)
    rw [← cancel_epi (i.1 ▷ P), reassoc_of% (S.proj_natural i), hn, reassoc_of% h1,
      ← S'.proj_natural i, whisker_exchange_assoc]
  · have h := hf unit
    change S.proj unit ≫ (τ.app unit).1 = 𝟙_ C ◁ f ≫ S'.proj unit at h
    rw [reassoc_of% h]
    simp

end Morphisms

end TensorCat.UnitTensorFunctor
