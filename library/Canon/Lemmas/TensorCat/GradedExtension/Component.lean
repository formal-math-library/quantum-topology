/-
The components of a graded extension as bimodule categories.
-/
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.TC.Bicategory

/-!
# The components of a graded extension

Each component of an extension `E` of `C` is a finite bimodule category over `C`, with the actions
of the whole extension.

* `TensorCat.GradedExtension.component`: the component of degree `g`.
* `TensorCat.GradedExtension.componentIncl`: its inclusion into the extension.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

theorem incl_obj_mem (c : C.carrier) : E.grading.component 1 (E.incl.obj c) :=
  (E.ι.obj c).property

theorem incl_tensor_mem (c : C.carrier) {g : G} {x : E.total.carrier}
    (hx : E.grading.component g x) : E.grading.component g (E.incl.obj c ⊗ x) := by
  simpa using E.grading.tensor_mem (E.incl_obj_mem c) hx

theorem tensor_incl_mem {g : G} {x : E.total.carrier} (hx : E.grading.component g x)
    (c : C.carrier) : E.grading.component g (x ⊗ E.incl.obj c) := by
  simpa using E.grading.tensor_mem hx (E.incl_obj_mem c)

theorem isStableUnderRetracts (g : G) : (E.grading.component g).IsStableUnderRetracts :=
  ⟨fun h hY => GradedFamily.of_retract _ E.grading.biproduct_mem E.grading.eq_zero_of_ne
    E.grading.exists_decomposition h.i h.r h.retract hY⟩

theorem preservesFiniteColimits_grading_ι (k : Type w) [Field k] {A : Type (w + 1)}
    [Category.{w} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [IsLocallyFinite k A]
    (γ : Grading G A) (g : G) : PreservesFiniteColimits (γ.component g).ι := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  have := γ.isClosedUnderIsomorphisms g
  have := γ.isClosedUnderKernels g
  have := γ.isClosedUnderCokernels g
  have : (γ.component g).ContainsZero := GradedFamily.containsZero _ γ.biproduct_mem g
  have : (γ.component g).IsClosedUnderFiniteProducts :=
    GradedFamily.isClosedUnderFiniteProducts _ γ.biproduct_mem g
  have := (γ.component g).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

theorem component_ι_isRightExactLinear (g : G) :
    IsRightExactLinear k (E.grading.component g).ι :=
  ⟨inferInstance, inferInstance, preservesFiniteColimits_grading_ι k E.grading g⟩

theorem isRightExactLinear_of_comp_component_ι {A : Type (w + 1)} [Category.{w} A]
    [Preadditive A] [Linear k A] {g : G} {F : A ⥤ (E.grading.component g).FullSubcategory}
    (h : IsRightExactLinear k (F ⋙ (E.grading.component g).ι)) : IsRightExactLinear k F := by
  obtain ⟨hadd, hlin, hcol⟩ := h
  exact ⟨⟨fun {_ _ f f'} => (E.grading.component g).hom_ext (hadd.map_add (f := f) (g := f'))⟩,
    ⟨fun f r => (E.grading.component g).hom_ext (hlin.map_smul f r)⟩,
    preservesFiniteColimits_of_reflects_of_preserves F (E.grading.component g).ι⟩

/-- The left action of `C` on a component. -/
@[instance_reducible]
def componentLeftAction (g : G) :
    MonoidalLeftAction C.carrier (E.grading.component g).FullSubcategory :=
  letI := E.leftAction
  { actionObj := fun c x => ⟨E.incl.obj c ⊗ x.obj, E.incl_tensor_mem c x.property⟩
    actionHomLeft := fun f x => ObjectProperty.homMk (f ⊵ₗ x.obj)
    actionHomRight := fun c {_ _} f => ObjectProperty.homMk (c ⊴ₗ f.hom)
    actionHom := fun f u => ObjectProperty.homMk (f ⊙ₗₘ u.hom)
    actionAssocIso := fun c c' x => ObjectProperty.isoMk _ (E.leftAction.actionAssocIso c c' x.obj)
    actionUnitIso := fun x => ObjectProperty.isoMk _ (E.leftAction.actionUnitIso x.obj)
    actionHom_def := fun f u => ObjectProperty.hom_ext _ (MonoidalLeftAction.actionHom_def f u.hom)
    actionHomRight_id := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.actionHomRight_id c x.obj)
    id_actionHomLeft := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.id_actionHomLeft c x.obj)
    actionHom_comp := fun f f' u u' =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.actionHom_comp f f' u.hom u'.hom)
    actionAssocIso_hom_naturality := fun f u v =>
      ObjectProperty.hom_ext _
        (MonoidalLeftAction.actionAssocIso_hom_naturality f u v.hom)
    actionUnitIso_hom_naturality := fun u =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.actionUnitIso_hom_naturality u.hom)
    whiskerLeft_actionHomLeft := fun c {_ _} f x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.whiskerLeft_actionHomLeft c f x.obj)
    whiskerRight_actionHomLeft := fun {_ _} c f x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.whiskerRight_actionHomLeft c f x.obj)
    associator_actionHom := fun c c' c'' x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.associator_actionHom c c' c'' x.obj)
    leftUnitor_actionHom := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.leftUnitor_actionHom c x.obj)
    rightUnitor_actionHom := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalLeftAction.rightUnitor_actionHom c x.obj) }

/-- The right action of `C` on a component. -/
@[instance_reducible]
def componentRightAction (g : G) :
    MonoidalRightAction C.carrier (E.grading.component g).FullSubcategory :=
  letI := E.rightAction
  { actionObj := fun x c => ⟨x.obj ⊗ E.incl.obj c, E.tensor_incl_mem x.property c⟩
    actionHomLeft := fun {_ _} f c => ObjectProperty.homMk (f.hom ⊵ᵣ c)
    actionHomRight := fun x {_ _} f => ObjectProperty.homMk (x.obj ⊴ᵣ f)
    actionHom := fun u f => ObjectProperty.homMk (u.hom ⊙ᵣₘ f)
    actionAssocIso := fun x c c' => ObjectProperty.isoMk _ (E.rightAction.actionAssocIso x.obj c c')
    actionUnitIso := fun x => ObjectProperty.isoMk _ (E.rightAction.actionUnitIso x.obj)
    actionHom_def := fun u f => ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_def u.hom f)
    actionHomRight_id := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionHomRight_id c x.obj)
    id_actionHomLeft := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.id_actionHomLeft c x.obj)
    actionHom_comp := fun u u' f f' =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_comp u.hom u'.hom f f')
    actionAssocIso_hom_naturality := fun u f v =>
      ObjectProperty.hom_ext _
        (MonoidalRightAction.actionAssocIso_hom_naturality u.hom f v)
    actionUnitIso_hom_naturality := fun u =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionUnitIso_hom_naturality u.hom)
    actionHomRight_whiskerRight := fun f c x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionHomRight_whiskerRight f c x.obj)
    whiskerRight_actionHomLeft := fun c {_ _} f x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.whiskerRight_actionHomLeft c f x.obj)
    actionHom_associator := fun c c' c'' x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_associator c c' c'' x.obj)
    actionHom_leftUnitor := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_leftUnitor c x.obj)
    actionHom_rightUnitor := fun c x =>
      ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_rightUnitor c x.obj) }

/-- The bimodule structure of a component. -/
@[instance_reducible]
def componentBimoduleCategory (g : G) :
    letI := E.componentLeftAction g; letI := E.componentRightAction g
    BimoduleCategory C.carrier C.carrier (E.grading.component g).FullSubcategory :=
  letI := E.componentLeftAction g
  letI := E.componentRightAction g
  { middleAssocIso := fun c x d =>
      ObjectProperty.isoMk _ (α_ (E.incl.obj c) x.obj (E.incl.obj d))
    middleAssocIso_hom_naturality := fun f u h => ObjectProperty.hom_ext _
      (E.toBimod.bimodule.middleAssocIso_hom_naturality f u.hom h)
    pentagon_left := fun c c' x d => ObjectProperty.hom_ext _
      (E.toBimod.bimodule.pentagon_left c c' x.obj d)
    pentagon_right := fun c x d d' => ObjectProperty.hom_ext _
      (E.toBimod.bimodule.pentagon_right c x.obj d d')
    triangle_left := fun x d => ObjectProperty.hom_ext _
      (E.toBimod.bimodule.triangle_left x.obj d)
    triangle_right := fun c x => ObjectProperty.hom_ext _
      (E.toBimod.bimodule.triangle_right c x.obj) }

theorem isFiniteAbelian_component (g : G) :
    IsFiniteAbelian k (E.grading.component g).FullSubcategory := by
  have := E.isFusion
  have := E.isStableUnderRetracts g
  have : (E.grading.component g).IsClosedUnderFiniteProducts :=
    GradedFamily.isClosedUnderFiniteProducts _ E.grading.biproduct_mem g
  exact SemisimpleAbelian.isFiniteAbelian_fullSubcategory k _

/-- The component of degree `g` of an extension, as a bimodule category over `C`. -/
def component (g : G) : FinBimodCat k C C where
  carrier := (E.grading.component g).FullSubcategory
  leftAction := E.componentLeftAction g
  rightAction := E.componentRightAction g
  bimodule := E.componentBimoduleCategory g
  isFiniteAbelian := E.isFiniteAbelian_component g
  leftAction_bilinear :=
    ⟨fun c => E.isRightExactLinear_of_comp_component_ι
        ((E.component_ι_isRightExactLinear g).comp (E.toBimod.leftAction_bilinear.1 c)),
      fun x => E.isRightExactLinear_of_comp_component_ι
        (E.toBimod.leftAction_bilinear.2 x.obj)⟩
  rightAction_bilinear :=
    ⟨fun c => E.isRightExactLinear_of_comp_component_ι
        ((E.component_ι_isRightExactLinear g).comp (E.toBimod.rightAction_bilinear.1 c)),
      fun x => E.isRightExactLinear_of_comp_component_ι
        (E.toBimod.rightAction_bilinear.2 x.obj)⟩

/-- The inclusion of a component commutes with the left actions. -/
@[instance_reducible]
def componentInclLeftLinear (g : G) :
    letI := E.leftAction; letI := E.componentLeftAction g
    (E.grading.component g).ι.LeftLinear C.carrier :=
  letI := E.leftAction
  letI := E.componentLeftAction g
  leftLinearOfLineator _ (fun c x => Iso.refl (c ⊙ₗ x.obj))
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c c' x => by
      change 𝟙 ((c ⊗ c') ⊙ₗ x.obj) ≫ (αₗ c c' x.obj).hom =
        (αₗ c c' x.obj).hom ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ x.obj) ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ x.obj)
      rw [MonoidalLeftAction.actionHomRight_id]
      simp)
    (fun x => Category.id_comp _)

/-- The inclusion of a component commutes with the right actions. -/
@[instance_reducible]
def componentInclRightLinear (g : G) :
    letI := E.rightAction; letI := E.componentRightAction g
    (E.grading.component g).ι.RightLinear C.carrier :=
  letI := E.rightAction
  letI := E.componentRightAction g
  rightLinearOfLineator _ (fun x c => Iso.refl (x.obj ⊙ᵣ c))
    (fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun {_ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun x c c' => by
      change 𝟙 (x.obj ⊙ᵣ (c ⊗ c')) ≫ (αᵣ x.obj c c').hom =
        (αᵣ x.obj c c').hom ≫ 𝟙 ((x.obj ⊙ᵣ c) ⊙ᵣ c') ≫ 𝟙 (x.obj ⊙ᵣ c) ⊵ᵣ c'
      rw [MonoidalRightAction.id_actionHomLeft]
      simp)
    (fun x => Category.id_comp _)

/-- The inclusion of a component into the extension. -/
abbrev componentIncl (g : G) : E.component g ⟶ E.toBimod where
  toFunctor := (E.grading.component g).ι
  leftLinear := E.componentInclLeftLinear g
  rightLinear := E.componentInclRightLinear g
  isRightExactLinear := E.component_ι_isRightExactLinear g
  middle c x d := by
    change (α_ (E.incl.obj c) x.obj (E.incl.obj d)).hom ≫ 𝟙 _ ≫ E.incl.obj c ◁ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ▷ E.incl.obj d ≫ (α_ (E.incl.obj c) x.obj (E.incl.obj d)).hom
    erw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.id_comp]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem componentIncl_essImage (g : G) (x : E.total.carrier) :
    E.grading.component g x ↔ (E.componentIncl g).toFunctor.essImage x := by
  have := E.grading.isClosedUnderIsomorphisms g
  exact ⟨fun hx => ⟨⟨x, hx⟩, ⟨Iso.refl _⟩⟩,
    fun ⟨y, ⟨e⟩⟩ => (E.grading.component g).prop_of_iso e y.property⟩

end GradedExtension

end TensorCat

end
