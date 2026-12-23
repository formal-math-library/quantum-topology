/-
Colimits in the Drinfeld centre, detected on underlying objects.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Colimits in the Drinfeld centre

* `TensorCat.DrinfeldCenter.isColimitOfForget`: a cocone of central objects whose underlying
  cocone is a colimit, and stays one after tensoring on the right with any object, is a colimit
  in the centre.
* `TensorCat.DrinfeldCenter.hasColimit_of_forget`: colimits in the centre from those of the
  underlying objects.
* `TensorCat.DrinfeldCenter.preservesFiniteColimits_forget`: with finite colimits preserved by
  tensoring on both sides, the forgetful functor preserves finite colimits.
* `TensorCat.DrinfeldCenter.preservesFiniteColimits_of_comp_forget`: a functor to the centre of a
  category with right exact tensor product preserves finite colimits as soon as its composite
  with the forgetful functor does.
-/

noncomputable section

namespace TensorCat.DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u v' u' v₁ u₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Colimit

variable {J : Type u'} [Category.{v'} J] {K : J ⥤ DrinfeldCenter C} {c : Cocone K}

/-- A cocone in the centre is a colimit when the underlying cocone is a colimit that is preserved
by tensoring on the right. -/
def isColimitOfForget (hc : IsColimit ((forget C).mapCocone c))
    [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorRight U)] : IsColimit c where
  desc s := homMk (hc.desc ((forget C).mapCocone s)) fun U =>
    (isColimitOfPreserves (tensorRight U) hc).hom_ext fun j => by
      have h : (forget C).map (c.ι.app j) ≫ hc.desc ((forget C).mapCocone s) =
          (forget C).map (s.ι.app j) := hc.fac ((forget C).mapCocone s) j
      have h' : (forget C).map (c.ι.app j) ▷ U ≫ hc.desc ((forget C).mapCocone s) ▷ U ≫
          (halfBraiding s.pt U).hom = (forget C).map (c.ι.app j) ▷ U ≫
            (halfBraiding c.pt U).hom ≫ U ◁ hc.desc ((forget C).mapCocone s) := by
        rw [← comp_whiskerRight_assoc, h]
        erw [reassoc_of% (halfBraiding_comm (c.ι.app j) U)]
        rw [← MonoidalCategory.whiskerLeft_comp, h]
        exact halfBraiding_comm (s.ι.app j) U
      exact h'
  fac s j := hom_ext (hc.fac ((forget C).mapCocone s) j)
  uniq s m hm := hom_ext (hc.uniq ((forget C).mapCocone s) _ fun j =>
    ((forget C).map_comp _ _).symm.trans (congrArg (forget C).map (hm j)))

end Colimit

/-- The half-braidings pass to a colimit of the underlying objects: a diagram in the centre has
a cocone whose underlying cocone is a colimit, when the underlying diagram has one that tensoring
on either side preserves. -/
theorem exists_isColimit_forget {J : Type u'} [Category.{v'} J] (K : J ⥤ DrinfeldCenter C)
    [HasColimit (K ⋙ forget C)] [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorRight U)]
    [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorLeft U)] :
    ∃ c : Cocone K, Nonempty (IsColimit ((forget C).mapCocone c)) := by
  let L := colimit (K ⋙ forget C)
  let ι : ∀ j, (forget C).obj (K.obj j) ⟶ L := colimit.ι (K ⋙ forget C)
  have hw : ∀ {i j : J} (f : i ⟶ j), (forget C).map (K.map f) ≫ ι j = ι i :=
    fun f => colimit.w (K ⋙ forget C) f
  let hr : ∀ U : C, IsColimit ((tensorRight U).mapCocone (colimit.cocone (K ⋙ forget C))) :=
    fun U => isColimitOfPreserves _ (colimit.isColimit _)
  let hl : ∀ U : C, IsColimit ((tensorLeft U).mapCocone (colimit.cocone (K ⋙ forget C))) :=
    fun U => isColimitOfPreserves _ (colimit.isColimit _)
  let w : ∀ U : C, (K ⋙ forget C) ⋙ tensorRight U ≅ (K ⋙ forget C) ⋙ tensorLeft U := fun U =>
    NatIso.ofComponents (fun j => halfBraiding (K.obj j) U) fun f => halfBraiding_comm (K.map f) U
  let β : ∀ U : C, L ⊗ U ≅ U ⊗ L := fun U => (hr U).coconePointsIsoOfNatIso (hl U) (w U)
  have hβ : ∀ j (U : C), ι j ▷ U ≫ (β U).hom = (halfBraiding (K.obj j) U).hom ≫ U ◁ ι j :=
    fun j U => IsColimit.comp_coconePointsIsoOfNatIso_hom (hr U) (hl U) (w U) j
  let b : CategoryTheory.HalfBraiding L :=
    { β := β
      monoidal := fun U U' => (hr (U ⊗ U')).hom_ext fun j => by
        have h : ι j ▷ (U ⊗ U') ≫ (β (U ⊗ U')).hom = ι j ▷ (U ⊗ U') ≫
            (α_ L U U').inv ≫ (β U).hom ▷ U' ≫ (α_ U L U').hom ≫ U ◁ (β U').hom ≫
              (α_ U U' L).inv := by
          rw [hβ, halfBraiding_tensor, associator_inv_naturality_left_assoc,
            ← comp_whiskerRight_assoc, hβ]
          simp only [Category.assoc, comp_whiskerRight, associator_naturality_middle_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, hβ]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            associator_inv_naturality_right]
        exact h
      naturality := fun {U U'} f => (hr U).hom_ext fun j => by
        have h : ι j ▷ U ≫ L ◁ f ≫ (β U').hom = ι j ▷ U ≫ (β U).hom ≫ f ▷ L := by
          rw [← whisker_exchange_assoc, hβ, reassoc_of% (hβ j U), whisker_exchange]
          exact (reassoc_of% (halfBraiding_naturality (K.obj j) f)) _
        exact h }
  let c : Cocone K :=
    { pt := mk L b
      ι :=
        { app := fun j => homMk (ι j) fun U => hβ j U
          naturality := fun i j f => hom_ext (by
            change (forget C).map (K.map f) ≫ ι j = ι i ≫ 𝟙 _
            rw [hw, Category.comp_id]) } }
  have hc : IsColimit ((forget C).mapCocone c) :=
    IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ forget C))
      (Cocone.ext (Iso.refl _) fun j => Category.comp_id _)
  exact ⟨c, ⟨hc⟩⟩

/-- The centre has a colimit of a diagram when the underlying diagram has one that tensoring on
either side preserves. -/
theorem hasColimit_of_forget {J : Type u'} [Category.{v'} J] (K : J ⥤ DrinfeldCenter C)
    [HasColimit (K ⋙ forget C)] [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorRight U)]
    [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorLeft U)] : HasColimit K := by
  obtain ⟨c, ⟨hc⟩⟩ := exists_isColimit_forget K
  exact ⟨⟨⟨c, isColimitOfForget hc⟩⟩⟩

/-- The forgetful functor preserves a colimit when the underlying diagram has one and tensoring
on either side preserves it. -/
theorem preservesColimit_forget {J : Type u'} [Category.{v'} J] (K : J ⥤ DrinfeldCenter C)
    [HasColimit (K ⋙ forget C)] [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorRight U)]
    [∀ U : C, PreservesColimit (K ⋙ forget C) (tensorLeft U)] :
    PreservesColimit K (forget C) := by
  obtain ⟨c, ⟨hc⟩⟩ := exists_isColimit_forget K
  exact preservesColimit_of_preserves_colimit_cocone (isColimitOfForget hc) hc

/-- The forgetful functor preserves finite colimits when they exist and tensoring on either side
preserves them. -/
theorem preservesFiniteColimits_forget [HasFiniteColimits C]
    [∀ U : C, PreservesFiniteColimits (tensorRight U)]
    [∀ U : C, PreservesFiniteColimits (tensorLeft U)] : PreservesFiniteColimits (forget C) :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesColimit_forget K⟩⟩

/-- A functor to the centre preserves finite colimits when its composite with the forgetful
functor does and tensoring on the right preserves them. -/
theorem preservesFiniteColimits_of_comp_forget {J : Type u₁} [Category.{v₁} J]
    (F : J ⥤ DrinfeldCenter C) [∀ U : C, PreservesFiniteColimits (tensorRight U)]
    [PreservesFiniteColimits (F ⋙ forget C)] : PreservesFiniteColimits F :=
  ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {_} hc =>
    ⟨isColimitOfForget (isColimitOfPreserves (F ⋙ forget C) hc)⟩⟩⟩⟩

end TensorCat.DrinfeldCenter
