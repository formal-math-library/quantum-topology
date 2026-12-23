import Canon.Other.Proofs.Category.Fusion.Component.Basic
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Component categories of a multifusion category

In a multitensor category the unit object is a direct sum of simple objects `𝟙_i`. For any
indecomposable direct summand `𝟙_i` of the unit object, the component category `C_ii` consists of
the objects fixed by tensoring with `𝟙_i` on both sides; it is a monoidal category with unit
object `𝟙_i`. In a semisimple category the summand is simple.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory ObjectProperty

namespace UnitComponent

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] (U V : UnitComponent C)

/-- A mono with a nonzero source into a summand of the unit of a semisimple category is an
isomorphism: the summand is simple. -/
instance simple_obj [IsSemisimpleCategory C] : Simple U.obj :=
  ⟨fun {Y} f _ => ⟨fun _ h0 => U.indecomposable.1 ((IsZero.iff_id_eq_zero _).2 (by
    rw [← IsIso.inv_hom_id f]
    simp [h0])), fun h0 => by
    obtain ⟨r, hr⟩ := exists_retract_of_mono f
    have : IsSplitMono f := ⟨⟨⟨r.r, hr ▸ r.retract⟩⟩⟩
    have e := biprod.uniqueUpToIso _ _
      (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (f := f) (cokernelIsCokernel f))
    rcases U.indecomposable.2 _ _ e with h | h
    · exact absurd (h.eq_of_src f 0) h0
    · have := Preadditive.epi_of_isZero_cokernel f h
      exact isIso_of_mono_of_epi f⟩⟩

theorem prop_of_forall_comp {X : C}
    (h : ∀ {Z : C} (f g : Z ⟶ X), (∀ (Y : C) (a : X ⟶ Y), U.prop Y → f ≫ a = g ≫ a) → f = g) :
    U.prop X := by
  refine (U.prop_iff X).2 ⟨?_, ?_⟩
  · rw [← cancel_mono (λ_ X).hom]
    refine h _ _ fun Y a hY => ?_
    rw [Category.assoc, ← leftUnitor_naturality, Category.assoc, ← leftUnitor_naturality,
      ← whisker_exchange_assoc, ((U.prop_iff Y).1 hY).1]
    simp
  · rw [← cancel_mono (ρ_ X).hom]
    refine h _ _ fun Y a hY => ?_
    rw [Category.assoc, ← rightUnitor_naturality, Category.assoc, ← rightUnitor_naturality,
      whisker_exchange_assoc, ((U.prop_iff Y).1 hY).2]
    simp

instance : U.prop.IsClosedUnderSubobjects where
  prop_of_mono i _ hY := U.prop_of_forall_comp fun f g h => by
    rw [← cancel_mono i]
    exact h _ i hY

instance : U.prop.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := ⟨fun _ ⟨p⟩ => U.prop_of_forall_comp fun _ _ h =>
    p.isLimit.hom_ext fun j => h _ _ (p.prop_diag_obj j)⟩

instance : U.prop.IsStableUnderRetracts where
  of_retract r h := U.prop.prop_of_mono r.i h

instance : U.prop.IsClosedUnderQuotients where
  prop_of_epi {X Y} p _ hX := by
    obtain ⟨e₁, e₂⟩ := (U.prop_iff X).1 hX
    have : Epi (𝟙_ C ◁ p) := by rw [id_whiskerLeft]; infer_instance
    have : Epi (p ▷ 𝟙_ C) := by rw [whiskerRight_id]; infer_instance
    refine (U.prop_iff Y).2 ⟨?_, ?_⟩
    · rw [← cancel_epi (𝟙_ C ◁ p), whisker_exchange, e₁, Category.id_comp, Category.comp_id]
    · rw [← cancel_epi (p ▷ 𝟙_ C), ← whisker_exchange, e₂, Category.id_comp, Category.comp_id]

/-- The tensor product of an object of `C_ij` with one of `C_kl` lies in `C_il`. -/
theorem component_tensor {U V : UnitComponent C} (U' V' : UnitComponent C) {X Y : C}
    (hX : U.component V X) (hY : U'.component V' Y) : U.component V' (X ⊗ Y) := by
  refine (U.component_iff V' _).2 ⟨?_, ?_⟩
  · rw [whiskerRight_tensor, ((U.component_iff V X).1 hX).1]
    simp
  · rw [tensor_whiskerLeft, ((U'.component_iff V' Y).1 hY).2]
    simp

instance : U.prop.TensorLE U.prop U.prop where
  prop_tensor _ _ hX hY := component_tensor U U hX hY

theorem prop_obj : U.prop U.obj := by
  have : IsSplitMono (𝟙_ C ◁ U.ι) :=
    ⟨⟨⟨𝟙_ C ◁ U.retraction, by rw [← whiskerLeft_comp, U.ι_retraction, whiskerLeft_id]⟩⟩⟩
  have : IsSplitMono (U.ι ▷ 𝟙_ C) :=
    ⟨⟨⟨U.retraction ▷ 𝟙_ C, by rw [← comp_whiskerRight, U.ι_retraction, id_whiskerRight]⟩⟩⟩
  refine (U.prop_iff _).2 ⟨?_, ?_⟩
  · rw [← cancel_mono (𝟙_ C ◁ U.ι), ← whisker_exchange, whiskerRight_id, id_whiskerLeft,
      ← unitors_equal, ← unitors_inv_equal]
    simp [reassoc_of% U.ι_retraction]
  · rw [← cancel_mono (U.ι ▷ 𝟙_ C), whisker_exchange, whiskerRight_id, id_whiskerLeft,
      unitors_equal, unitors_inv_equal]
    simp [reassoc_of% U.ι_retraction]

instance : U.prop.Nonempty :=
  nonempty_of_prop U.prop_obj

open ZeroObject in
instance : U.prop.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, U.prop.prop_of_mono (0 : (0 : C) ⟶ U.obj) U.prop_obj⟩

/-- The isomorphism `𝟙_i ⊗ X ≅ X` for an object of the component category. -/
noncomputable def leftUnitorIso (X : U.prop.FullSubcategory) : U.obj ⊗ X.obj ≅ X.obj :=
  haveI : IsIso (U.ι ▷ X.obj) := X.property.1
  asIso (U.ι ▷ X.obj) ≪≫ λ_ X.obj

/-- The isomorphism `X ⊗ 𝟙_i ≅ X` for an object of the component category. -/
noncomputable def rightUnitorIso (X : U.prop.FullSubcategory) : X.obj ⊗ U.obj ≅ X.obj :=
  haveI : IsIso (X.obj ◁ U.ι) := X.property.2
  asIso (X.obj ◁ U.ι) ≪≫ ρ_ X.obj

theorem leftUnitorIso_naturality {X Y : U.prop.FullSubcategory} (f : X ⟶ Y) :
    U.obj ◁ f.hom ≫ (U.leftUnitorIso Y).hom = (U.leftUnitorIso X).hom ≫ f.hom := by
  change U.obj ◁ f.hom ≫ U.ι ▷ _ ≫ (λ_ _).hom = (U.ι ▷ _ ≫ (λ_ _).hom) ≫ f.hom
  rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

theorem rightUnitorIso_naturality {X Y : U.prop.FullSubcategory} (f : X ⟶ Y) :
    f.hom ▷ U.obj ≫ (U.rightUnitorIso Y).hom = (U.rightUnitorIso X).hom ≫ f.hom := by
  change f.hom ▷ U.obj ≫ _ ◁ U.ι ≫ (ρ_ _).hom = (_ ◁ U.ι ≫ (ρ_ _).hom) ≫ f.hom
  rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

theorem unitorIso_triangle (X Y : U.prop.FullSubcategory) :
    (α_ X.obj U.obj Y.obj).hom ≫ X.obj ◁ (U.leftUnitorIso Y).hom =
      (U.rightUnitorIso X).hom ▷ Y.obj := by
  change (α_ X.obj U.obj Y.obj).hom ≫ X.obj ◁ (U.ι ▷ Y.obj ≫ (λ_ Y.obj).hom) =
    (X.obj ◁ U.ι ≫ (ρ_ X.obj).hom) ▷ Y.obj
  simp

theorem rightUnitorIso_hom_leftUnitorIso_inv (X : U.prop.FullSubcategory) :
    (U.rightUnitorIso X).hom ≫ (U.leftUnitorIso X).inv =
      X.obj ◁ U.ι ≫ (ρ_ X.obj).hom ≫ (λ_ X.obj).inv ≫ U.retraction ▷ X.obj := by
  have : IsIso (U.ι ▷ X.obj) := X.property.1
  have h : U.retraction ▷ X.obj = inv (U.ι ▷ X.obj) := by
    rw [← cancel_epi (U.ι ▷ X.obj), IsIso.hom_inv_id, ← comp_whiskerRight, U.ι_retraction,
      id_whiskerRight]
  simp [rightUnitorIso, leftUnitorIso, h]

theorem leftUnitorIso_hom_rightUnitorIso_inv (X : U.prop.FullSubcategory) :
    (U.leftUnitorIso X).hom ≫ (U.rightUnitorIso X).inv =
      U.ι ▷ X.obj ≫ (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ U.retraction := by
  have : IsIso (X.obj ◁ U.ι) := X.property.2
  have h : X.obj ◁ U.retraction = inv (X.obj ◁ U.ι) := by
    rw [← cancel_epi (X.obj ◁ U.ι), IsIso.hom_inv_id, ← whiskerLeft_comp, U.ι_retraction,
      whiskerLeft_id]
  simp [rightUnitorIso, leftUnitorIso, h]

/-- The monoidal category `C_ii`, with unit `𝟙_i` and the tensor product and associativity of `C`.

-/
noncomputable instance instMonoidalCategory : MonoidalCategory U.prop.FullSubcategory where
  tensorObj X Y := ⟨X.1 ⊗ Y.1, prop_tensor X.2 Y.2⟩
  whiskerLeft X _ _ f := homMk (X.1 ◁ f.hom)
  whiskerRight f Y := homMk (f.hom ▷ Y.1)
  tensorHom f g := homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨U.obj, U.prop_obj⟩
  associator X Y Z := U.prop.isoMk (α_ X.1 Y.1 Z.1)
  leftUnitor X := U.prop.isoMk (U.leftUnitorIso X)
  rightUnitor X := U.prop.isoMk (U.rightUnitorIso X)
  tensorHom_def f g := hom_ext _ (tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := hom_ext _ (id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f g f' g' :=
    hom_ext _ (tensorHom_comp_tensorHom f.hom g.hom f'.hom g'.hom)
  whiskerLeft_id X Y := hom_ext _ (whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := hom_ext _ (id_whiskerRight X.obj Y.obj)
  associator_naturality f g h := hom_ext _ (associator_naturality f.hom g.hom h.hom)
  leftUnitor_naturality f := hom_ext _ (U.leftUnitorIso_naturality f)
  rightUnitor_naturality f := hom_ext _ (U.rightUnitorIso_naturality f)
  pentagon W X Y Z := hom_ext _ (pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := hom_ext _ (U.unitorIso_triangle X Y)

end UnitComponent

end Canon
