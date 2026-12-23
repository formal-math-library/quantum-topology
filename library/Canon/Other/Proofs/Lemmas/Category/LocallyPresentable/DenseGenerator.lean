import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# Small dense subcategories of locally presentable categories

A locally presentable category is a reflective subcategory of presheaves of sets on a small dense
subcategory, cut out by a small family of units. A cocontinuous functor out of it is a left
adjoint.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe v v' u u' w

/-- If two cocontinuous functors are linked by a transformation along which maps into `Z` extend
uniquely at every object of a diagram, they do so at its colimit. -/
theorem precomp_bijective_of_isColimit {C : Type u} [Category.{v} C] {E : Type u'}
    [Category.{v'} E] {P Q : C ⥤ E} (α : P ⟶ Q) (Z : E) {J : Type*} [Category J] {K : J ⥤ C}
    {c : Cocone K} (hP : IsColimit (P.mapCocone c)) (hQ : IsColimit (Q.mapCocone c))
    (h : ∀ j, Function.Bijective (fun g : Q.obj (K.obj j) ⟶ Z ↦ α.app (K.obj j) ≫ g)) :
    Function.Bijective (fun g : Q.obj c.pt ⟶ Z ↦ α.app c.pt ≫ g) := by
  refine ⟨fun g g' e ↦ hQ.hom_ext fun j ↦ (h j).1 ?_, fun f ↦ ?_⟩
  · change α.app _ ≫ Q.map (c.ι.app j) ≫ g = α.app _ ≫ Q.map (c.ι.app j) ≫ g'
    rw [← α.naturality_assoc, ← α.naturality_assoc]
    exact congrArg (P.map (c.ι.app j) ≫ ·) e
  · choose g hg using fun j ↦ (h j).2 (P.map (c.ι.app j) ≫ f)
    replace hg : ∀ j, α.app (K.obj j) ≫ g j = P.map (c.ι.app j) ≫ f := hg
    let s : Cocone (K ⋙ Q) :=
      { pt := Z
        ι :=
          { app := g
            naturality := fun i j φ ↦ (h i).1 (by
              change α.app _ ≫ Q.map (K.map φ) ≫ g j = α.app _ ≫ g i ≫ 𝟙 Z
              rw [Category.comp_id, ← α.naturality_assoc, hg, hg, ← P.map_comp_assoc, c.w]) } }
    refine ⟨hQ.desc s, hP.hom_ext fun j ↦ ?_⟩
    change P.map (c.ι.app j) ≫ α.app c.pt ≫ hQ.desc s = P.map (c.ι.app j) ≫ f
    refine (α.naturality_assoc _ _).trans ?_
    exact (congrArg (α.app _ ≫ ·) (hQ.fac s j)).trans (hg j)

/-- For a reflective subcategory, a presheaf along whose unit every map into it extends is in
the subcategory. -/
theorem isIso_unit_of_surjective {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    {L : E ⥤ C} {N : C ⥤ E} [N.Full] [N.Faithful] (adj : L ⊣ N) (G : E)
    (h : Function.Surjective (fun g : N.obj (L.obj G) ⟶ G ↦ adj.unit.app G ≫ g)) :
    IsIso (adj.unit.app G) := by
  obtain ⟨r, hr⟩ := h (𝟙 G)
  replace hr : adj.unit.app G ≫ r = 𝟙 G := hr
  refine ⟨r, hr, ?_⟩
  obtain ⟨a, ha⟩ := N.map_surjective (r ≫ adj.unit.app G)
  have : a = 𝟙 _ := (adj.homEquiv G (L.obj G)).injective <| by
    rw [adj.homEquiv_apply, adj.homEquiv_apply, ha, reassoc_of% hr]
    simp
  rw [← ha, this, N.map_id]
  rfl

/-- For a reflective subcategory, maps into its objects extend uniquely along every unit. -/
theorem precomp_unit_bijective {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    {L : E ⥤ C} {N : C ⥤ E} [N.Full] [N.Faithful] (adj : L ⊣ N) (G : E) (X : C) :
    Function.Bijective (fun g : N.obj (L.obj G) ⟶ N.obj X ↦ adj.unit.app G ≫ g) := by
  have : (fun g : N.obj (L.obj G) ⟶ N.obj X ↦ adj.unit.app G ≫ g) =
      adj.homEquiv G X ∘ (Functor.FullyFaithful.ofFullyFaithful N).homEquiv.symm := by
    funext g
    simp [adj.homEquiv_apply, Functor.FullyFaithful.homEquiv]
  rw [this]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

section

variable {ℬ : Type w} [SmallCategory ℬ] {D : Type u} [Category.{w} D] (j : ℬ ⥤ D)

/-- An object of `D` as a presheaf of sets on `ℬ`, through `j`. -/
abbrev nerve : D ⥤ ℬᵒᵖ ⥤ Type w :=
  Presheaf.restrictedULiftYoneda.{w} j

variable [HasColimitsOfSize.{w, w} D]

/-- The left adjoint of the nerve: the cocontinuous extension of `j`. -/
noncomputable def realization : (ℬᵒᵖ ⥤ Type w) ⥤ D :=
  uliftYoneda.{w}.leftKanExtension j

/-- The extension of `j` is left adjoint to the nerve. -/
noncomputable def realizationAdjunction : realization j ⊣ nerve j :=
  Presheaf.uliftYonedaAdjunction (uliftYoneda.{w}.leftKanExtension j)
    (uliftYoneda.{w}.leftKanExtensionUnit j)

variable [j.IsDense]

include j in
/-- A cocontinuous functor out of a category with a small dense subcategory is a left adjoint. -/
theorem isLeftAdjoint_of_isDense {L : Type u'} [Category.{w} L] [HasColimitsOfSize.{w, w} L]
    (F : D ⥤ L) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := by
  let adj := realizationAdjunction j
  have : PreservesColimitsOfSize.{w, w} (realization j) := adj.leftAdjoint_preservesColimits
  have hL : (realization j ⋙ F).IsLeftAdjoint :=
    Presheaf.isLeftAdjoint_of_preservesColimits _
  let adj' := Adjunction.ofIsLeftAdjoint (realization j ⋙ F)
  let G := (realization j ⋙ F).rightAdjoint
  have hη (l : L) : IsIso (adj.unit.app (G.obj l)) := by
    refine isIso_unit_of_surjective adj (G.obj l) fun f ↦ ?_
    have : IsIso ((realization j).map (adj.unit.app (G.obj l))) := inferInstance
    have : IsIso ((realization j ⋙ F).map (adj.unit.app (G.obj l))) := Functor.map_isIso F _
    refine ⟨adj'.homEquiv _ l (inv ((realization j ⋙ F).map (adj.unit.app (G.obj l))) ≫
      (adj'.homEquiv _ l).symm f), ?_⟩
    exact (adj'.homEquiv_naturality_left _ _).symm.trans
      ((congrArg _ (IsIso.hom_inv_id_assoc _ _)).trans (Equiv.apply_symm_apply _ _))
  have : IsIso adj.counit := inferInstance
  have h (l : L) : IsIso ((Functor.whiskerLeft G adj.unit).app l) := hη l
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft G adj.unit)
  exact ⟨G ⋙ realization j, ⟨adj'.restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (nerve j)) (Functor.FullyFaithful.id L)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso adj.counit) F ≪≫
      F.leftUnitor ≪≫ F.rightUnitor.symm)
    (G.leftUnitor ≪≫ G.rightUnitor.symm ≪≫ asIso (Functor.whiskerLeft G adj.unit) ≪≫
      (Functor.associator _ _ _).symm)⟩⟩

/-- If `j` takes presentable values, there is a small family of presheaves such that a presheaf is
in the image of the nerve as soon as maps into it extend along their units. -/
theorem exists_small_units (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hj : ∀ b, IsCardinalPresentable (j.obj b) κ) :
    ∃ (ι : Type w) (Z : ι → ℬᵒᵖ ⥤ Type w), ∀ G : ℬᵒᵖ ⥤ Type w,
      (∀ i, Function.Bijective (fun g : (nerve j).obj ((realization j).obj (Z i)) ⟶ G ↦
        (realizationAdjunction j).unit.app (Z i) ≫ g)) →
      IsIso ((realizationAdjunction j).unit.app G) := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator (ℬᵒᵖ ⥤ Type w) κ
  refine ⟨Shrink.{w} (Subtype P), fun i ↦ ((equivShrink _).symm i).1, fun G hG ↦ ?_⟩
  refine isIso_unit_of_surjective (realizationAdjunction j) G
    (Function.Bijective.surjective ?_)
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape G
  have := (realizationAdjunction j).leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape J (nerve j) := preservesColimitsOfShape_of_evaluation _ J
    fun b ↦ by
      have := hj b.unop
      have : PreservesColimitsOfShape J (coyoneda.obj (op (j.obj b.unop))) :=
        Functor.preservesColimitsOfShape_of_isCardinalAccessible _ κ J
      exact inferInstanceAs
        (PreservesColimitsOfShape J (coyoneda.obj (op (j.obj b.unop)) ⋙ uliftFunctor.{w}))
  have h (x : Subtype P) : Function.Bijective
      (fun g : (nerve j).obj ((realization j).obj x.1) ⟶ G ↦
        (realizationAdjunction j).unit.app x.1 ≫ g) := by
    obtain ⟨i, rfl⟩ := (equivShrink.{w} (Subtype P)).symm.surjective x
    exact hG i
  exact precomp_bijective_of_isColimit (realizationAdjunction j).unit G
    (isColimitOfPreserves (𝟭 _) p.isColimit)
    (isColimitOfPreserves (realization j ⋙ nerve j) p.isColimit) fun i ↦
      h ⟨_, p.prop_diag_obj i⟩

end

/-- A locally presentable category has a small dense full subcategory of presentable objects. -/
theorem exists_dense_generator (D : Type u) [Category.{w} D] [IsLocallyPresentable.{w} D] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : IsCardinalLocallyPresentable D κ)
      (ℬ : Type w) (_ : SmallCategory ℬ) (j : ℬ ⥤ D) (_ : j.Full) (_ : j.Faithful) (_ : j.IsDense),
      ∀ b, IsCardinalPresentable (j.obj b) κ := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} D
  let e := equivSmallModel.{w} (isCardinalPresentable D κ).FullSubcategory
  exact ⟨κ, inferInstance, inferInstance, _, inferInstance,
    e.inverse ⋙ (isCardinalPresentable D κ).ι, inferInstance, inferInstance, inferInstance,
    fun b ↦ (isCardinalPresentable_iff _ _).1 (e.inverse.obj b).property⟩

/-- The objects of a small family in a category all of whose objects are presentable are
presentable at one regular cardinal, as large as wanted. -/
theorem exists_common_cardinal {C : Type u} [Category.{v} C]
    [∀ X : C, IsPresentable.{w} X] {ι : Type w} (X : ι → C) (κ₀ : Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), κ₀ ≤ κ ∧ ∀ i, IsCardinalPresentable (X i) κ := by
  choose c hc hX using fun i ↦
    (inferInstance : IsPresentable.{w} (X i)).exists_cardinal
  let κ := Order.succ (max (max κ₀ Cardinal.aleph0) (iSup c))
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_of_le_left (le_max_right _ _))⟩
  refine ⟨κ, this, (le_max_of_le_left (le_max_left _ _)).trans (Order.le_succ _), fun i ↦ ?_⟩
  have := hX i
  have := hc i
  exact isCardinalPresentable_of_le _
    ((le_ciSup (Cardinal.bddAbove_of_small) i).trans ((le_max_right _ _).trans (Order.le_succ _)))

end Canon
