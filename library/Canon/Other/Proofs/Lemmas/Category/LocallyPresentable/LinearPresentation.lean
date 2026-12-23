import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearNerve
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection

/-!
# Presentations of locally presentable linear categories

Let `P₀` be a locally presentable linear category, `j : 𝒦₀ ⥤ P₀` a functor from a small category
with fully faithful nerve and `ρ : 𝒦₀ ⥤ 𝒦` a functor between small categories. The presheaves on
`𝒦` which restrict along `ρ` to values of the nerve of `j` form a locally presentable category
`P`: the cocontinuous linear functors out of it are the functors on `𝒦` whose restriction along `ρ`
extends to `P₀`. This is how morphisms and equations between them are adjoined to `P₀`.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe v u u'

/-- For an accessible reflective subcategory of a locally presentable category, a small family of
units detects the objects of the subcategory. -/
theorem exists_small_units_of_isCardinalAccessible {E : Type u} [Category.{v} E] {C : Type u'}
    [Category.{v} C] {Φ : E ⥤ C} {N : C ⥤ E} [N.Full] [N.Faithful] (adj : Φ ⊣ N)
    (κ : Cardinal.{v}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]
    [N.IsCardinalAccessible κ] :
    ∃ (ι : Type v) (Z : ι → E), ∀ G : E,
      (∀ i, Function.Bijective (fun g : N.obj (Φ.obj (Z i)) ⟶ G ↦ adj.unit.app (Z i) ≫ g)) →
        IsIso (adj.unit.app G) := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator E κ
  refine ⟨Shrink.{v} (Subtype P), fun i ↦ ((equivShrink _).symm i).1, fun G hG ↦ ?_⟩
  refine isIso_unit_of_surjective adj G (Function.Bijective.surjective ?_)
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape G
  have := adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape J N := N.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have h (x : Subtype P) : Function.Bijective
      (fun g : N.obj (Φ.obj x.1) ⟶ G ↦ adj.unit.app x.1 ≫ g) := by
    obtain ⟨i, rfl⟩ := (equivShrink.{v} (Subtype P)).symm.surjective x
    exact hG i
  exact precomp_bijective_of_isColimit adj.unit G (isColimitOfPreserves (𝟭 _) p.isColimit)
    (isColimitOfPreserves (Φ ⋙ N) p.isColimit) fun i ↦ h ⟨_, p.prop_diag_obj i⟩

variable {k : Type v} [CommRing k] {𝒦₀ 𝒦 : Type v} [SmallCategory 𝒦₀] [SmallCategory 𝒦]
  {P₀ : Type u} [Category.{v} P₀] [Preadditive P₀] [Linear k P₀]

variable (k) in
/-- The nerve of a functor with values presentable at `κ` is `κ`-accessible. -/
theorem isCardinalAccessible_linearNerve (j : 𝒦₀ ⥤ P₀) (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (hj : ∀ b, IsCardinalPresentable (j.obj b) κ) :
    (linearNerve k j).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ preservesColimitsOfShape_of_evaluation _ J fun b ↦ ?_⟩
  have := hj b.unop
  have := isFiltered_of_isCardinalFiltered J κ
  have : PreservesColimitsOfShape J
      ((linearNerve k j ⋙ (evaluation _ _).obj b) ⋙ forget (ModuleCat.{v} k)) :=
    Functor.preservesColimitsOfShape_of_isCardinalAccessible (coyoneda.obj (op (j.obj b.unop))) κ J
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{v} k)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{v} k))

variable (k) in
/-- A presentation over `P₀`: a locally presentable linear category with a functor from `𝒦` whose
nerve is fully faithful, with image the presheaves which restrict along `ρ` to presheaves in the
image of the nerve of `j`. -/
theorem exists_linearPresentation [IsLocallyPresentable.{v} P₀] (j : 𝒦₀ ⥤ P₀)
    [(linearNerve k j).Full] [(linearNerve k j).Faithful] (ρ : 𝒦₀ ⥤ 𝒦) :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : IsLocallyPresentable.{v} P) (y : 𝒦 ⥤ P),
      (linearNerve k y).Full ∧ (linearNerve k y).Faithful ∧
        ∀ X : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k,
          (linearNerve k y).essImage X ↔ (linearNerve k j).essImage (ρ.op ⋙ X) := by
  have := isLocallyPresentable_moduleCatPresheaf k 𝒦₀
  have := isLocallyPresentable_moduleCatPresheaf k 𝒦
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (𝒦₀ᵒᵖ ⥤ ModuleCat.{v} k)
  obtain ⟨c, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} P₀
  obtain ⟨κ, _, hκ, hj⟩ := exists_common_cardinal j.obj κ₀
  have := IsCardinalLocallyPresentable.of_le (𝒦₀ᵒᵖ ⥤ ModuleCat.{v} k) hκ
  have := isCardinalAccessible_linearNerve k j κ hj
  have := isRightAdjoint_linearNerve k j
  let adj := Adjunction.ofIsRightAdjoint (linearNerve k j)
  obtain ⟨ι, Z, hZ⟩ := exists_small_units_of_isCardinalAccessible adj κ
  let T := ρ.op.lanAdjunction (ModuleCat.{v} k)
  let W : MorphismProperty (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) :=
    MorphismProperty.ofHoms fun i ↦ ρ.op.lan.map (adj.unit.app (Z i))
  have hW (X : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k) :
      W.isLocal X ↔ (linearNerve k j).essImage (ρ.op ⋙ X) := by
    have hT (i : ι) : Function.Bijective (fun g ↦ ρ.op.lan.map (adj.unit.app (Z i)) ≫ g :
          (ρ.op.lan.obj _ ⟶ X) → _) ↔
        Function.Bijective (fun g : _ ⟶ ρ.op ⋙ X ↦ adj.unit.app (Z i) ≫ g) := by
      rw [← (T.homEquiv _ X).comp_bijective,
        ← Function.Bijective.of_comp_iff _ (T.homEquiv _ X).symm.bijective]
      refine iff_of_eq (congrArg _ (funext fun g ↦ ?_))
      exact (T.homEquiv_naturality_left _ _).trans
        (congrArg _ ((T.homEquiv _ X).apply_symm_apply g))
    refine ⟨fun h ↦ ?_, fun ⟨p, ⟨e⟩⟩ ↦ ?_⟩
    · have := hZ _ fun i ↦ (hT i).1 (h _ ⟨i⟩)
      exact ⟨_, ⟨(asIso (adj.unit.app (ρ.op ⋙ X))).symm⟩⟩
    · rintro _ _ _ ⟨i⟩
      refine (hT i).2 ?_
      obtain ⟨hinj, hsur⟩ := precomp_unit_bijective adj (Z i) p
      refine ⟨fun g g' h ↦ (cancel_mono e.inv).1 (hinj ?_), fun f ↦ ?_⟩
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.inv) h).trans (Category.assoc _ _ _))
      · obtain ⟨g, hg⟩ := hsur (f ≫ e.inv)
        exact ⟨g ≫ e.hom, (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom) hg).trans (by simp))⟩
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (𝒦ᵒᵖ ⥤ ModuleCat.{v} k)
  obtain ⟨κ₂, _, hκ₂, h₂⟩ := exists_common_cardinal (fun i : ι ⊕ ι ↦ i.elim
    (fun i ↦ ρ.op.lan.obj (Z i))
    (fun i ↦ ρ.op.lan.obj ((linearNerve k j).obj ((linearNerve k j).leftAdjoint.obj (Z i))))) κ₁
  have := IsCardinalLocallyPresentable.of_le (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) hκ₂
  have hW₂ : ∀ ⦃X Y : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable X κ₂ ∧ IsCardinalPresentable Y κ₂ := by
    rintro _ _ _ ⟨i⟩
    exact ⟨h₂ (.inl i), h₂ (.inr i)⟩
  have hLP := W.isLocallyPresentable_isLocal κ₂ hW₂
  have := W.isRightAdjoint_ι_isLocal κ₂ hW₂
  let r := Adjunction.ofIsRightAdjoint W.isLocal.ι
  let y : 𝒦 ⥤ W.isLocal.FullSubcategory := linearRepresentable k ⋙ W.isLocal.ι.leftAdjoint
  let e : linearNerve k y ≅ W.isLocal.ι := NatIso.ofComponents (fun X ↦
    NatIso.ofComponents (fun x ↦ LinearEquiv.toModuleIso
      { (r.homEquiv ((linearRepresentable k).obj x.unop) X).trans linearRepresentableHomEquiv with
        map_add' := fun f g ↦ by
          simp [r.homEquiv_unit, linearRepresentableHomEquiv]
          rfl
        map_smul' := fun a f ↦ by
          simp [r.homEquiv_unit, linearRepresentableHomEquiv]
          rfl })
      fun {x x'} a ↦ by
        ext f
        exact (congrArg linearRepresentableHomEquiv (r.homEquiv_naturality_left _ f)).trans
          (linearRepresentableHomEquiv_map_comp a.unop _))
    fun {X X'} g ↦ by
      ext x f
      exact (congrArg linearRepresentableHomEquiv (r.homEquiv_naturality_right f g)).trans
        (linearRepresentableHomEquiv_comp _ _)
  refine ⟨W.isLocal.FullSubcategory, inferInstance, inferInstance, inferInstance,
    ⟨κ₂, inferInstance, hLP⟩, y, Functor.Full.of_iso e.symm,
    Functor.Faithful.of_iso e.symm, fun X ↦ ?_⟩
  rw [Functor.essImage_eq_of_natIso e]
  exact Iff.trans ⟨fun ⟨p, ⟨i⟩⟩ ↦ W.isLocal.prop_of_iso i p.property,
    fun h ↦ ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩⟩ (hW _)

end Canon
