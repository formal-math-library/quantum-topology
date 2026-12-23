/-
The cocompletion of a monoidal category is its category of ind-objects.
-/
import Canon.Lemmas.CategoryTheory.IndExtensionBraided
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.PrTensor.IndObjects
import Canon.TensorCat.TwoModular
import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor

/-!
# The cocompletion as a category of ind-objects

Let `C` be a braided category with duals and finite colimits.  Its cocompletion is the category of
ind-objects of `C` with the tensor product `colim Xᵢ ⊗ colim Yⱼ = colim (Xᵢ ⊗ Yⱼ)`.

## Main results

* `TensorCat.isCocompletion_iff_ind`: this description of the cocompletions of `C`.
-/

universe v u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- A functor of two variables is cocontinuous in its second variable at the colimit of a diagram if
it is so at the objects of the diagram and preserves the colimit in its first variable. -/
theorem preservesColimits_obj_of_isColimit {D : Type u₁} [Category.{v} D] (B : D ⥤ D ⥤ D)
    {J : Type v} [SmallCategory J] [HasColimitsOfShape J D] {K : J ⥤ D} {c : Cocone K}
    (hc : IsColimit c) (hK : ∀ j, PreservesColimitsOfSize.{v, v} (B.obj (K.obj j)))
    (hB : ∀ M, PreservesColimit K (B.flip.obj M)) :
    PreservesColimitsOfSize.{v, v} (B.obj c.pt) := by
  have : PreservesColimitsOfSize.{v, v} (K ⋙ B).flip :=
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun hd => ⟨evaluationJointlyReflectsColimits _ fun j =>
      isColimitOfPreserves (B.obj (K.obj j)) hd⟩⟩⟩⟩
  let e : (K ⋙ B).flip ⋙ colim ≅ B.obj c.pt := NatIso.ofComponents
    (fun M => (colimit.isColimit ((K ⋙ B).flip.obj M)).coconePointUniqueUpToIso
      (isColimitOfPreserves (B.flip.obj M) hc))
    (fun f => colimit.hom_ext fun j => by simp)
  exact preservesColimits_of_natIso e

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal]

section Cocontinuous

variable [RigidCategory C]

variable (ι) in
/-- The tensor product with an object of `C` preserves colimits. -/
theorem preservesColimits_tensorLeft_obj (X : C) :
    PreservesColimitsOfSize.{v, v} (tensorLeft (ι.obj X)) := by
  let _ := Functor.Monoidal.mapExactPairing ι (ᘁX : C) X
  exact (tensorLeftAdjunction (ι.obj (ᘁX : C)) (ι.obj X)).leftAdjoint_preservesColimits

variable (ι) in
/-- The tensor product with an object of `C` on the right preserves colimits. -/
theorem preservesColimits_tensorRight_obj (X : C) :
    PreservesColimitsOfSize.{v, v} (tensorRight (ι.obj X)) := by
  let _ := Functor.Monoidal.mapExactPairing ι X (Xᘁ : C)
  exact (tensorRightAdjunction (ι.obj X) (ι.obj (Xᘁ : C))).leftAdjoint_preservesColimits

variable
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J)
    (F : J ⥤ C) (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))
  (hι : ∀ {I J : Type v} [SmallCategory I] [IsFiltered I] [SmallCategory J] [IsFiltered J]
    (X : I ⥤ C) (Y : J ⥤ C), PreservesColimit₂ (X ⋙ ι) (Y ⋙ ι) (curriedTensor D))

include hd hι

/-- If the tensor product of ind-objects is the colimit of the tensor products, then it preserves
the colimits of the diagrams in `C` in its first variable. -/
theorem nonempty_isColimit_tensorRight {I : Type v} [SmallCategory I] [IsFiltered I] {X : I ⥤ C}
    {c : Cocone (X ⋙ ι)} (hc : IsColimit c) (M : D) :
    Nonempty (IsColimit ((tensorRight M).mapCocone c)) := by
  obtain ⟨J, _, _, Y, d, rfl, ⟨hd⟩⟩ := hd M
  have := hι X Y
  let H := isColimitOfPreserves₂ (curriedTensor D) hc hd
  have hX := fun i => preservesColimits_tensorLeft_obj ι (X.obj i)
  let E := fun i => isColimitOfPreserves (tensorLeft (ι.obj (X.obj i))) hd
  let t (s : Cocone ((X ⋙ ι) ⋙ tensorRight d.pt)) : Cocone (Functor.uncurry.obj
      ((((Functor.whiskeringLeft₂ D).obj (X ⋙ ι)).obj (Y ⋙ ι)).obj (curriedTensor D))) :=
    { pt := s.pt
      ι :=
        { app := fun p => ι.obj (X.obj p.1) ◁ d.ι.app p.2 ≫ s.ι.app p.1
          naturality := by
            rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
            have hs := s.w f
            have hg := d.w g
            dsimp at hs hg ⊢
            rw [Category.comp_id, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hg,
              ← hs]
            exact (whisker_exchange_assoc ..).symm } }
  have hfac : ∀ s i j, c.ι.app i ▷ ι.obj (Y.obj j) ≫ c.pt ◁ d.ι.app j ≫
      (H.desc (t s) : c.pt ⊗ d.pt ⟶ s.pt) = ι.obj (X.obj i) ◁ d.ι.app j ≫ s.ι.app i :=
    fun s i j => (Category.assoc ..).symm.trans (H.fac (t s) (i, j))
  have hext : ∀ {W : D} {f g : c.pt ⊗ d.pt ⟶ W}, (∀ i j, c.ι.app i ▷ ι.obj (Y.obj j) ≫
      c.pt ◁ d.ι.app j ≫ f = c.ι.app i ▷ ι.obj (Y.obj j) ≫ c.pt ◁ d.ι.app j ≫ g) → f = g :=
    fun h => H.hom_ext fun p =>
      (Category.assoc ..).trans ((h p.1 p.2).trans (Category.assoc ..).symm)
  have hE : ∀ {i : I} {W : D} {f g : ι.obj (X.obj i) ⊗ d.pt ⟶ W},
      (∀ j, ι.obj (X.obj i) ◁ d.ι.app j ≫ f = ι.obj (X.obj i) ◁ d.ι.app j ≫ g) → f = g :=
    fun {i} _ _ _ h => (E i).hom_ext h
  refine ⟨{ desc := fun s => H.desc (t s), fac := fun s i => hE fun j => ?_
            uniq := fun s m hm => hext fun i j => ?_ }⟩
  · exact (whisker_exchange_assoc ..).trans (hfac s i j)
  · rw [hfac]
    exact (whisker_exchange_assoc ..).symm.trans (congrArg (_ ≫ ·) (hm i))

variable [HasColimitsOfSize.{v, v} D]

/-- If the tensor product of ind-objects is the colimit of the tensor products, then it preserves
all small colimits in its second variable. -/
theorem preservesColimits_tensorLeft (M : D) : PreservesColimitsOfSize.{v, v} (tensorLeft M) := by
  obtain ⟨J, _, _, X, c, rfl, ⟨hc⟩⟩ := hd M
  exact preservesColimits_obj_of_isColimit (curriedTensor D) hc
    (fun j => preservesColimits_tensorLeft_obj ι (X.obj j))
    fun M => ⟨fun hc => nonempty_isColimit_tensorRight hd hι hc M⟩

/-- If the tensor product of ind-objects is the colimit of the tensor products, then it preserves
all small colimits in its first variable. -/
theorem preservesColimits_tensorRight (M : D) : PreservesColimitsOfSize.{v, v} (tensorRight M) := by
  obtain ⟨J, _, _, X, c, rfl, ⟨hc⟩⟩ := hd M
  have := preservesColimits_tensorLeft hd hι
  exact preservesColimits_obj_of_isColimit (curriedTensor D).flip hc
    (fun j => preservesColimits_tensorRight_obj ι (X.obj j))
    fun M => inferInstanceAs (PreservesColimit _ (tensorLeft M))

end Cocontinuous

/-- A cocompletion of `C` is, without its tensor product, the category of ind-objects of `C`. -/
theorem IsCocompletion.exists_equivalence_ind [BraidedCategory C] [Abelian D]
    (h : IsCocompletion ι) : ∃ E : D ≌ Ind C, Nonempty (ι ⋙ E.functor ≅ Ind.yoneda) := by
  have := h.full
  have := h.faithful
  have := h.hasColimits
  have : HasFilteredColimitsOfSize.{v, v} D := ⟨fun _ _ _ => inferInstance⟩
  refine PrTensorLemmas.exists_equivalence_ind h.isFinitelyPresentable fun Y => ?_
  obtain ⟨J, _, _, F, c, rfl, hc⟩ := h.exists_filtered_colimit Y
  exact ⟨J, inferInstance, inferInstance, F, c, hc, ⟨Iso.refl _⟩⟩

/-- **The cocompletion is the category of ind-objects**: a monoidal functor from a braided category
`C` with duals and finite colimits to an abelian category `D` is the cocompletion of `C` if and only
if `D` is the category of ind-objects of `C`, the functor being the canonical one, and the tensor
product in `D` is `colim Xᵢ ⊗ colim Yⱼ = colim (Xᵢ ⊗ Yⱼ)`.  The braiding of `C` then extends. -/
theorem isCocompletion_iff_ind [BraidedCategory C] [RigidCategory C] [HasFiniteColimits C]
    [Abelian D] :
    IsCocompletion ι ↔ (∃ E : D ≌ Ind C, Nonempty (ι ⋙ E.functor ≅ Ind.yoneda)) ∧
      ∀ {I J : Type v} [SmallCategory I] [IsFiltered I] [SmallCategory J] [IsFiltered J]
        (X : I ⥤ C) (Y : J ⥤ C), PreservesColimit₂ (X ⋙ ι) (Y ⋙ ι) (curriedTensor D) := by
  constructor
  · intro h
    have := h.preservesColimits_tensorLeft
    have := h.preservesColimits_tensorRight
    exact ⟨h.exists_equivalence_ind, fun X Y => inferInstance⟩
  · rintro ⟨⟨E, ⟨e⟩⟩, hι⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := PrTensorLemmas.indCompletion_of_equivalence ι Ind.yoneda E e
      PrTensorLemmas.isFinitelyPresentable_indYoneda_obj
      PrTensorLemmas.exists_isColimit_indYoneda
    have hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J)
        (F : J ⥤ C) (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c) := fun M => by
      obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨i⟩⟩ := h5 M
      exact ⟨J, inferInstance, inferInstance, F, c.extend i.hom, rfl, ⟨hc.extendIso i.hom⟩⟩
    have hD : HasColimitsOfSize.{v, v} D := Adjunction.has_colimits_of_equivalence E.functor
    have hl := preservesColimits_tensorLeft hd hι
    have hr := preservesColimits_tensorRight hd hι
    let i : ι ≅ Ind.yoneda ⋙ E.inverse :=
      ι.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft ι E.unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e E.inverse
    exact {
      full := h1
      faithful := h2
      preservesFiniteColimits :=
        have := comp_preservesFiniteColimits (Ind.yoneda (C := C)) E.inverse
        preservesFiniteColimits_of_natIso i.symm
      hasColimits := hD
      isFinitelyPresentable := h3
      exists_filtered_colimit := hd
      preservesColimits_tensorLeft := hl
      preservesColimits_tensorRight := hr
      exists_braiding := IndExtension.exists_braiding hd h3 }

end TensorCat
