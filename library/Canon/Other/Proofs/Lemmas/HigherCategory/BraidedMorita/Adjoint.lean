import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction
import Canon.Other.Proofs.Lemmas.Category.Action.Adjunction
import Canon.Other.Proofs.Lemmas.Category.Action.IndFusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Adjoint
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints of centred bimodule functors

Over cocomplete multifusion categories, the adjoint functors of a compact-preserving centred
bimodule functor between finite semisimple centred bimodule categories are centred bimodule
functors, and form adjunctions in the 2-category of centred bimodule categories.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

section Transpose

variable {k : Type w} [CommRing k] {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {P : E ⥤ DrinfeldCenter C} [P.Monoidal] {Q : E ⥤ DrinfeldCenter D} [Q.Monoidal]
  {M N : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M] [Category.{v} N] [Preadditive N]
  [Linear k N] [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {ηM : CenteredStructure k P Q M} {ηN : CenteredStructure k P Q N}

/-- A centred bimodule functor commutes with the centred structures also when read through the
inverses of its comparisons. -/
theorem BimoduleFunctor.IsCentered.δ_comp {S : BimoduleFunctor k C D M N}
    (h : S.IsCentered ηM ηN) (a : E) (m : M) :
    δₗ S.toFunctor (P.obj a).1 m ≫ (ηN.iso a (S.toFunctor.obj m)).hom =
      S.toFunctor.map (ηM.iso a m).hom ≫ δᵣ S.toFunctor m (Q.obj a).1 := by
  rw [← cancel_mono (μᵣ S.toFunctor m (Q.obj a).1), Category.assoc, Category.assoc, ← h a m]
  simp

end Transpose

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}
  {M N : FiniteSemisimpleBimodule C D} (S : M ⟶ N)

/-- A right adjoint of the underlying functor of a compact-preserving centred bimodule functor is
part of an adjunction in the 2-category of centred bimodule categories. -/
theorem exists_bicategoryAdjunction_right {R : N.carrier ⥤ M.carrier} [R.Additive] [R.Linear k]
    [PreservesColimitsOfSize.{v, v} R] (hR : IsCompactPreserving R)
    (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (adj : (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor ⊣ R) :
    ∃ T : N ⟶ M, Nonempty (Bicategory.Adjunction S T) := by
  obtain ⟨hCa, hCi⟩ := hC
  obtain ⟨hDa, hDi⟩ := hD
  let := hCa.abelian
  let := hDa.abelian
  let laxL : R.LaxLeftLinear C.carrier := rightAdjointLaxLeftLinear adj
  let laxR : R.LaxRightLinear D.carrier := rightAdjointLaxRightLinear adj
  have hl : ∀ (c : C.carrier) (n : N.carrier), IsIso (μₗ R c n) :=
    isIso_μₗ_of_indFusion k R N.preservesColimits_left' M.preservesColimits_left'
  have hr : ∀ (n : N.carrier) (d : D.carrier), IsIso (μᵣ R n d) :=
    isIso_μᵣ_of_indFusion k R N.preservesColimits_right' M.preservesColimits_right'
  have cl : ∀ (c : C.carrier) (n : N.carrier),
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (μₗ R c n) ≫
      adj.counit.app _ = δₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c (R.obj n) ≫
        c ⊴ₗ adj.counit.app n := fun c n ↦ by
      with_unfolding_all
        exact map_homEquiv_counit adj
          (δₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c (R.obj n) ≫
            c ⊴ₗ adj.counit.app n)
  have cr : ∀ (n : N.carrier) (d : D.carrier),
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (μᵣ R n d) ≫
      adj.counit.app _ = δᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor (R.obj n) d ≫
        adj.counit.app n ⊵ᵣ d := fun n d ↦ by
      with_unfolding_all
        exact map_homEquiv_counit adj
          (δᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor (R.obj n) d ≫
            adj.counit.app n ⊵ᵣ d)
  let rl : R.LeftLinear C.carrier := leftLinearOfIso (fun c n ↦ @asIso _ _ _ _ (μₗ R c n) (hl c n))
    (μₗ_naturality_left R) (fun c _ _ f ↦ μₗ_naturality_right R c f)
    (μₗ_associativity R) (μₗ_unitality R)
  let rr : R.RightLinear D.carrier := rightLinearOfIso (fun n d ↦
      @asIso _ _ _ _ (μᵣ R n d) (hr n d))
    (fun n _ _ f ↦ μᵣ_naturality_right R n f) (fun f d ↦ μᵣ_naturality_left R f d)
    (μᵣ_associativity R) (μᵣ_unitality R)
  have δm : ∀ (c : C.carrier) (m : M.carrier) (d : D.carrier),
      δᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor (c ⊙ₗ m) d ≫
        δₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c m ⊵ᵣ d ≫
          (BimoduleCategory.middle k c
            ((FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.obj m) d).hom =
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map
          (BimoduleCategory.middle k c m d).hom ≫
        δₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c (m ⊙ᵣ d) ≫
          c ⊴ₗ δᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor m d := by
    intro c m d
    rw [← cancel_mono (c ⊴ₗ μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor m d ≫
        μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c (m ⊙ᵣ d))]
    simp only [Category.assoc]
    rw [← (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).μ_middle,
        ← MonoidalRightAction.comp_actionHomLeft_assoc,
        Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
  let T' : BimoduleFunctor k C.carrier D.carrier N.carrier M.carrier :=
    { toFunctor := R
      rightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
      leftLinear := rl
      rightLinear := rr
      μ_middle := fun c n d ↦ (adj.homEquiv _ _).symm.injective (by
        simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
        erw [adj.counit_naturality, reassoc_of% cr, δᵣ_naturality_left_assoc,
          ← MonoidalRightAction.comp_actionHomLeft_assoc, cl,
          MonoidalRightAction.comp_actionHomLeft_assoc,
          BimoduleCategory.middle_naturality, reassoc_of%
            δm c (R.obj n) d,
          cl, δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, ← cr,
          MonoidalLeftAction.actionHomRight_comp]
        rfl) }
  have centred : ∀ {E : Type u} [Category.{v} E] [MonoidalCategory E]
      {F : E ⥤ DrinfeldCenter C.carrier} [F.Monoidal]
      {G : E ⥤ DrinfeldCenter D.carrier} [G.Monoidal]
      (ηM : CenteredStructure k F G M.carrier) (ηN : CenteredStructure k F G N.carrier),
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).IsCentered ηM ηN → T'.IsCentered ηN ηM := by
    intro E _ _ F _ G _ ηM ηN h a n
    refine (adj.homEquiv _ _).symm.injective ?_
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    erw [adj.counit_naturality, reassoc_of% cl, ηN.naturality_right, reassoc_of% h.δ_comp, cr]
  refine ⟨{ functor := T', preservesColimits := ‹_›, compactPreserving := hR
            centered_left := centred _ _ S.centered_left
            centered_right := centred _ _ S.centered_right },
    ⟨{ unit := ?_, counit := ?_, left_triangle := ?_, right_triangle := ?_ }⟩⟩
  · refine ⟨adj.unit, fun c m ↦ ?_, fun m d ↦ ?_⟩
    · change 𝟙 _ ≫ adj.unit.app _ = c ⊴ₗ adj.unit.app m ≫
        μₗ R c _ ≫ R.map (μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c m)
      refine (adj.homEquiv _ _).symm.injective ?_
      simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, Category.id_comp]
      erw [adj.counit_naturality, reassoc_of% cl, δₗ_naturality_right_assoc,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, adj.left_triangle_components]
      simp
    · change 𝟙 _ ≫ adj.unit.app _ = adj.unit.app m ⊵ᵣ d ≫
        μᵣ R _ d ≫ R.map (μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor m d)
      refine (adj.homEquiv _ _).symm.injective ?_
      simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, Category.id_comp]
      erw [adj.counit_naturality, reassoc_of% cr, δᵣ_naturality_left_assoc,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, adj.left_triangle_components]
      simp
  · refine ⟨adj.counit, fun c n ↦ ?_, fun n d ↦ ?_⟩
    · change (μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c _ ≫
        (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (μₗ R c n)) ≫
        adj.counit.app _ =
          c ⊴ₗ adj.counit.app n ≫ 𝟙 _
      rw [Category.assoc, cl]
      simp
    · change (μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor _ d ≫
        (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (μᵣ R n d)) ≫
        adj.counit.app _ =
          adj.counit.app n ⊵ᵣ d ≫ 𝟙 _
      rw [Category.assoc, cr]
      simp
  · refine FiniteSemisimpleBimodule.hom₂_ext fun X ↦ ?_
    simp [Bicategory.leftZigzag, bicategoricalComp]
    change (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (adj.unit.app X) ≫ 𝟙 _ ≫
      adj.counit.app ((FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.obj X) = 𝟙 _ ≫ 𝟙 _
    simp
  · refine FiniteSemisimpleBimodule.hom₂_ext fun X ↦ ?_
    simp [Bicategory.rightZigzag, bicategoricalComp]
    change adj.unit.app (R.obj X) ≫ 𝟙 _ ≫ R.map (adj.counit.app X) = 𝟙 _ ≫ 𝟙 _
    simp

/-- A left adjoint of the underlying functor of a compact-preserving centred bimodule functor is
part of an adjunction in the 2-category of centred bimodule categories. -/
theorem exists_bicategoryAdjunction_left {L : N.carrier ⥤ M.carrier} [L.Additive] [L.Linear k]
    [PreservesColimitsOfSize.{v, v} L] (hL : IsCompactPreserving L)
    (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (adj : L ⊣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor) :
    ∃ T : N ⟶ M, Nonempty (Bicategory.Adjunction T S) := by
  obtain ⟨hCa, hCi⟩ := hC
  obtain ⟨hDa, hDi⟩ := hD
  let := hCa.abelian
  let := hDa.abelian
  let oplaxL : L.OplaxLeftLinear C.carrier := leftAdjointOplaxLeftLinear adj
  let oplaxR : L.OplaxRightLinear D.carrier := leftAdjointOplaxRightLinear adj
  have hl : ∀ (c : C.carrier) (n : N.carrier), IsIso (δₗ L c n) :=
    isIso_δₗ_of_indFusion k L N.preservesColimits_left' M.preservesColimits_left'
  have hr : ∀ (n : N.carrier) (d : D.carrier), IsIso (δᵣ L n d) :=
    isIso_δᵣ_of_indFusion k L N.preservesColimits_right' M.preservesColimits_right'
  have cl : ∀ (c : C.carrier) (n : N.carrier), adj.unit.app _ ≫
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (δₗ L c n) =
      c ⊴ₗ adj.unit.app n ≫
          μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c (L.obj n) :=
    fun c n ↦ unit_map_homEquiv_symm adj
      (c ⊴ₗ adj.unit.app n ≫
          μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c (L.obj n))
  have cr : ∀ (n : N.carrier) (d : D.carrier), adj.unit.app _ ≫
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (δᵣ L n d) =
      adj.unit.app n ⊵ᵣ d ≫
          μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor (L.obj n) d :=
    fun n d ↦ unit_map_homEquiv_symm adj
      (adj.unit.app n ⊵ᵣ d ≫
          μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor (L.obj n) d)
  let rl : L.LeftLinear C.carrier := leftLinearOfIsIsoδ L hl
  let rr : L.RightLinear D.carrier := rightLinearOfIsIsoδ L hr
  have middle : ∀ (c : C.carrier) (n : N.carrier) (d : D.carrier),
      δᵣ L (c ⊙ₗ n) d ≫ δₗ L c n ⊵ᵣ d ≫ (BimoduleCategory.middle k c (L.obj n) d).hom =
        L.map (BimoduleCategory.middle k c n d).hom ≫ δₗ L c (n ⊙ᵣ d) ≫ c ⊴ₗ δᵣ L n d := by
    intro c n d
    refine (adj.homEquiv _ _).injective ?_
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    erw [reassoc_of% cr, ← μᵣ_naturality_left_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, cl,
      MonoidalRightAction.comp_actionHomLeft_assoc,
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).μ_middle, reassoc_of%
        BimoduleCategory.middle_naturality (k := k) c (adj.unit.app n) d,
      adj.unit_naturality_assoc, reassoc_of% cl, ← μₗ_naturality_right,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, cr]
  let T' : BimoduleFunctor k C.carrier D.carrier N.carrier M.carrier :=
    { toFunctor := L
      rightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
      leftLinear := rl
      rightLinear := rr
      μ_middle := fun c n d ↦ by
        rw [← cancel_epi (δᵣ L (c ⊙ₗ n) d ≫ δₗ L c n ⊵ᵣ d)]
        simp only [Category.assoc]
        rw [reassoc_of% middle c n d, ← MonoidalRightAction.comp_actionHomLeft_assoc,
          Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
          Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
          ← MonoidalLeftAction.actionHomRight_comp_assoc,
          Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id,
          Category.id_comp, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id] }
  have centred : ∀ {E : Type u} [Category.{v} E] [MonoidalCategory E]
      {F : E ⥤ DrinfeldCenter C.carrier} [F.Monoidal]
      {G : E ⥤ DrinfeldCenter D.carrier} [G.Monoidal]
      (ηM : CenteredStructure k F G M.carrier) (ηN : CenteredStructure k F G N.carrier),
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).IsCentered ηM ηN → T'.IsCentered ηN ηM := by
    intro E _ _ F _ G _ ηM ηN h a n
    have e : δₗ L (F.obj a).1 n ≫ (ηM.iso a (L.obj n)).hom =
        L.map (ηN.iso a n).hom ≫ δᵣ L n (G.obj a).1 := by
      refine (adj.homEquiv _ _).injective ?_
      simp only [Adjunction.homEquiv_unit, Functor.map_comp]
      erw [reassoc_of% cl, h, adj.unit_naturality_assoc, cr,
        reassoc_of% ηN.naturality_right a (adj.unit.app n)]
    rw [← cancel_epi (δₗ L (F.obj a).1 n)]
    erw [reassoc_of% e, Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  refine ⟨{ functor := T', preservesColimits := ‹_›, compactPreserving := hL
            centered_left := centred _ _ S.centered_left
            centered_right := centred _ _ S.centered_right },
    ⟨{ unit := ?_, counit := ?_, left_triangle := ?_, right_triangle := ?_ }⟩⟩
  · refine ⟨adj.unit, fun c n ↦ ?_, fun n d ↦ ?_⟩
    · change 𝟙 _ ≫ adj.unit.app _ = c ⊴ₗ adj.unit.app n ≫
        μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c _ ≫
          (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (μₗ L c n)
      erw [← reassoc_of% cl, ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
      simp
    · change 𝟙 _ ≫ adj.unit.app _ = adj.unit.app n ⊵ᵣ d ≫
        μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor _ d ≫
          (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (μᵣ L n d)
      erw [← reassoc_of% cr, ← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ]
      simp
  · refine ⟨adj.counit, fun c m ↦ ?_, fun m d ↦ ?_⟩
    · change (μₗ L c _ ≫ L.map
        (μₗ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor c m)) ≫
        adj.counit.app _ = c ⊴ₗ adj.counit.app m ≫ 𝟙 _
      rw [← cancel_epi (δₗ L c _)]
      simp only [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc, Category.comp_id]
      refine (adj.homEquiv _ _).injective ?_
      simp only [Adjunction.homEquiv_unit, Functor.map_comp]
      erw [adj.unit_naturality_assoc, adj.right_triangle_components, reassoc_of% cl,
        ← μₗ_naturality_right, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        adj.right_triangle_components]
      simp
    · change (μᵣ L _ d ≫ L.map
        (μᵣ (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor m d)) ≫
        adj.counit.app _ = adj.counit.app m ⊵ᵣ d ≫ 𝟙 _
      rw [← cancel_epi (δᵣ L _ d)]
      simp only [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc, Category.comp_id]
      refine (adj.homEquiv _ _).injective ?_
      simp only [Adjunction.homEquiv_unit, Functor.map_comp]
      erw [adj.unit_naturality_assoc, adj.right_triangle_components, reassoc_of% cr,
        ← μᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        adj.right_triangle_components]
      simp
  · refine FiniteSemisimpleBimodule.hom₂_ext fun X ↦ ?_
    simp [Bicategory.leftZigzag, bicategoricalComp]
    change L.map (adj.unit.app X) ≫ 𝟙 _ ≫ adj.counit.app (L.obj X) = 𝟙 _ ≫ 𝟙 _
    simp
  · refine FiniteSemisimpleBimodule.hom₂_ext fun X ↦ ?_
    simp [Bicategory.rightZigzag, bicategoricalComp]
    change adj.unit.app ((FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.obj X) ≫ 𝟙 _ ≫
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor.map (adj.counit.app X) = 𝟙 _ ≫ 𝟙 _
    simp

/-- Every 1-morphism of the 2-category of finite semisimple centred bimodule categories between
multifusion central algebras has a left and a right adjoint. -/
theorem exists_bicategoryAdjunctions (hC : C.IsMultifusion) (hD : D.IsMultifusion) :
    ∃ T T' : N ⟶ M, Nonempty (Bicategory.Adjunction T S) ∧
      Nonempty (Bicategory.Adjunction S T') := by
  obtain ⟨hMa, hMi⟩ := M.isFiniteSemisimple
  obtain ⟨hNa, hNi⟩ := N.isFiniteSemisimple
  let := hMa.abelian
  let := hNa.abelian
  obtain ⟨hadd, hlin, -⟩ := (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).rightExactLinear
  have := S.preservesColimits
  obtain ⟨⟨R, _, _, _, hR, ⟨adjR⟩⟩, ⟨L, _, _, _, hL, ⟨adjL⟩⟩⟩ :=
    IsIndFiniteSemisimple.exists_adjoints k
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor S).toFunctor S.compactPreserving
  obtain ⟨T', hT'⟩ := exists_bicategoryAdjunction_right S hR hC hD adjR
  obtain ⟨T, hT⟩ := exists_bicategoryAdjunction_left S hL hC hD adjL
  exact ⟨T, T', hT, hT'⟩

omit S in
/-- An adjunction in the 2-category of centred bimodule categories is an adjunction of bimodule
functors. -/
theorem nonempty_bimoduleFunctorAdjunction {T : M ⟶ N} {T' : N ⟶ M}
    (h : Bicategory.Adjunction T T') :
    Nonempty (BimoduleFunctorAdjunction (FiniteSemisimpleBimodule.Hom.bimoduleFunctor T)
      (FiniteSemisimpleBimodule.Hom.bimoduleFunctor T')) := by
  refine ⟨{ adj := { unit := h.unit.toNatTrans, counit := h.counit.toNatTrans,
                     left_triangle_components := fun X ↦ ?_,
                     right_triangle_components := fun X ↦ ?_ }
            unit := h.unit, counit := h.counit, unit_toNatTrans := rfl
            counit_toNatTrans := rfl }⟩
  · have := congrArg (fun t ↦ t.toNatTrans.app X) h.left_triangle
    simp [Bicategory.leftZigzag, bicategoricalComp] at this
    change (FiniteSemisimpleBimodule.Hom.bimoduleFunctor T).toFunctor.map
      (h.unit.toNatTrans.app X) ≫ 𝟙 _ ≫ h.counit.toNatTrans.app
        ((FiniteSemisimpleBimodule.Hom.bimoduleFunctor T).toFunctor.obj X) = 𝟙 _ ≫ 𝟙 _ at this
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans this).trans (Category.id_comp _)
  · have := congrArg (fun t ↦ t.toNatTrans.app X) h.right_triangle
    simp [Bicategory.rightZigzag, bicategoricalComp] at this
    change h.unit.toNatTrans.app
      ((FiniteSemisimpleBimodule.Hom.bimoduleFunctor T').toFunctor.obj X) ≫ 𝟙 _ ≫
        (FiniteSemisimpleBimodule.Hom.bimoduleFunctor T').toFunctor.map
          (h.counit.toNatTrans.app X) = 𝟙 _ ≫ 𝟙 _ at this
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans this).trans (Category.id_comp _)

omit S in
/-- Between finite semisimple centred bimodules over multifusion central algebras, every
compact-preserving functor has compact-preserving left and right adjoints whose units and counits
are bimodule transformations. -/
theorem exists_bimoduleFunctorAdjunctions {X Y : CenteredBimodule C D} (hC : C.IsMultifusion)
    (hD : D.IsMultifusion) (hX : X.IsFiniteSemisimple) (hY : Y.IsFiniteSemisimple)
    (F : CenteredBimodule.Hom X Y) (hF : IsCompactPreserving F.functor.toFunctor) :
    ∃ T T' : CenteredBimodule.Hom Y X, IsCompactPreserving T.functor.toFunctor ∧
      IsCompactPreserving T'.functor.toFunctor ∧
      Nonempty (BimoduleFunctorAdjunction T.functor F.functor) ∧
      Nonempty (BimoduleFunctorAdjunction F.functor T'.functor) := by
  let X' : FiniteSemisimpleBimodule C D := ⟨X, hX⟩
  let Y' : FiniteSemisimpleBimodule C D := ⟨Y, hY⟩
  let F' : X' ⟶ Y' := { toHom := F, compactPreserving := hF }
  obtain ⟨T, T', ⟨hT⟩, ⟨hT'⟩⟩ := exists_bicategoryAdjunctions F' hC hD
  exact ⟨T.toHom, T'.toHom, T.compactPreserving, T'.compactPreserving,
    nonempty_bimoduleFunctorAdjunction hT, nonempty_bimoduleFunctorAdjunction hT'⟩

end Canon
