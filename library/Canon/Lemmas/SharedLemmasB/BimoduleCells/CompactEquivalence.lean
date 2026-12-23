/-
Bimodule functors in the presentable and in the finitely cocomplete setting.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.MiddleAssociator
import Canon.Lemmas.SharedLemmasB.BimoduleCells.TransferLineators
import Canon.Lemmas.SharedLemmasB.IndCompletions.Extension
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso

/-!
# Bimodule categories and their compact objects

For compactly generated bimodule categories the presentable and the finitely cocomplete setting have
the same bimodule functors: restriction to compact objects is an equivalence, and it respects
identities and composition.

* `SharedLemmasB.isEquivalence_compactRestriction`.
* `SharedLemmasB.compactHom_id`, `SharedLemmasB.compactHom_comp`.
* `SharedLemmasB.compactBimod_regular`: the compact objects of the identity bimodule category.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor HigherFusion
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

open Checks.CompactFunctors (isIndCompletion_ι)

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace SharedLemmasB

variable {k : Type u} [Field k] {C D : TensCat k} (hC : IsTensor C) (hD : IsTensor D)
  {M N : BimodCatB C D} (hM : IsCompactBimod M) (hN : IsCompactBimod N)

/-- A right exact bimodule functor on compact objects extends to a cocontinuous one. -/
theorem essSurj_compactRestriction : (compactRestriction hC hD hM hN).EssSurj where
  mem_essImage F := by
    have := hM.isLocallyFinitelyPresentable
    have := hN.isLocallyFinitelyPresentable
    have := hC.1
    have := hD.1
    have := isMonoidal_isFinitelyPresentable hC
    have := isMonoidal_isFinitelyPresentable hD
    let := compactLeftAction hM.left
    let := compactRightAction hM.right
    let := compactLeftAction hN.left
    let := compactRightAction hN.right
    let := compactBimoduleCategory hM.left hM.right
    let := compactBimoduleCategory hN.left hN.right
    let F₀ : Compact M.carrier ⥤ Compact N.carrier := F.toFunctor
    let l₀ : F₀.LeftLinear (Compact C.carrier) := F.leftLinear
    let r₀ : F₀.RightLinear (Compact D.carrier) := F.rightLinear
    have := M.isLocallyPresentable
    have := N.isLocallyPresentable
    have hJ : TensorCat.IsRightExactLinear k (compactι N.carrier) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    obtain ⟨G, ⟨hG₁, hG₂, hG⟩, ⟨e⟩⟩ := IndCompletions.exists_isCocontinuousLinear
      (isIndCompletion_ι (C := M.carrier)) ⟨inferInstance, inferInstance, inferInstance⟩
      (F.isRightExactLinear.comp hJ)
    have (c : C.carrier) : PreservesColimitsOfSize.{u, u} (tensorLeft c) :=
      (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c).2.2
    have (c : C.carrier) : PreservesColimitsOfSize.{u, u} (tensorRight c) :=
      (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 c).2.2
    have (d : D.carrier) : PreservesColimitsOfSize.{u, u} (tensorLeft d) :=
      (D.isPrTensor.isCocontinuousBilinear_curriedTensor.1 d).2.2
    have (d : D.carrier) : PreservesColimitsOfSize.{u, u} (tensorRight d) :=
      (D.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d).2.2
    have (P : BimodCatB C D) (c : C.carrier) := (P.leftAction_bilinear.1 c).2.2
    have (P : BimodCatB C D) (p : P.carrier) := (P.leftAction_bilinear.2 p).2.2
    have (P : BimodCatB C D) (d : D.carrier) := (P.rightAction_bilinear.1 d).2.2
    have (P : BimodCatB C D) (p : P.carrier) := (P.rightAction_bilinear.2 p).2.2
    obtain ⟨L, hL⟩ := exists_leftLinear_of_iso G hM.left hN.left F₀ l₀ e
    obtain ⟨R, hR⟩ := exists_rightLinear_of_iso G hM.right hN.right F₀ r₀ e
    have hmid (c : Compact C.carrier) (m : Compact M.carrier) (d : Compact D.carrier) :
        G.map (TensorCat.BimoduleCategory.middleAssocIso c.obj m.obj d.obj).hom ≫
            δₗ G c.obj (m.obj ⊙ᵣ d.obj) ≫ (c.obj ⊴ₗ δᵣ G m.obj d.obj) =
          δᵣ G (c.obj ⊙ₗ m.obj) d.obj ≫ (δₗ G c.obj m.obj ⊵ᵣ d.obj) ≫
            (TensorCat.BimoduleCategory.middleAssocIso c.obj (G.obj m.obj) d.obj).hom := by
      let e' (m : Compact M.carrier) : G.obj m.obj ≅ (F₀.obj m).obj := e.app m
      have h₁ : δₗ G c.obj (m.obj ⊙ᵣ d.obj) ≫ (c.obj ⊴ₗ (e' (m ⊙ᵣ d)).hom) =
          (e' (c ⊙ₗ m ⊙ᵣ d)).hom ≫ (δₗ F₀ c (m ⊙ᵣ d)).hom := hL c (m ⊙ᵣ d)
      have h₂ : δᵣ G m.obj d.obj ≫ ((e' m).hom ⊵ᵣ d.obj) =
          (e' (m ⊙ᵣ d)).hom ≫ (δᵣ F₀ m d).hom := hR m d
      have h₃ : δᵣ G (c.obj ⊙ₗ m.obj) d.obj ≫ ((e' (c ⊙ₗ m)).hom ⊵ᵣ d.obj) =
          (e' ((c ⊙ₗ m) ⊙ᵣ d)).hom ≫ (δᵣ F₀ (c ⊙ₗ m) d).hom := hR (c ⊙ₗ m) d
      have h₄ : δₗ G c.obj m.obj ≫ (c.obj ⊴ₗ (e' m).hom) =
          (e' (c ⊙ₗ m)).hom ≫ (δₗ F₀ c m).hom := hL c m
      have h₅ : G.map (TensorCat.BimoduleCategory.middleAssocIso c.obj m.obj d.obj).hom ≫
          (e' (c ⊙ₗ m ⊙ᵣ d)).hom = (e' ((c ⊙ₗ m) ⊙ᵣ d)).hom ≫
            (F₀.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom).hom :=
        e.hom.naturality (TensorCat.BimoduleCategory.middleAssocIso c m d).hom
      have h₆ : (F₀.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom).hom ≫
          (δₗ F₀ c (m ⊙ᵣ d)).hom ≫ (c.obj ⊴ₗ (δᵣ F₀ m d).hom) =
          (δᵣ F₀ (c ⊙ₗ m) d).hom ≫ ((δₗ F₀ c m).hom ⊵ᵣ d.obj) ≫
            (TensorCat.BimoduleCategory.middleAssocIso c.obj (F₀.obj m).obj d.obj).hom :=
        congrArg (·.hom) (F.middle c m d)
      have h₇ : (c.obj ⊴ₗ (e' m).hom) ⊵ᵣ d.obj ≫
          (TensorCat.BimoduleCategory.middleAssocIso c.obj (F₀.obj m).obj d.obj).hom =
          (TensorCat.BimoduleCategory.middleAssocIso c.obj (G.obj m.obj) d.obj).hom ≫
            c.obj ⊴ₗ ((e' m).hom ⊵ᵣ d.obj) := by
        simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c.obj)
          (e' m).hom (𝟙 d.obj)
      have : IsIso (c.obj ⊴ₗ ((e' m).hom ⊵ᵣ d.obj)) := inferInstance
      rw [← cancel_mono (c.obj ⊴ₗ ((e' m).hom ⊵ᵣ d.obj))]
      simp only [Category.assoc]
      rw [← h₇, ← MonoidalLeftAction.actionHomRight_comp, h₂,
        MonoidalLeftAction.actionHomRight_comp, reassoc_of% h₁, reassoc_of% h₅, h₆,
        ← reassoc_of% h₃, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, h₄]
    let H : M ⟶ N :=
      ⟨{ toFunctor := G
         leftLinear := L
         rightLinear := R
         isRightExactLinear := ⟨hG₁, hG₂, PreservesColimitsOfSize.preservesFiniteColimits G⟩
         middle := middle_of_compact G hmid }, hG⟩
    have hH : PreservesCompactObjects G := fun X hX =>
      have : IsFinitelyPresentable.{u} ((F₀ ⋙ compactι N.carrier).obj ⟨X, hX⟩) :=
        (F₀.obj ⟨X, hX⟩).property
      isCardinalPresentable_of_iso (e.app ⟨X, hX⟩).symm _
    refine ⟨⟨H, hH⟩, ⟨?_⟩⟩
    let i : ((compactRestriction hC hD hM hN).obj ⟨H, hH⟩).toFunctor ≅ F₀ :=
      NatIso.ofComponents (fun m => ObjectProperty.isoMk _ (e.app m)) fun f => by
        ext
        exact e.hom.naturality f
    have hi : TensorCat.IsBimoduleTransformation (Compact C.carrier) (Compact D.carrier) i.hom := by
      constructor
      · intro c m
        ext
        exact hL c m
      · intro m d
        ext
        exact hR m d
    exact ⟨⟨i.hom, hi⟩, ⟨i.inv, hi.of_hom_inv_id i.hom_inv_id i.inv_hom_id⟩,
      Subtype.ext i.hom_inv_id, Subtype.ext i.inv_hom_id⟩

/-- **The two settings of bimodule categories agree on compactly generated ones.** Restriction to
compact objects is an equivalence between the cocontinuous bimodule functors that preserve compact
objects and the right exact bimodule functors between the categories of compact objects. -/
theorem isEquivalence_compactRestriction : (compactRestriction hC hD hM hN).IsEquivalence where
  faithful := faithful_compactRestriction hC hD hM hN
  full := full_compactRestriction hC hD hM hN
  essSurj := essSurj_compactRestriction hC hD hM hN

/-- Restriction to compact objects preserves identities. -/
theorem compactHom_id :
    compactHom hC hD hM hM (𝟙 M) (fun _ h => h) = 𝟙 (compactBimod hC hD M hM) :=
  rfl

/-- Restriction to compact objects preserves composition. -/
theorem compactHom_comp {P : BimodCatB C D} (hP : IsCompactBimod P) (F : M ⟶ N) (G : N ⟶ P)
    (hF : PreservesCompactObjects F.toBimoduleFunctor.toFunctor)
    (hG : PreservesCompactObjects G.toBimoduleFunctor.toFunctor) :
    compactHom hC hD hM hP (F ≫ G) (fun X hX => hG _ (hF X hX)) =
      compactHom hC hD hM hN F hF ≫ compactHom hC hD hN hP G hG :=
  rfl

include hC in
/-- The identity bimodule category of a compactly generated tensor category is compactly
generated. -/
theorem isCompactBimod_regular : IsCompactBimod (BimodCatB.regular C) :=
  ⟨hC.1, fun _ _ h h' => hC.2.2 _ _ h h', fun _ _ h h' => hC.2.2 _ _ h h'⟩

/-- The compact objects of the identity bimodule category are the identity bimodule category of the
compact objects. -/
theorem compactBimod_regular :
    compactBimod hC hC (BimodCatB.regular C) (isCompactBimod_regular hC) =
      BimodCatC.regular (compactTensor C hC) :=
  rfl

end SharedLemmasB
