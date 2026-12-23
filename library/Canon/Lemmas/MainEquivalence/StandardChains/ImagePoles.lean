import Canon.Lemmas.MainEquivalence.StandardChains.StepPoles

/-!
# Small poles of images of chains

A map of chains that keeps the parameters, all labels and all inputs keeps small poles.

## Main results

* `MainEquivalence.HasSmallPoles.image`, `MainEquivalence.HasSmallPoles.of_image`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral PositiveGradedBialgebra FactorisationOperation
open LanglandsTheory (aroundAll)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.LoopFamilies
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory (NodeFunctions mapUnit)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] in
/-- Functions go back along an isomorphism of discs. -/
theorem map_inv_functions {D D' : PuncturedDiscData X} (f : D ⟶ D') [IsIso f]
    (a : functionsFunctor.obj D') :
    (functionsFunctor.map f).hom ((functionsFunctor.map (inv f)).hom a) = a := by
  have h := (functionsFunctor.map_comp (inv f) f).symm.trans
    ((congrArg functionsFunctor.map (IsIso.inv_hom_id f)).trans (functionsFunctor.map_id _))
  exact congr(($h).hom a)

/-- The ideal of the graphs along an isomorphism of discs. -/
theorem map_graphsFunctionsIdeal_of_isIso {D D' : PuncturedDiscData X} (f : D ⟶ D') [IsIso f] :
    (graphsFunctionsIdeal D).map (functionsFunctor.map f).hom.toRingHom =
      graphsFunctionsIdeal D' := by
  refine le_antisymm (map_graphsFunctionsIdeal_le f) fun a ha => ?_
  have h := map_graphsFunctionsIdeal_le (inv f) (Ideal.mem_map_of_mem _ ha)
  exact map_inv_functions f a ▸ Ideal.mem_map_of_mem _ h

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {B C : ChainPoint.{u, v} X (hopfGroup k H)} (m : ChainPoint.Hom B C) [IsIso m.map]
  (hm : inputsBelow m.operation = heckeInputs B.operation)
  (hl : Function.Surjective (labelMap m.operation))

omit [IsAlgClosed k] in
/-- The discs of a node and of its lift are isomorphic. -/
theorem isIso_imageHom (n : ChainNode C.operation) :
    IsIso (imageHom m (le_refl (n.lift m.operation))) := by
  have h := isIso_liftDiscHom m.operation m.map m.points_eq n
  have e : imageHom m (le_refl (n.lift m.operation)) =
    ChainPoint.liftDiscHom m.operation m.map m.points_eq n := PuncturedDiscData.Hom.ext
      (Category.id_comp _)
  exact e ▸ h

include hm hl in
omit [IsAlgClosed k] [IsIso m.map] in
/-- The first cut of an image. -/
theorem lift_inputs_eq_empty {n : ChainNode C.operation}
    (hn : n.support = Set.univ ∧ n.punctured = ∅ ∧ n.inputs = ∅) :
    (n.lift m.operation).support = Set.univ ∧ (n.lift m.operation).punctured = ∅ ∧
      (n.lift m.operation).inputs = ∅ := by
  refine ⟨?_, ?_, (inputs_lift_of_inputsBelow_eq hm n).trans ?_⟩
  · exact (congrArg _ hn.1).trans (Set.image_univ.trans hl.range_eq)
  · exact (congrArg _ hn.2.1).trans (Set.image_empty _)
  · rw [hn.2.2]
    exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h

include hm hl in
omit [IsAlgClosed k] [IsIso m.map] in
/-- The last cut of an image. -/
theorem lift_inputs_eq_heckeInputs {n : ChainNode C.operation}
    (hn : n.support = Set.univ ∧ n.punctured = ∅ ∧ n.inputs = heckeInputs C.operation) :
    (n.lift m.operation).support = Set.univ ∧ (n.lift m.operation).punctured = ∅ ∧
      (n.lift m.operation).inputs = heckeInputs B.operation := by
  refine ⟨?_, ?_, (inputs_lift_of_inputsBelow_eq hm n).trans ?_⟩
  · exact (congrArg _ hn.1).trans (Set.image_univ.trans hl.range_eq)
  · exact (congrArg _ hn.2.1).trans (Set.image_empty _)
  · rw [hn.2.2, ← hm]
    exact Set.Subset.antisymm (fun _ => mem_inputsBelow)
      fun b ⟨hb, d, _, h, h'⟩ => ⟨hb, d, mem_heckeInputs_pre hb h h', h, h'⟩

include hm hl in
/-- **Small poles of an image** with the same labels and inputs. -/
theorem HasSmallPoles.image (h : HasSmallPoles T κ B) : HasSmallPoles T κ C := by
  intro n₀ n₁ N h₀ h₁ hn₀ hn₁ hN s₀ hs₀ s₁ hs₁ b hb f u hf hu V χ hV hχ η v
  let L (n : ChainNode C.operation) := imageHom m (le_refl (n.lift m.operation))
  have hL (n) : IsIso (L n) := isIso_imageHom m n
  obtain ⟨σ₀, hσ₀, e₀⟩ := exists_imageSection_eq m rfl s₀ hs₀
  obtain ⟨σ₁, hσ₁, e₁⟩ := exists_imageSection_eq m rfl s₁ hs₁
  obtain ⟨b', hb', -⟩ := existsUnique_isMove (ChainNode.lift_monotone m.operation h₁)
    (ChainNode.lift_monotone m.operation h₀) hσ₁ hσ₀
  obtain rfl : b = imageMap m le_rfl ≫ b' := by
    subst e₀ e₁
    exact hb.unique (isMove_image m le_rfl le_rfl le_rfl hb')
  let F (n) := functionsFunctor.map (L n)
  have hF (n) : Function.Injective (F n).hom :=
    Function.LeftInverse.injective (g := (inv (F n)).hom) fun a =>
      congr(($(IsIso.hom_inv_id (F n))).hom a)
  have e (a) : (F N).hom ((functionsFunctor.map (ChainNode.discHom B.disjoint
      (ChainNode.lift_monotone m.operation h₀))).hom a) =
      (functionsFunctor.map (ChainNode.discHom C.disjoint h₀)).hom ((F n₀).hom a) :=
    map_map_functions ((Category.id_comp _).trans (Category.comp_id _).symm) a
  have eu : mapUnit (L N) (mapUnit (inv (L N)) u) = u := Units.ext (map_inv_functions (L N) u.1)
  obtain ⟨a, ha⟩ := h (ChainNode.lift_monotone m.operation h₀)
    (ChainNode.lift_monotone m.operation h₁) (lift_inputs_eq_empty m hm hl hn₀)
    (lift_inputs_eq_heckeInputs m hm hl hn₁)
    ⟨(congrArg _ hN.1).trans (Set.image_univ.trans hl.range_eq),
      (congrArg _ hN.2).trans (Set.image_univ.trans hl.range_eq)⟩ hb'
    (f := (functionsFunctor.map (inv (L n₀))).hom f) (u := mapUnit (inv (L N)) u) (by
      rw [← map_graphsFunctionsIdeal_of_isIso (inv (L n₀)), hf, Ideal.map_span, Set.image_singleton]
      rfl) (hF N (by
      rw [e]
      refine (congrArg _ (map_inv_functions (L n₀) f)).trans (hu.trans ?_)
      exact (map_inv_functions (L N) u.1).symm)) hV hχ η v
  refine ⟨(F n₀).hom a, ?_⟩
  rw [← e, ← ha, map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← congrArg (fun w => w ^ κ χ) eu, ← map_zpow]
    rfl
  · exact congrArg (fun g => pointHom g (FDComod.coeffMap V η v)) (pointMap_comp_testHom
      (functionsFunctor.map (L N)) (AlgHom.id k _) b')

omit [IsAlgClosed k] in
/-- Discs of nodes that restrict to each other are isomorphic. -/
theorem isIso_discHom {n n' : ChainNode B.operation} (h : n ≤ n') (h' : n' ≤ n) :
    IsIso (ChainNode.discHom B.disjoint h) :=
  ⟨ChainNode.discHom B.disjoint h', PuncturedDiscData.Hom.ext (Category.comp_id _),
    PuncturedDiscData.Hom.ext (Category.comp_id _)⟩

include hm hl in
/-- **Small poles of a chain** are those of an image with the same labels and inputs. -/
theorem HasSmallPoles.of_image (hC : (colour C.operation).isHecke = true)
    (h : HasSmallPoles T κ C) : HasSmallPoles T κ B := by
  intro n₀ n₁ N h₀ h₁ hn₀ hn₁ hN s₀ hs₀ s₁ hs₁ b hb f u hf hu V χ hV hχ η v
  let m₀ : ChainNode C.operation := aroundAll (topNode hC) ∅
  let m₁ : ChainNode C.operation :=
    { support := Set.univ
      punctured := ∅
      inputs := heckeInputs C.operation
      isHecke := hC
      punctured_subset := Set.empty_subset _
      inputs_subset := subset_rfl
      mem_of_precedes := fun _ _ h _ => (mem_heckeInputs_of_precedes h).1 }
  have l₀ := lift_inputs_eq_empty m hm hl (n := m₀) ⟨rfl, rfl, rfl⟩
  have l₁ := lift_inputs_eq_heckeInputs m hm hl (n := m₁) ⟨rfl, rfl, rfl⟩
  obtain rfl : n₀ = m₀.lift m.operation := ChainNode.ext (hn₀.1.trans l₀.1.symm)
    (hn₀.2.1.trans l₀.2.1.symm) (hn₀.2.2.trans l₀.2.2.symm)
  obtain rfl : n₁ = m₁.lift m.operation := ChainNode.ext (hn₁.1.trans l₁.1.symm)
    (hn₁.2.1.trans l₁.2.1.symm) (hn₁.2.2.trans l₁.2.2.symm)
  have hM : ((topNode hC).lift m.operation).punctured = Set.univ :=
    Set.image_univ.trans hl.range_eq
  have i₁ : N ≤ (topNode hC).lift m.operation :=
    ⟨(Set.subset_univ _).trans hN.1.ge, fun j _ _ => hM ▸ Set.mem_univ j,
      fun _ _ j _ _ => hM ▸ Set.mem_univ j⟩
  have i₂ : (topNode hC).lift m.operation ≤ N :=
    ⟨(Set.subset_univ _).trans (hM.ge.trans (ChainNode.punctured_subset _)),
      fun j _ _ => hN.2 ▸ Set.mem_univ j, fun _ _ j _ _ => hN.2 ▸ Set.mem_univ j⟩
  let L := imageHom m i₁
  let L₀ := imageHom m (le_refl (m₀.lift m.operation))
  have hL₀ : IsIso L₀ := isIso_imageHom m m₀
  have hL : IsIso L := by
    have := isIso_liftDiscHom m.operation m.map m.points_eq (topNode hC)
    have := isIso_discHom (B := B) i₁ i₂
    exact IsIso.comp_isIso
  have hi : Function.Injective (functionsFunctor.map L).hom :=
    Function.LeftInverse.injective (g := (inv (functionsFunctor.map L)).hom) fun a =>
      congr(($(IsIso.hom_inv_id (functionsFunctor.map L))).hom a)
  have e (a) : (functionsFunctor.map L).hom ((functionsFunctor.map
      (ChainNode.discHom B.disjoint h₀)).hom a) = (functionsFunctor.map (ChainNode.discHom
        C.disjoint (le_topNode hC m₀ ∅))).hom ((functionsFunctor.map L₀).hom a) :=
    map_map_functions (by
      rw [imageHom_map, imageHom_map]
      exact (Category.id_comp _).trans (Category.comp_id _).symm) a
  obtain ⟨a, ha⟩ := h (le_topNode hC m₀ ∅) (le_topNode hC m₁ ∅) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl⟩ (isMove_image m le_rfl le_rfl i₁ hb) (f := (functionsFunctor.map L₀).hom f)
    (u := mapUnit L u) (by
      rw [← map_graphsFunctionsIdeal_of_isIso L₀, hf, Ideal.map_span, Set.image_singleton]
      rfl) ((e f).symm.trans (congrArg _ hu)) hV hχ η v
  refine ⟨(functionsFunctor.map (inv L₀)).hom a, hi ?_⟩
  rw [e]
  refine Eq.trans ?_ (ha.trans (congrArg _ (map_inv_functions L₀ a).symm))
  rw [map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← map_zpow]
    rfl
  · exact (congrArg (fun g => pointHom g (FDComod.coeffMap V η v)) (pointMap_comp_testHom
      (functionsFunctor.map L) (AlgHom.id k _) b)).symm

end MainEquivalence

end
