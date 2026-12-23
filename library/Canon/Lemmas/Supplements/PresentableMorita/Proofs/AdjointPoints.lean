/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibres
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Adjointable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.CounitReading
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ShapeLifts

/-!
# Adjointable points over a family of shapes are atomic

Let the lifts of a family of shapes to chains in the fibres of `w` form a marked space with one
mark.  If the fibre over the triangles contains the pairs of points, and their composites preserve
small colimits, with opposite arrows, then the points with all iterated adjoints are atomic.

## Main results

* `Supplements.isAssociatedFunctor_of_moved`: points move by associated functors.
* `Supplements.isAtomic_of_mem_adjointable`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace Supplements

variable {V W : SSet.{u}} {w : W ⟶ V}

/-- **Points of a shape move by associated functors.** -/
theorem isAssociatedFunctor_of_moved {s : Over V} {v v' : V _⦋0⦌}
    {σ : s.left ⊗ (fibre w v : SSet.{u}) ⟶ W} (hσ : σ ≫ w = fst _ _ ≫ s.hom)
    (hc : ∀ a x, InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) →
      IsCoCartesianEdge w (σ.app _ (a, x)))
    {p q : s.left _⦋0⦌} (hp : lift (SSet.const p) (𝟙 _) ≫ σ = (fibre w v).ι) (e : Edge p q)
    {f : Edge v v'} (hf : f.edge = s.hom.app _ e.edge)
    {g : (fibre w v : SSet.{u}) ⟶ fibre w v'}
    (hg : g ≫ (fibre w v').ι = lift (SSet.const q) (𝟙 _) ≫ σ) : IsAssociatedFunctor w f g := by
  refine ⟨lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫ σ, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hσ, lift_fst_assoc, Category.assoc, hf, SSet.yonedaEquiv_symm_comp]
  · have h : lift (SSet.const x) (𝟙 Δ[1]) ≫ lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
        (fst _ _) = lift (SSet.yonedaEquiv.symm e.edge) (SSet.const x) := by
      rw [comp_lift, lift_snd_assoc, lift_fst, Category.id_comp]
    rw [← Category.assoc, h, yonedaEquiv_lift_comp]
    exact hc _ _ (isInvertibleEdge_of_edge_eq (f := Edge.id x) rfl (isInvertibleEdge_id x))
  · rw [comp_lift_assoc, ι₀_snd_yonedaEquiv_symm, e.src_eq, SSet.ι₀_fst, hp]
  · rw [comp_lift_assoc, ι₁_snd_yonedaEquiv_symm, e.tgt_eq, SSet.ι₁_fst, hg]

/-- A point of a shape gives a map from the fibre at the start. -/
theorem exists_movedPoint {s : Over V} {v v' : V _⦋0⦌}
    {σ : s.left ⊗ (fibre w v : SSet.{u}) ⟶ W} (hσ : σ ≫ w = fst _ _ ≫ s.hom) {q : s.left _⦋0⦌}
    (hq : s.hom.app _ q = v') : ∃ g : (fibre w v : SSet.{u}) ⟶ fibre w v',
      g ≫ (fibre w v').ι = lift (SSet.const q) (𝟙 _) ≫ σ :=
  ⟨SSet.Subcomplex.lift _ (range_le_fibre _ _ _ (by
    rw [Category.assoc, hσ, lift_fst_assoc, SSet.const_comp, hq])), SSet.Subcomplex.lift_ι _ _⟩

/-- A point of the classifying diagram is the point of a vertex. -/
theorem exists_constantPoints_eq {A : SSet.{u}} (z : ((classifyingDiagram A) _⦋0⦌) _⦋0⦌) :
    ∃ a : A _⦋0⦌, vertexPoint a = z :=
  ⟨_, constantPoints_yonedaEquiv 0 z⟩

variable [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)
  {S : SimplexCategoryᵒᵖ ⥤ (Over V)ᵒᵖ} {D : Type u} [Subsingleton D]
  {σ : shapeLifts w S _⦋0⦌ ⟶ discreteSpace D} (h : IsMarked σ)

include h in
/-- **Points with all iterated adjoints are atomic**, with opposite arrows. -/
theorem isAtomic_of_mem_adjointable {p₁ : (S.obj (op ⦋1⦌)).unop.left _⦋0⦌}
    {p₂ : (S.obj (op ⦋2⦌)).unop.left _⦋0⦌}
    (hp₁ : leftAnodyne (SSet.const p₁ : Δ[0] ⟶ (S.obj (op ⦋1⦌)).unop.left))
    (hp₂ : leftAnodyne (SSet.const p₂ : Δ[0] ⟶ (S.obj (op ⦋2⦌)).unop.left)) {v₁ v₂ : V _⦋0⦌}
    (hv₁ : (S.obj (op ⦋1⦌)).unop.hom.app _ p₁ = v₁) (hv₂ : (S.obj (op ⦋2⦌)).unop.hom.app _ p₂ = v₂)
    (e : ∀ i j : Fin 3, Edge p₂
      ((S.map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op).unop.left.app _ p₁))
    (f : Fin 3 → Fin 3 → Edge v₂ v₁)
    (hf : ∀ i j, (f i j).edge = (S.obj (op ⦋2⦌)).unop.hom.app _ (e i j).edge)
    (hP : ∀ g : Fin 3 → Fin 3 → ((fibre w v₂ : SSet.{u}) ⟶ fibre w v₁),
      (∀ i j, IsAssociatedFunctor w (f i j) (g i j)) → ∀ y : (fibre w v₁ : SSet.{u}) _⦋0⦌,
        ∃ P : (fibre w v₁ : SSet.{u}) ⟶ fibre w v₂, AreNaturallyEquivalent (P ≫ g 0 1) (𝟙 _) ∧
          AreNaturallyEquivalent (P ≫ g 1 2) (SSet.const y) ∧
            PreservesSmallColimits.{v} (SSet.opFunctor.map (P ≫ g 0 2)))
    {z : levelPoint (shapeLifts w S) 1} (hz : π₀.mk z ∈ adjointable (shapeLifts w S))
    {r u : (fibre w v₁ : SSet.{u}) _⦋0⦌}
    (hr : ((atPoint hw S hv₁).app (op ⦋0⦌)).app (op ⦋0⦌) z = vertexPoint r)
    (x : levelPoint (shapeLifts w S) 0)
    (hu : π₀.mk (((atPoint hw S hv₁).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf (shapeLifts w S) x 0 0)) =
      π₀.mk (vertexPoint u))
    (hua : IsAtomic.{v} (C := SSet.opFunctor.obj (fibre w v₁)) (opObjEquiv.symm u)) :
    IsAtomic.{v} (C := SSet.opFunctor.obj (fibre w v₁)) (opObjEquiv.symm r) := by
  have := hw.1
  have (s : V _⦋0⦌) : Quasicategory (fibre w s : SSet.{u}) := quasicategory_fibre w s
  obtain ⟨μ, hμ, hμ₀, hc⟩ := exists_movedFibre hw (S.obj (op ⦋2⦌)).unop hp₂ hv₂
  have hq (i j : Fin 3) : (S.obj (op ⦋2⦌)).unop.hom.app _
      ((S.map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op).unop.left.app _ p₁) = v₁ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (S.map (SimplexCategory.mkOfLe i (i ⊔ j)
      le_sup_left).op).unop) (op ⦋0⦌)) p₁).trans hv₁
  choose g hg using fun i j => exists_movedPoint hμ (hq i j)
  have ha i j : IsAssociatedFunctor w (f i j) (g i j) :=
    isAssociatedFunctor_of_moved hμ hc hμ₀ (e i j) (hf i j) (hg i j)
  obtain ⟨-, ω, hω, hωr, -⟩ := hasAdjointsIn_adjointable _ _ hz
  obtain ⟨l, hl⟩ := exists_constantPoints_eq
    (((atPoint hw S hv₁).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf (shapeLifts w S) ω 1 2))
  obtain ⟨P, e₀₁, e₁₂, hG⟩ := hP g ha l
  have key (i j : Fin 3) : fromStart μ hμ hc ≫ (shapeLifts w S).map
      (SimplexCategory.mkOfLe (n := 2) i (i ⊔ j) le_sup_left).op ≫ atPoint hw S hv₁ =
        classifyingDiagramMap (g i j) := by
    rw [map_atPoint hw _ hv₁ rfl (hq i j)]
    exact fromStart_atPoint hw μ hμ hc (hq i j) (hg i j)
  refine isAtomic_of_counit hG hua (exists_counit_bijective_of_chains h (fromStart μ hμ hc)
    (atPoint hw S hv₁) (isWeakEquivalence_atPoint hw hp₁ hv₁) (key 0 1) (key 1 2) (key 0 2) P hω x
    (congrArg π₀.mk hl.symm) ?_ hu e₀₁ e₁₂)
  rw [← hr]
  exact π₀_mk_app_eq _ hωr

end Supplements

end
