import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsTheory.UnitLocus.NodeExtension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChartedChain
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.WindowFunctor
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Loops between bundles that agree over the disc

Two bundles of a chain at one point agree over the disc exactly when the loop between their frames
is an arc, which is the same as having level zero.

## Main results

* `SatakeTheory.OneLabel.hasLevel_zero_iff`: arcs.
* `SatakeTheory.OneLabel.ChartedChain.hasLevel_zero_iff_nodesAgree`: bundles that agree.
-/

noncomputable section

universe u v w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.ChainMoves
  LanglandsTheory.LoopFamilies
open LanglandsTheory.Hecke (topNode le_topNode)
open scoped MonObj

namespace SatakeTheory.OneLabel

/-- The loops of level zero are the arcs. -/
theorem hasLevel_zero_iff {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
    [Algebra k R] {ρ : MatrixRealisation k H} {g : LoopGroup k H R} :
    HasLevel ρ 0 g ↔ g ∈ (ArcGroup.toLoopGroup k H R).range := by
  refine ⟨fun h => h.exists_toLoopGroup_eq, ?_⟩
  rintro ⟨a, rfl⟩
  have h (a : ArcGroup k H R) : HasPoleOrder ρ 0 (ArcGroup.toLoopGroup k H R a) :=
    fun j i i' l hl => coeff_matrix_toLoopGroup ρ (S := .of k R) a j i i' (by simpa using hl)
  exact ⟨h a, map_inv (ArcGroup.toLoopGroup k H R) a ▸ h a⁻¹⟩

section Agree

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Points over an algebra are those with values in an isomorphic one. -/
theorem bijective_pointMap {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T]
    (e : (A : Type u) ≃ₐ[k] T) :
    Function.Bijective (pointMap e.toAlgHom : (testScheme A ⟶ hopfGroup k H) → _) := by
  have h1 : Function.Bijective (pointMap (AlgHom.id k A) : (testScheme A ⟶ hopfGroup k H) → _) := by
    let f := (Spec.mapMulEquiv (R := k) (S := H) (T := A)).symm
    refine ⟨fun a b h => f.injective (congrArg Units.val h), fun x => ?_⟩
    obtain ⟨a, ha⟩ := f.surjective x.val
    exact ⟨a, Units.ext ha⟩
  have h2 : Function.Bijective (pointsMap k H e.toAlgHom) := by
    have h (S T : Type u) [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] (e : S ≃ₐ[k] T)
        (x : Points k H S) : pointsMap k H e.symm.toAlgHom (pointsMap k H e.toAlgHom x) = x :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => e.symm_apply_apply _))
    exact Function.bijective_iff_has_inverse.2 ⟨_, h _ _ e, h _ _ e.symm⟩
  exact h2.comp h1

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {C : ChainPoint.{u, w} X (hopfGroup k H)} {c c' N : ChainNode C.operation}
  {hc : aroundAll c ∅ ≤ N} {hc' : aroundAll c' ∅ ≤ N}
  {s : Disc C (aroundAll c ∅) ⟶ (C.torsor (aroundAll c ∅)).tot}
  {hs : s ≫ (C.torsor (aroundAll c ∅)).proj = 𝟙 _}
  {t : Disc C (aroundAll c' ∅) ⟶ (C.torsor (aroundAll c' ∅)).tot}
  {ht : t ≫ (C.torsor (aroundAll c' ∅)).proj = 𝟙 _} {b : Disc C N ⟶ hopfGroup k H}

/-- Two bundles with sections agree over the disc exactly when the move between the sections
extends. -/
theorem nodesAgree_iff (hb : IsMove hc hc' hs ht b) :
    UnitLocus.NodesAgree C hc hc' (𝟙 _) ↔
      ∃ a : Disc C (aroundAll c ∅) ⟶ hopfGroup k H, b = ChainMoves.discMap hc ≫ a := by
  have h1 : functionsTestHom X (𝟙 ((aroundAll c ∅).disc C.points)) = 𝟙 _ := by
    rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]
  have key (m : SchemeTorsor.MapOver (functionsTestHom X (𝟙 ((aroundAll c ∅).disc C.points)))
      (C.torsor (aroundAll c ∅)) (C.torsor (aroundAll c' ∅))) :
      (s ≫ m.hom : Disc C (aroundAll c' ∅) ⟶ _) ≫ (C.torsor (aroundAll c' ∅)).proj = 𝟙 _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) m.isPullback.w).trans ?_)
    rw [h1]
    exact (congrArg (s ≫ ·) (Category.comp_id _)).trans hs
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨a, ha⟩ => ?_⟩
  · obtain ⟨a, ha, -⟩ := existsUnique_isMove (le_refl _) (le_refl _) (key m) ht
    refine ⟨a, IsMove.unique ?_ (ha.restrict hc')⟩
    have e : sectionAt hc s hs = sectionAt hc' (s ≫ m.hom) (key m) :=
      eq_sectionAt hc' _ _ (sectionAt_proj _ _ _) <| by
        rw [← hm, ← Category.assoc, sectionAt_restrict, Category.assoc]
        rfl
    rw [IsMove, ← e]
    exact hb
  · have e : b * (ChainMoves.discMap hc' ≫ a⁻¹) = 1 := by
      rw [ha, GrpObj.comp_inv]
      exact mul_inv_cancel (ChainMoves.discMap hc ≫ a)
    obtain ⟨t', ht', h⟩ : ∃ t' ht', sectionAt hc s hs = sectionAt hc' t' ht' := by
      have h := hb.act_right a⁻¹
      rw [e, IsMove, (C.torsor N).action.act_one_point] at h
      exact ⟨_, _, h⟩
    obtain ⟨m, hm⟩ : ∃ m : SchemeTorsor.MapOver
        (functionsTestHom X (𝟙 ((aroundAll c ∅).disc C.points))) (C.torsor (aroundAll c ∅))
        (C.torsor (aroundAll c' ∅)), s ≫ m.hom = t' := by
      refine exists_mapOver_of_section s hs t' ?_
      rw [h1]
      exact ht'
    have w : ChainMoves.discMap hc ≫ functionsTestHom X (𝟙 ((aroundAll c ∅).disc C.points)) =
        ChainMoves.discMap hc' := by
      rw [h1]
      exact Category.comp_id _
    have e' : (C.restrict hc).compOver m w = C.restrict hc' := by
      refine mapOver_ext_of_section (sectionAt hc s hs) (sectionAt_proj hc s hs) ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [sectionAt_restrict, Category.assoc, hm, h, sectionAt_restrict]
      rfl
    have e'' : (C.restrict hc).hom ≫ m.hom = (C.restrict hc').hom := by
      rw [← e']
      rfl
    exact ⟨m, e''⟩

end Agree

namespace ChartedChain

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type v}
  (P : ChartedChain.{u, v, w} X H I) (i j : I)

/-- Points of the group over the disc are arcs. -/
theorem pointMap_discMap (c : ChainNode P.chain.operation)
    (a : Disc P.chain (aroundAll c ∅) ⟶ hopfGroup k H) :
    pointMap P.laurent.toAlgHom (ChainMoves.discMap (le_topNode P.isHecke c ∅) ≫ a) =
      ArcGroup.toLoopGroup k H P.chain.algebra (pointMap P.series.toAlgHom a) := by
  rw [pointMap_comp_testHom]
  have h : P.laurent.toAlgHom.comp (PuncturedDiscData.functionsFunctor.map
      (ChainNode.discHom P.chain.disjoint (le_topNode P.isHecke c ∅))).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k P.chain.algebra).comp P.series.toAlgHom :=
    AlgHom.ext P.laurent_puncture
  exact congrArg (fun ψ : _ →ₐ[k] LaurentSeries P.chain.algebra => pointMap ψ a) h

/-- **The loop between two bundles has level zero exactly when they agree over the disc.** -/
theorem hasLevel_zero_iff_nodesAgree (ρ : MatrixRealisation k H) :
    LoopChain.hasLevel ρ 0 i j (toLoops.obj P) ↔
      UnitLocus.NodesAgree P.chain (le_topNode P.isHecke (P.cut i) ∅)
        (le_topNode P.isHecke (P.cut j) ∅) (𝟙 _) := by
  have hb := (P.exists_loop i).choose_spec.symm.trans (P.exists_loop j).choose_spec
  refine hasLevel_zero_iff.trans (Iff.trans ?_ (nodesAgree_iff hb).symm)
  have e : (toLoops.obj P).between i j = pointMap P.laurent.toAlgHom
      ((P.exists_loop i).choose⁻¹ * (P.exists_loop j).choose) := by
    rw [map_mul, map_inv]
    rfl
  rw [e]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := (bijective_pointMap P.series).2 a
    exact ⟨a, (bijective_pointMap P.laurent).1 (ha.symm.trans (P.pointMap_discMap _ a).symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (P.pointMap_discMap _ a).symm.trans (congrArg _ ha.symm)⟩

end ChartedChain

end SatakeTheory.OneLabel

end
