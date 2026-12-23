import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# Charts of points of the Grassmannian that keep the trivialisation

A point of the Grassmannian of one point has a trivialised first bundle.  With a coordinate and a
section of the second bundle it is a chain with a chart, whose loops are `1` and that of the move
from the trivialisation to the section.  Maps of points that keep the coordinates change neither
the coordinate nor the frame off the point.

## Main definitions and results

* `SatakeTheory.OneLabel.framedChart`: the chart of a point, with `SatakeTheory.OneLabel.framedHom`.
* `SatakeTheory.OneLabel.change_framedHom`, `SatakeTheory.OneLabel.shift_framedHom`: maps of charts.
* `SatakeTheory.OneLabel.loop_framedChart_zero`, `SatakeTheory.OneLabel.exists_isMove_framedChart`: the
  loops.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.PointFibre (firstNode lastNode offNode firstNode_le_offNode le_lift_of_eqToHom)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

/-- Moves from a section are those from the section read on a smaller disc. -/
theorem isMove_sectionAt_left {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
    {n m N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N} {s : Disc C n ⟶ (C.torsor n).tot}
    {hs : s ≫ (C.torsor n).proj = 𝟙 _} {t : Disc C m ⟶ (C.torsor m).tot}
    {ht : t ≫ (C.torsor m).proj = 𝟙 _} {b : Disc C N ⟶ G} (h : IsMove hn hm hs ht b) :
    IsMove (le_refl N) hm (sectionAt_proj hn s hs) ht b := by
  rw [IsMove, ← sectionAt_trans]
  exact h

namespace ChartedChain

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type v}
  {P Q : ChartedChain.{u, v, w} X H I} (f : P ⟶ Q)

/-- The series of a chart are determined by its coordinate. -/
theorem series_eq {φ : (functionsFunctor.obj (wholeDisc P.chain) : Type u) →ₐ[k]
      (P.chain.algebra : Type u)⟦X⟧} (hφ : φ P.coordinate = PowerSeries.X)
    (hc : ∀ c, φ ((wholeDisc P.chain).baseHom c) = PowerSeries.C c) : φ = P.series.toAlgHom :=
  discSeries_ext (wholeDisc_punctured _) P.card_points P.span_coordinate hφ P.series_coordinate
    fun c => (hc c).trans (P.series_baseHom c).symm

/-- Maps out of the functions on the punctured disc are determined on the disc. -/
theorem laurent_ext {R : Type u} [CommRing R] [Algebra k R]
    {φ ψ : (functionsFunctor.obj ((topNode P.isHecke).disc P.chain.points) : Type u) →ₐ[k] R}
    (h : ∀ r, φ ((functionsFunctor.map (wholePuncture P.chain)).hom r) =
      ψ ((functionsFunctor.map (wholePuncture P.chain)).hom r)) : φ = ψ := by
  obtain ⟨-, -, hu, hden⟩ := coordinate_properties (f := wholePuncture P.chain)
    (wholeDisc_punctured _) rfl P.span_coordinate
  refine AlgHom.ext fun x => ?_
  obtain ⟨n, r, hr⟩ := hden x
  refine ((hu.map φ).pow n).mul_left_injective ?_
  have e := h r
  rw [hr, map_mul, map_mul, map_pow, map_pow, ← h P.coordinate] at e
  exact e

/-- Maps that keep the coordinates do not change them. -/
theorem change_eq_ofUnit
    (h : (functionsFunctor.map (discHom f)).hom P.coordinate = Q.coordinate) :
    change f = DiscChange.ofUnit (ChainPoint.Hom.map f.chain) 1 := by
  refine DiscChange.ext_factor rfl (Eq.trans ?_ (DiscChange.factor_ofUnit _ 1).symm)
  refine DiscChange.factor_eq _ (u := 1) ?_
  change Q.series ((functionsFunctor.map (discHom f)).hom (P.series.symm PowerSeries.X)) = _
  rw [← P.series_coordinate, AlgEquiv.symm_apply_apply, h, series_coordinate, Units.val_one,
    mul_one]

/-- Maps that keep the frames off the point do not change them. -/
theorem shift_eq_one (h : Q.outer = imageSection f.chain f.top_le P.outer P.outer_proj) :
    shift f = 1 :=
  (shift_eq f h (isMove_one _ Q.outer_proj)).trans (map_one _)

end ChartedChain

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A B : RootedGrassmannianPoint k H X 0}

variable (A) in
/-- The disc of a point of the Grassmannian of one point is that of one point. -/
theorem card_points_grassmannianPoint : (wholeDisc A.point.chain).points.card = 1 :=
  have : Subsingleton (FactorisationOperation.Label A.point.chain.operation) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  card_points_of_subsingleton A.point.chain

/-- Maps of points keep the trivialisation. -/
theorem frame_eq_imageSection (φ : A ⟶ B)
    (h : firstNode A ≤ (firstNode B).lift φ.hom.chain.operation) :
    B.frame = imageSection φ.hom.chain h A.frame A.frame_proj := by
  refine eq_imageSection φ.hom.chain (n := firstNode A) (m := firstNode B) (h := h)
    (s := A.frame) (hs := A.frame_proj) B.frame_proj (φ.frame_eq.trans ?_)
  have h' : functionsTestHom X (ChainPoint.pushDiscHom φ.hom.chain h.1) =
      imageMap φ.hom.chain h :=
    ChainPoint.functionsTestHom_congr (imageHom_map φ.hom.chain h).symm
  exact congrArg (· ≫ A.frame) h'

/-- The bundle off the point is that without inputs. -/
theorem offNode_le_topNode : offNode A ≤ topNode A.isHecke :=
  le_topNode A.isHecke (ChainPoint.endNode A.isHecke) Set.univ

variable [IsAlgClosed k] {a : (functionsFunctor.obj (wholeDisc A.point.chain) : Type u)}
  (ha : graphsFunctionsIdeal (wholeDisc A.point.chain) = Ideal.span {a})
  {s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
  (hs : s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _)
  {b : (functionsFunctor.obj (wholeDisc B.point.chain) : Type u)}
  (hb : graphsFunctionsIdeal (wholeDisc B.point.chain) = Ideal.span {b})
  {t : Disc B.point.chain (lastNode B) ⟶ (B.point.chain.torsor (lastNode B)).tot}
  (ht : t ≫ (B.point.chain.torsor (lastNode B)).proj = 𝟙 _)

/-- **The chart of a point of the Grassmannian**: its trivialisation and a section of the second
bundle, with the trivialisation as the frame off the point. -/
def framedChart : ChartedChain.{u, 0, u + 1} X H (Fin 2) where
  chain := A.point.chain
  isHecke := A.isHecke
  card_points := card_points_grassmannianPoint A
  cut := ![ChainPoint.startNode A.isHecke, ChainPoint.endNode A.isHecke]
  coordinate := a
  span_coordinate := ha
  frame
    | 0 => A.frame
    | 1 => s
  frame_proj := Fin.forall_fin_two.2 ⟨A.frame_proj, hs⟩
  outer := sectionAt (le_topNode A.isHecke (ChainPoint.startNode A.isHecke) ∅) A.frame A.frame_proj
  outer_proj := sectionAt_proj _ _ _

/-- The map of charts of a map of points. -/
def framedHom (φ : A ⟶ B) : framedChart ha hs ⟶ framedChart hb ht where
  chain := φ.hom.chain
  cut_le := Fin.forall_fin_two.2
    ⟨le_lift_of_eqToHom (fun _ h => aroundAll (ChainPoint.startNode h) ∅) _ _ φ.operation_eq
      A.isHecke B.isHecke,
    le_lift_of_eqToHom (fun _ h => aroundAll (ChainPoint.endNode h) ∅) _ _ φ.operation_eq
      A.isHecke B.isHecke⟩
  top_le := le_lift_of_eqToHom (fun _ h => topNode h) _ _ φ.operation_eq A.isHecke B.isHecke

variable {ha hs hb ht}

/-- Maps of points that keep the coordinates do not change them. -/
theorem change_framedHom (φ : A ⟶ B)
    (h : (functionsFunctor.map (wholeDiscHom φ.hom.chain)).hom a = b) :
    ChartedChain.change (framedHom ha hs hb ht φ) =
      DiscChange.ofUnit (ChainPoint.Hom.map φ.hom.chain) 1 :=
  ChartedChain.change_eq_ofUnit _ h

/-- Maps of points do not change the frame off the point. -/
theorem shift_framedHom (φ : A ⟶ B) : ChartedChain.shift (framedHom ha hs hb ht φ) = 1 := by
  have h₀ := (framedHom ha hs hb ht φ).cut_le 0
  have key {F} (hF) (e : B.frame = F) : (framedChart hb ht).outer =
      sectionAt (le_topNode B.isHecke (ChainPoint.startNode B.isHecke) ∅) F hF := by
    subst e
    rfl
  exact ChartedChain.shift_eq_one _ ((key _ (frame_eq_imageSection φ h₀)).trans
    (sectionAt_imageSection φ.hom.chain (h := h₀) (s := A.frame) (hs := A.frame_proj)
      (framedHom ha hs hb ht φ).top_le
      (le_topNode A.isHecke (ChainPoint.startNode A.isHecke) ∅)
      (le_topNode B.isHecke (ChainPoint.startNode B.isHecke) ∅)))

/-- The loop of the trivialisation is `1`. -/
theorem loop_framedChart_zero : (framedChart ha hs).loop 0 = 1 :=
  let P := framedChart ha hs
  (congrArg (pointMap P.laurent.toAlgHom) ((P.exists_loop 0).choose_spec.unique
    (isMove_sectionAt_left (isMove_one (le_topNode P.isHecke (P.cut 0) ∅) (P.frame_proj 0))))).trans
    (map_one _)

/-- **The loop of the section** is the move from the trivialisation to it, read in series that take
the coordinate to the variable. -/
theorem exists_isMove_framedChart
    {φ : (functionsFunctor.obj (wholeDisc A.point.chain) : Type u) →ₐ[k]
      (A.point.chain.algebra : Type u)⟦X⟧} (hφ : φ a = PowerSeries.X)
    (hc : ∀ c, φ ((wholeDisc A.point.chain).baseHom c) = PowerSeries.C c)
    {ψ : (functionsFunctor.obj ((offNode A).disc A.point.chain.points) : Type u) →ₐ[k]
      (A.point.chain.algebra : Type u)⸨X⸩}
    (hψ : ∀ r, ψ ((functionsFunctor.map (wholePuncture A.point.chain)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (φ r)) :
    ∃ b, IsMove (firstNode_le_offNode A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b ∧
        pointMap ψ b = (framedChart ha hs).loop 1 := by
  let P := framedChart ha hs
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs
  refine ⟨b, hb, ?_⟩
  have h := (P.exists_loop 1).choose_spec.unique
    (isMove_sectionAt_left (hb.restrict offNode_le_topNode))
  refine Eq.trans ?_ (congrArg (pointMap P.laurent.toAlgHom) h).symm
  have hid : ChainNode.discHom A.point.chain.disjoint (offNode_le_topNode (A := A)) =
      𝟙 ((offNode A).disc A.point.chain.points) := PuncturedDiscData.Hom.ext rfl
  have hP : ψ = P.laurent.toAlgHom.comp (functionsFunctor.map
      (ChainNode.discHom A.point.chain.disjoint (offNode_le_topNode (A := A)))).hom := by
    rw [hid, functionsFunctor.map_id]
    refine ChartedChain.laurent_ext (P := P) fun r => (hψ r).trans ?_
    rw [P.series_eq hφ hc]
    exact (P.laurent_puncture r).symm
  rw [hP]
  exact (pointMap_comp_testHom _ _ _).symm

end SatakeTheory.OneLabel

end
