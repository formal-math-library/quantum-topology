/-
Link diagrams on a surface: the crossings of the model bigon are smoothed in a plane chart.
-/
import Canon.Lemmas.SurfaceDiagram.BigonModel
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.PlaneChart

/-!
# Smoothing a crossing of the model bigon

A link diagram on a surface which, in smooth plane coordinates, is the cross of the model bigon
near one of its two crossings `(-6, 0)`, `(6, 0)` is smoothed there: the Kauffman relation
expresses its class by the classes of the diagrams in which the cross is replaced, inside the
disc of radius `3` about the crossing, by the cut and by the pass.

## Main definitions

* `Skein.SurfaceDiagram.restrPreimage e U hU`: the restriction of a plane chart to the preimage
  of an open subset of the plane.
* `Skein.SurfaceDiagram.crossMap s κ`: affine coordinates of the plane centred at the crossing
  `(6 s, 0)` in which the cross is the union of the two coordinate axes.

## Main results

* `Skein.SurfaceDiagram.isCrossingChart_crossMap`: the crossing chart at a crossing of the model.
* `Skein.LoopSkein.exists_isSurgery_bigon`: the Kauffman relation at a crossing of the model.
* `Skein.SurfaceDiagram.IsSurgery.of_restrPreimage`: a surgery in a disc of a chart is a surgery
  in the whole chart when the diagram is crossing-free in the rest of the chart.
* `Skein.SurfaceDiagram.mark_eq_false_of_isGraphAt`: a diagram marks nothing where it is a
  smooth graph in a chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-! ### Restriction of a chart to a part of its image -/

section RestrTop

variable {F : Type*} [TopologicalSpace F]

/-- The restriction of a plane chart to the preimage of an open subset of the plane. -/
def restrPreimage (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U) :
    OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
  e.restrOpen (e.source ∩ e ⁻¹' U) (e.isOpen_inter_preimage hU)

variable (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
  {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)

@[simp]
theorem restrPreimage_apply (q : F) : restrPreimage e U hU q = e q :=
  rfl

@[simp]
theorem restrPreimage_symm_apply (z : EuclideanSpace ℝ (Fin 2)) :
    (restrPreimage e U hU).symm z = e.symm z :=
  rfl

theorem mem_restrPreimage_source {q : F} :
    q ∈ (restrPreimage e U hU).source ↔ q ∈ e.source ∧ e q ∈ U := by
  rw [restrPreimage, OpenPartialHomeomorph.restrOpen_source]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The image of the restricted chart contains the part of the open set in the image of the
chart. -/
theorem mem_restrPreimage_target {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ e.target)
    (hzU : z ∈ U) : z ∈ (restrPreimage e U hU).target := by
  have h : e.symm z ∈ (restrPreimage e U hU).source :=
    (mem_restrPreimage_source e hU).2 ⟨e.map_target hz, by rwa [e.right_inv hz]⟩
  have h' := (restrPreimage e U hU).map_source h
  rwa [restrPreimage_apply, e.right_inv hz] at h'

end RestrTop

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

section Restr

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)

/-- The restriction of smooth plane coordinates is smooth. -/
theorem IsSmoothChart.restrPreimage (he : IsSmoothChart (𝓡 2) e) :
    IsSmoothChart (𝓡 2) (restrPreimage e U hU) :=
  he.restrOpen _ _

/-- Smooth plane coordinates followed by a homeomorphism of the plane that is smooth in both
directions are smooth plane coordinates. -/
theorem IsSmoothChart.transHomeomorph (he : IsSmoothChart (𝓡 2) e)
    (S : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (hS : ContDiff ℝ ∞ S)
    (hS' : ContDiff ℝ ∞ S.symm) : IsSmoothChart (𝓡 2) (e.transHomeomorph S) := by
  rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
  refine he.trans ?_ ?_
  · rw [contMDiffOn_iff_contDiffOn]
    exact hS.contDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    exact hS'.contDiffOn

end Restr

/-! ### A diagram marks nothing where it is a graph -/

/-- A link diagram which, near a point of a smooth plane chart, is a subset of the plane that is
a smooth graph near the image of the point, marks nothing at the point. -/
theorem mark_eq_false_of_isGraphAt [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {q : F} (hq : q ∈ e.source) {P U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hqU : e q ∈ U) (hP : ∀ x ∈ e.source, e x ∈ U → (x ∈ D.carrier ↔ e x ∈ P))
    (hg : e q ∈ P → IsGraphAt P (e q)) :
    D.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) := by
  by_cases hqK : q ∈ D.carrier
  · obtain ⟨c, g, V, hgs, hV, hqV, hPV⟩ := hg ((hP q hq hqU).1 hqK)
    set ψ := graphChart c g (e q c) isOpen_univ hgs.contDiffOn (hU.inter hV)
      (fun _ _ => mem_univ _) with hψ
    have harc : IsArcAt D.carrier q := by
      refine isArcAt_iff.2 ⟨e ≫ₕ ψ, he.trans
        (contMDiffOn_iff_contDiffOn.2 (contDiffOn_graphChart c g (e q c) isOpen_univ
          hgs.contDiffOn (hU.inter hV) (fun _ _ => mem_univ _)))
        (contMDiffOn_iff_contDiffOn.2 (contDiffOn_graphChart_symm c g (e q c) isOpen_univ
          hgs.contDiffOn (hU.inter hV) (fun _ _ => mem_univ _))), ⟨hq, hqU, hqV⟩, ?_,
        fun x hx => ?_⟩
      · have h1 : e q (1 - c) = g (e q c) := (hPV _ hqV).1 ((hP q hq hqU).1 hqK)
        show ψ (e q) = 0
        rw [hψ, graphChart_apply, h1]
        ext i
        fin_cases i <;> simp
      · have hx1 : x ∈ e.source := hx.1
        have hx2 : e x ∈ U ∩ V := hx.2
        rw [hP x hx1 hx2.1, hPV _ hx2.2]
        show _ ↔ ψ (e x) 1 = 0
        rw [hψ, graphChart_apply]
        simp [sub_eq_zero]
    exact D.mark_eq_false_of_notMem fun h => not_isCrossingAt_of_isArcAt harc _ h
  · exact D.mark_eq_false_of_notMem fun h => hqK (D.crossings_subset h)

/-! ### Surgery in a part of a chart -/

/-- A surgery in a part of a chart is a surgery in the whole chart, with a picture that is the
picture of the surgery in the part and the diagram in the rest of the chart, when the diagram
marks nothing in the rest of the chart. -/
theorem IsSurgery.of_restrPreimage [IsManifold (𝓡∂ 2) ∞ F] {Y Z : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {hU : IsOpen U} {P P' : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSurgery Y Z (restrPreimage e U hU) P) (hP : ∀ z ∈ U, (z ∈ P' ↔ z ∈ P))
    (hY : ∀ q ∈ e.source, e q ∉ U → (q ∈ Y.carrier ↔ e q ∈ P') ∧
      Y.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop)) :
    IsSurgery Y Z e P' := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_cases hqU : e q ∈ U
    · have h1 := h.1 q ((mem_restrPreimage_source e hU).2 ⟨hq, hqU⟩)
      exact ⟨h1.1.trans (hP _ hqU).symm, h1.2⟩
    · have h1 := h.2 q fun h' => hqU ((mem_restrPreimage_source e hU).1 h').2
      exact ⟨h1.1.trans (hY q hq hqU).1, h1.2.trans (hY q hq hqU).2⟩
  · exact h.2 q fun h' => hq ((mem_restrPreimage_source e hU).1 h').1

/-- A surgery of a diagram in a chart is a surgery of any diagram that agrees with it outside
the chart. -/
theorem IsSurgery.of_base [IsManifold (𝓡∂ 2) ∞ F] {X Y Z : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSurgery X Z e P)
    (hXY : ∀ q ∉ e.source, (q ∈ X.carrier ↔ q ∈ Y.carrier) ∧ X.mark q = Y.mark q) :
    IsSurgery Y Z e P :=
  ⟨h.1, fun q hq => ⟨(h.2 q hq).1.trans (hXY q hq).1, (h.2 q hq).2.trans (hXY q hq).2⟩⟩

/-! ### Coordinates at a crossing of the model -/

/-- The affine change of coordinates at a crossing of the model, as a map, is smooth. -/
theorem contDiff_crossMap_toFun (s κ : ℝ) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[(z 1 - s * (z 0 - 6 * s)) / 2, κ * (z 1 + s * (z 0 - 6 * s)) / 2] :
        EuclideanSpace ℝ (Fin 2)) := by
  have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => s * (z 0 - 6 * s) :=
    contDiff_const.mul ((contDiff_plane_apply 0).sub contDiff_const)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ((contDiff_plane_apply 1).sub h).div_const 2
  · simpa using (contDiff_const.mul ((contDiff_plane_apply 1).add h)).div_const 2

/-- The inverse of the affine change of coordinates at a crossing of the model, as a map, is
smooth. -/
theorem contDiff_crossMap_invFun (s κ : ℝ) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[6 * s + s * (κ * w 1 - w 0), w 0 + κ * w 1] : EuclideanSpace ℝ (Fin 2)) := by
  have h : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => κ * w 1 :=
    contDiff_const.mul (contDiff_plane_apply 1)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_const.add (contDiff_const.mul (h.sub (contDiff_plane_apply 0)))
  · simpa using (contDiff_plane_apply 0).add h

/-- Affine coordinates of the plane centred at the point `(6 s, 0)`, for signs `s` and `κ`, in
which the two lines `y = s (x - 6 s)` and `y = -s (x - 6 s)` through this point are the two
coordinate axes; the sign `κ` chooses which pair of opposite corners between the lines becomes
the union of the first and the third quadrant: the corners `y² > (x - 6 s)²` for `κ = 1`. -/
def crossMap (s κ : ℝ) (hs : s * s = 1) (hκ : κ * κ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[(z 1 - s * (z 0 - 6 * s)) / 2, κ * (z 1 + s * (z 0 - 6 * s)) / 2]
  invFun w := !₂[6 * s + s * (κ * w 1 - w 0), w 0 + κ * w 1]
  left_inv z := by
    ext i
    fin_cases i
    · simp
      linear_combination (s * (z 1 + s * z 0 - 6 * s * s) / 2) * hκ + (z 0 - 6 * s) * hs
    · simp
      linear_combination ((z 1 + s * (z 0 - 6 * s)) / 2) * hκ
  right_inv w := by
    ext i
    fin_cases i
    · simp
      linear_combination (-(κ * w 1 - w 0) / 2) * hs
    · simp
      linear_combination (κ * (κ * w 1 - w 0) / 2) * hs + (w 1) * hκ
  continuous_toFun := (contDiff_crossMap_toFun s κ).continuous
  continuous_invFun := (contDiff_crossMap_invFun s κ).continuous

section CrossMap

variable {s κ : ℝ} (hs : s * s = 1) (hκ : κ * κ = 1)

theorem crossMap_apply (z : EuclideanSpace ℝ (Fin 2)) :
    crossMap s κ hs hκ z =
      !₂[(z 1 - s * (z 0 - 6 * s)) / 2, κ * (z 1 + s * (z 0 - 6 * s)) / 2] :=
  rfl

theorem crossMap_symm_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (crossMap s κ hs hκ).symm w = !₂[6 * s + s * (κ * w 1 - w 0), w 0 + κ * w 1] :=
  rfl

theorem contDiff_crossMap : ContDiff ℝ ∞ (crossMap s κ hs hκ) :=
  contDiff_crossMap_toFun s κ

theorem contDiff_crossMap_symm : ContDiff ℝ ∞ (crossMap s κ hs hκ).symm :=
  contDiff_crossMap_invFun s κ

/-- The closed disc of radius `2` of the coordinates at a crossing lies in the open disc of
radius `3` about the crossing. -/
theorem crossMap_symm_mem_ball {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    (crossMap s κ hs hκ).symm w ∈ Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3 := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)] at hw
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hw
  rw [mem_ball_plane_iff (by norm_num), crossMap_symm_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have h1 : (6 * s + s * (κ * w 1 - w 0) - 6 * s) ^ 2 + (w 0 + κ * w 1) ^ 2 =
      2 * (w 0 ^ 2 + w 1 ^ 2) := by
    linear_combination ((κ * w 1 - w 0) ^ 2) * hs + (2 * w 1 ^ 2) * hκ
  rw [h1]
  linarith

end CrossMap

/-! ### The crossing chart at a crossing of the model -/

/-- A link diagram which, in smooth plane coordinates whose image contains the closed disc of
radius `3` about the crossing `(6 s, 0)` of the model, is the cross of the model in the open
disc, and marks there the pair of corners `κ (y² - bigonGap x²) > 0`, has a crossing chart at
this point: the coordinates restricted to the open disc and followed by `crossMap s κ`. -/
theorem isCrossingChart_crossMap [IsManifold (𝓡∂ 2) ∞ F] {X : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {s κ : ℝ} (hs : s * s = 1) (hκ : κ * κ = 1)
    (hball : Metric.closedBall (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target)
    (hX : ∀ q ∈ e.source, e q ∈ Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ X.carrier ↔ e q ∈ bigonCross))
    (hm : X.mark (e.symm !₂[6 * s, 0]) =
      ((fun q => 0 < κ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6 * s, 0])) Prop)) :
    IsCrossingChart X (e.symm !₂[6 * s, 0])
      ((restrPreimage e (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball).transHomeomorph (crossMap s κ hs hκ)) := by
  have hc : (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
    hball (Metric.mem_closedBall_self (by norm_num))
  have hp : e.symm !₂[6 * s, 0] ∈ (restrPreimage e
      (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball).source :=
    (mem_restrPreimage_source e _).2 ⟨e.map_target hc, by
      rw [e.right_inv hc]
      exact Metric.mem_ball_self (by norm_num)⟩
  have hlt : ∀ q ∈ (restrPreimage e
      (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball).source,
      bigonGap (e q 0) = s * (e q 0 - 6 * s) := by
    intro q hq
    have h1 := ((mem_restrPreimage_source e _).1 hq).2
    rw [mem_ball_plane_iff (by norm_num)] at h1
    exact bigonGap_of_abs_sub_lt hs (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
  have hκ0 : κ ≠ 0 := fun h0 => by
    rw [h0] at hκ
    norm_num at hκ
  refine ⟨(he.restrPreimage _).transHomeomorph _ (contDiff_crossMap hs hκ)
    (contDiff_crossMap_symm hs hκ), hp, ?_, fun w hw => ?_, fun q hq => ?_, ?_⟩
  · show crossMap s κ hs hκ (e (e.symm _)) = 0
    rw [e.right_inv hc, crossMap_apply]
    ext i
    fin_cases i <;> simp
  · have h1 := crossMap_symm_mem_ball hs hκ hw
    exact mem_restrPreimage_target e Metric.isOpen_ball
      (hball (Metric.ball_subset_closedBall h1)) h1
  · have hq0 : q ∈ (restrPreimage e
        (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball).source := hq
    have hq' := (mem_restrPreimage_source e Metric.isOpen_ball).1 hq0
    rw [hX q hq'.1 hq'.2]
    show |e q 1| = |bigonGap (e q 0)| ↔
      crossMap s κ hs hκ (e q) 0 = 0 ∨ crossMap s κ hs hκ (e q) 1 = 0
    rw [crossMap_apply, hlt q hq0, abs_eq_abs]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor
    · rintro (h | h)
      · left
        linarith
      · right
        rw [h]
        ring
    · rintro (h | h)
      · left
        linarith
      · right
        have h1 : κ * (e q 1 + s * (e q 0 - 6 * s)) = 0 := by linarith
        have h2 := (mul_eq_zero.1 h1).resolve_left hκ0
        linarith
  · rw [hm, germ_eq_iff]
    filter_upwards [(restrPreimage e _ Metric.isOpen_ball).open_source.mem_nhds hp] with q hq
    show _ ↔ 0 < crossMap s κ hs hκ (e q) 0 * crossMap s κ hs hκ (e q) 1
    rw [crossMap_apply, hlt q hq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : (e q 1 - s * (e q 0 - 6 * s)) / 2 * (κ * (e q 1 + s * (e q 0 - 6 * s)) / 2) =
        κ * (e q 1 ^ 2 - (s * (e q 0 - 6 * s)) ^ 2) / 4 := by ring
    rw [h1]
    constructor <;> intro h <;> linarith

end SurfaceDiagram

/-! ### The Kauffman relation at a crossing of the model -/

open SurfaceDiagram in
/-- **The Kauffman relation at a crossing of the model.**  Let a link diagram be, in smooth
plane coordinates whose image contains the closed disc of radius `3` about the crossing
`(6 s, 0)` of the model, the cross of the model in the open disc, with the pair of corners
`κ (y² - bigonGap x²) > 0` marked at the crossing.  Then its class is a combination of the
classes of the diagrams with the cross replaced in the open disc by the cut and by the pass: the
coefficient of the cut is `A` and that of the pass `A⁻¹` if the marked corners are those that
contain the vertical direction (`κ = 1`), and the other way round if they contain the horizontal
direction (`κ = -1`). -/
theorem LoopSkein.exists_isSurgery_bigon {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
        {B : Set F} [T2Space F] (T : Set F → Prop)
    (R : Type*) [CommRing R] (A : Rˣ) {X : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {s κ : ℝ} (hs : s * s = 1) (hκ : κ = 1 ∨ κ = -1)
    (hball : Metric.closedBall (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target)
    (hX : ∀ q ∈ e.source, e q ∈ Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ X.carrier ↔ e q ∈ bigonCross))
    (hm : X.mark (e.symm !₂[6 * s, 0]) =
      ((fun q => 0 < κ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6 * s, 0])) Prop)) :
    ∃ Xc Xp : SurfaceDiagram B,
      IsSurgery X Xc (restrPreimage e (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball) bigonCut ∧
      IsSurgery X Xp (restrPreimage e (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball) bigonPass ∧
      LoopSkein.mk T R A X =
        (if κ = 1 then (A : R) else ((A⁻¹ : Rˣ) : R)) • LoopSkein.mk T R A Xc +
          (if κ = 1 then ((A⁻¹ : Rˣ) : R) else (A : R)) • LoopSkein.mk T R A Xp := by
  have hκ' : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hc := isCrossingChart_crossMap he hs hκ' hball hX hm
  obtain ⟨XA, hA⟩ := hc.exists_isSurgery isPicture_smoothingA
  obtain ⟨XB, hB⟩ := hc.exists_isSurgery isPicture_smoothingB
  have hrel := LoopSkein.mk_eq_of_isKauffmanTriple T R A
    (isKauffmanTriple_iff.2 ⟨_, _, hc, hA, hB⟩)
  have hlt : ∀ q ∈ (restrPreimage e
      (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball).source,
      bigonGap (e q 0) = s * (e q 0 - 6 * s) := by
    intro q hq
    have h1 := ((mem_restrPreimage_source e _).1 hq).2
    rw [mem_ball_plane_iff (by norm_num)] at h1
    exact bigonGap_of_abs_sub_lt hs (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
  -- the two standard smoothings in the coordinates at the crossing
  have hsm : ∀ q ∈ (restrPreimage e
      (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball).source,
      (crossMap s κ hs hκ' (e q) ∈ smoothingA ↔
        |κ * (e q 1 + bigonGap (e q 0)) / 2 - (e q 1 - bigonGap (e q 0)) / 2| =
          roundedAbs ((e q 1 - bigonGap (e q 0)) / 2 + κ * (e q 1 + bigonGap (e q 0)) / 2)) ∧
      (crossMap s κ hs hκ' (e q) ∈ smoothingB ↔
        |(e q 1 - bigonGap (e q 0)) / 2 + κ * (e q 1 + bigonGap (e q 0)) / 2| =
          roundedAbs (κ * (e q 1 + bigonGap (e q 0)) / 2 - (e q 1 - bigonGap (e q 0)) / 2)) := by
    intro q hq
    rw [hlt q hq]
    exact ⟨Iff.rfl, Iff.rfl⟩
  rcases hκ with rfl | rfl
  · have hAc : IsSurgery X XA (restrPreimage e
        (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball)
        bigonCut := by
      refine hA.congr rfl fun q hq => ?_
      refine Iff.trans ?_ (hsm q hq).1.symm
      have h1 : 1 * (e q 1 + bigonGap (e q 0)) / 2 - (e q 1 - bigonGap (e q 0)) / 2 =
          bigonGap (e q 0) := by ring
      have h2 : (e q 1 - bigonGap (e q 0)) / 2 + 1 * (e q 1 + bigonGap (e q 0)) / 2 =
          e q 1 := by ring
      rw [h1, h2]
      exact Iff.rfl
    have hBp : IsSurgery X XB (restrPreimage e
        (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball)
        bigonPass := by
      refine hB.congr rfl fun q hq => ?_
      refine Iff.trans ?_ (hsm q hq).2.symm
      have h1 : 1 * (e q 1 + bigonGap (e q 0)) / 2 - (e q 1 - bigonGap (e q 0)) / 2 =
          bigonGap (e q 0) := by ring
      have h2 : (e q 1 - bigonGap (e q 0)) / 2 + 1 * (e q 1 + bigonGap (e q 0)) / 2 =
          e q 1 := by ring
      rw [h1, h2]
      exact Iff.rfl
    refine ⟨XA, XB, hAc, hBp, ?_⟩
    rw [if_pos rfl, if_pos rfl, hrel]
  · have hAp : IsSurgery X XA (restrPreimage e
        (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball)
        bigonPass := by
      refine hA.congr rfl fun q hq => ?_
      refine Iff.trans ?_ (hsm q hq).1.symm
      have h1 : -1 * (e q 1 + bigonGap (e q 0)) / 2 - (e q 1 - bigonGap (e q 0)) / 2 =
          -e q 1 := by ring
      have h2 : (e q 1 - bigonGap (e q 0)) / 2 + -1 * (e q 1 + bigonGap (e q 0)) / 2 =
          -bigonGap (e q 0) := by ring
      rw [h1, h2, abs_neg, roundedAbs_neg]
      exact Iff.rfl
    have hBc : IsSurgery X XB (restrPreimage e
        (Metric.ball (!₂[6 * s, 0] : EuclideanSpace ℝ (Fin 2)) 3) Metric.isOpen_ball)
        bigonCut := by
      refine hB.congr rfl fun q hq => ?_
      refine Iff.trans ?_ (hsm q hq).2.symm
      have h1 : -1 * (e q 1 + bigonGap (e q 0)) / 2 - (e q 1 - bigonGap (e q 0)) / 2 =
          -e q 1 := by ring
      have h2 : (e q 1 - bigonGap (e q 0)) / 2 + -1 * (e q 1 + bigonGap (e q 0)) / 2 =
          -bigonGap (e q 0) := by ring
      rw [h1, h2, abs_neg, roundedAbs_neg]
      exact Iff.rfl
    refine ⟨XB, XA, hBc, hAp, ?_⟩
    rw [if_neg (by norm_num), if_neg (by norm_num), hrel, add_comm]

end Skein
