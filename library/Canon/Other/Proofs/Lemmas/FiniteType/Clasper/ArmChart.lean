import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLink
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.TamingMap

/-!
# The chart along an edge and its two ends

The chart of an edge and the charts of the constituents at its two ends glue, along the two
joints, to a chart of the box `(-13, 13) × (-2, 2) × (-2, 2)`, less the holes of leaves. In it
the two components of the associated link at the edge are the two ovals of the clasp.

## Main results

* `Canon.GraphClasper.armChart_injOn`, `Canon.GraphClasper.armChart_smooth`
* `Canon.GraphClasper.armChart_image_oval`, `Canon.GraphClasper.armChart_image_ovalDisc`
-/

noncomputable section

open Set Topology Module Filter
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)
open ClasperCharts (flipLinear flipLinear_apply)

namespace Clasper

/-- The coordinates at the end `b` of an edge of a point of the edge's chart, for the reversal
`s` of the band. -/
def endCoord (s : Bool) : Bool → V → V
  | false, x => !₂[10 + x 0, cond s (x 1) (-x 1), cond s (x 2) (-x 2)]
  | true, x => !₂[10 - x 0, cond s (x 2) (-x 2), cond s (x 1) (-x 1)]

/-- The coordinates at an end go back to the edge's. -/
theorem edgeTurn_joinMap_endCoord (s b : Bool) (x : V) :
    edgeTurn b (joinMap s (endCoord s b x)) = x := by
  ext i; fin_cases i <;> cases s <;> cases b <;> simp [endCoord, edgeTurn, joinMap]

/-- The edge's coordinates go back to those at an end. -/
theorem endCoord_edgeTurn_joinMap (s b : Bool) (p : V) :
    endCoord s b (edgeTurn b (joinMap s p)) = p := by
  ext i; fin_cases i <;> cases s <;> cases b <;> simp [endCoord, edgeTurn, joinMap]

/-- The two reversals differ by signs only. -/
theorem endCoord_coords (s b : Bool) (x : V) :
    endCoord s b x 0 = endCoord true b x 0 ∧
      endCoord s b x 1 ^ 2 = endCoord true b x 1 ^ 2 ∧
      |endCoord s b x 1| = |endCoord true b x 1| ∧
      (endCoord s b x 2 = 0 ↔ endCoord true b x 2 = 0) := by
  cases s <;> cases b <;> simp [endCoord]

/-- Measured from the two ends the first coordinates add up to twenty. -/
theorem endCoord_not (s s' b : Bool) (x : V) :
    endCoord s (!b) x 0 = 20 - endCoord s' b x 0 := by
  cases b <;> simp [endCoord] <;> ring

/-- The half turn of the edge exchanges its ends. -/
theorem endCoord_flipLinear (b : Bool) (x : V) :
    endCoord true b (flipLinear x) = endCoord true (!b) x := by
  ext i; fin_cases i <;> cases b <;> simp [endCoord, flipLinear_apply] <;> ring

/-- The coordinates at an end are affine of positive determinant. -/
theorem exists_endCoord_affine (s b : Bool) :
    ∃ L : V →L[ℝ] V, (∀ x, HasFDerivAt (endCoord s b) L x) ∧ ContDiff ℝ ∞ (endCoord s b) ∧
      0 < LinearMap.det L.toLinearMap := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => bif b then !₂[-v 0, cond s (v 2) (-v 2), cond s (v 1) (-v 1)]
        else !₂[v 0, cond s (v 1) (-v 1), cond s (v 2) (-v 2)]
      map_add' := fun v w => by cases s <;> cases b <;> ext j <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun c v => by cases s <;> cases b <;> ext j <;> fin_cases j <;> simp }
  have hL : endCoord s b = fun v => !₂[(10 : ℝ), 0, 0] + L v := by
    funext v
    cases hs : s <;> cases hb : b <;> ext j <;> fin_cases j <;>
      simp [endCoord, L, hs, hb, sub_eq_add_neg]
  refine ⟨L, fun x => hL ▸ L.hasFDerivAt.const_add _, hL ▸ contDiff_const.add L.contDiff, ?_⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases hs : s <;> cases hb : b <;> simp [L, hs, hb, LinearMap.toMatrix_apply]

/-- The coordinates at an end are continuous. -/
theorem continuous_endCoord_apply (s b : Bool) (i : Fin 3) :
    Continuous fun x => endCoord s b x i := by
  obtain ⟨L, -, hL, -⟩ := exists_endCoord_affine s b
  exact (UnknotTube.contDiff_coord i).continuous.comp hL.continuous

/-- The oval of the half `b` of an edge, in the edge's coordinates. -/
def oval (b : Bool) : Set V := {x | widen.symm (endCoord true b x) ∈ roundOval}

/-- The box about the disc of that oval. -/
def ovalDisc (b : Bool) : Set V :=
  {x | endCoord true b x 2 = 0 ∧ endCoord true b x 0 ∈ Icc (-3 / 2 : ℝ) (23 / 2) ∧
    |endCoord true b x 1| ≤ 1}

/-- Where the plane of the oval frames it. -/
def ovalWindow (b : Bool) : Set V :=
  {x | -3 < endCoord true b x 0 ∧ endCoord true b x 0 < 13 ∧
    1 / 4 < endCoord true b x 0 ^ 2 + endCoord true b x 1 ^ 2 ∧
    1 / 4 < (10 - endCoord true b x 0) ^ 2 + endCoord true b x 1 ^ 2}

/-- The box of the hairpin's disc. -/
def hairpinBox : Set V := {p | p 2 = 0 ∧ p 0 ∈ Icc (-3 / 2 : ℝ) 6 ∧ |p 1| ≤ 1}

/-- The window of an oval is open. -/
theorem isOpen_ovalWindow (b : Bool) : IsOpen (ovalWindow b) := by
  have h := continuous_endCoord_apply true b
  exact (isOpen_lt continuous_const (h 0)).inter ((isOpen_lt (h 0) continuous_const).inter
    ((isOpen_lt continuous_const (((h 0).pow 2).add ((h 1).pow 2))).inter
      (isOpen_lt continuous_const (((continuous_const.sub (h 0)).pow 2).add ((h 1).pow 2)))))

/-- The hairpin does not see the signs of the height. -/
theorem mem_hairpin_congr {p q : V} (h0 : p 0 = q 0) (h1 : p 1 ^ 2 = q 1 ^ 2)
    (h2 : p 2 = 0 ↔ q 2 = 0) : p ∈ hairpin ↔ q ∈ hairpin := by
  simp [hairpin, h0, h1, h2]

/-- The hairpin lies in the box of its disc and off the middle cylinder. -/
theorem hairpin_bounds {p : V} (hp : p ∈ hairpin) :
    p ∈ hairpinBox ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2 := by
  have h0 := neg_three_half_le_of_mem hp
  refine ⟨⟨hp.2.2, ⟨h0, hp.1⟩, abs_le_one_iff_mul_self_le_one.2 ?_⟩, ?_⟩
  · rw [← sq, hp.2.1]; exact profile_le_one _
  · rcases le_or_gt (p 0) (-1) with ha | ha
    · nlinarith [sq_nonneg (p 1)]
    · nlinarith [half_le_profile ha.le, hp.2.1, sq_nonneg (p 0)]

/-- An oval in the coordinates at its end: the hairpin, and its mirror behind the joint. -/
theorem mem_oval {b : Bool} {x : V} (s : Bool) :
    (endCoord s b x 0 ≤ 6 → (x ∈ oval b ↔ endCoord s b x ∈ hairpin)) ∧
      (4 ≤ endCoord s b x 0 → (x ∈ oval b ↔ joinMap s (endCoord s b x) ∈ hairpin)) := by
  obtain ⟨e0, e1, -, e2⟩ := endCoord_coords s b x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_hairpin_congr e0 e1 e2, mem_hairpin_iff_widen (e0 ▸ h)]
    exact Iff.rfl
  · rw [show x ∈ oval b ↔ widen.symm (endCoord true b x) ∈ roundOval from Iff.rfl,
      ← joinMap_mem_hairpin_iff_widen s (e0 ▸ h)]
    refine mem_hairpin_congr ?_ ?_ ?_ <;> cases s <;> simp [joinMap, e0, e1, e2]

/-- The oval lies in its disc's box and in its window. -/
theorem oval_subset (b : Bool) : oval b ⊆ ovalDisc b ∩ ovalWindow b := by
  intro x hx
  rcases le_or_gt (endCoord true b x 0) 5 with h | h
  · obtain ⟨⟨h2, h0, h1⟩, hq⟩ :=
      hairpin_bounds (((mem_oval true).1 (by linarith)).1 hx)
    refine ⟨⟨h2, ⟨h0.1, by linarith⟩, h1⟩, by linarith [h0.1], by linarith, hq, ?_⟩
    nlinarith [sq_nonneg (endCoord true b x 1)]
  · obtain ⟨⟨h2, h0, h1⟩, hq⟩ :=
      hairpin_bounds (((mem_oval true).2 (by linarith)).1 hx)
    simp [joinMap] at h0 h1 h2 hq
    refine ⟨⟨h2, ⟨by linarith, by linarith [h0.1]⟩, h1⟩, by linarith, by linarith [h0.1],
      by nlinarith [sq_nonneg (endCoord true b x 1)], by linarith⟩

/-- The two ovals are those of the clasp. -/
theorem oval_eq : oval false = ClaspModel.leftOval ∧ oval true = ClaspModel.rightOval := by
  have e : oval false = ClaspModel.leftOval := by
    ext x
    simp [oval, ClaspModel.leftOval, endCoord, add_comm]
  refine ⟨e, ?_⟩
  ext x
  rw [ClaspModel.rightOval, ← e, ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage]
  show _ ↔ widen.symm (endCoord true false (flipLinear.symm x)) ∈ roundOval
  conv_lhs => rw [← flipLinear.apply_symm_apply x]
  show widen.symm (endCoord true true (flipLinear (flipLinear.symm x))) ∈ roundOval ↔ _
  rw [endCoord_flipLinear]
  exact Iff.rfl

end Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o) (e : Fin G.numEdges)

/-- The box of an edge and its two ends, less the holes of leaves. -/
def armDomain : Set V :=
  {x | |x 0| < 13 ∧ |x 1| < 2 ∧ |x 2| < 2 ∧ ∀ b, G.kind (G.attach (e, b)).1 = .leaf →
    1 / 4 < endCoord true b x 0 ^ 2 + endCoord true b x 1 ^ 2}

/-- The charts of an edge and of the constituents at its ends, glued in the middle of the
joints. -/
def armChart (x : V) : M :=
  if endCoord true false x 0 < 5 then
    G.nearChart (e, false) (endCoord (G.reversal (e, false)) false x)
  else if endCoord true true x 0 < 5 then
    G.nearChart (e, true) (endCoord (G.reversal (e, true)) true x)
  else G.edgeChart e x

theorem isOpen_armDomain : IsOpen (G.armDomain e) := by
  have c := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous
  refine (isOpen_lt (c 0).abs continuous_const).inter ((isOpen_lt (c 1).abs continuous_const).inter
    ((isOpen_lt (c 2).abs continuous_const).inter ?_))
  show IsOpen {x : V | ∀ b, G.kind (G.attach (e, b)).1 = .leaf → _}
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (((continuous_endCoord_apply true b 0).pow 2).add
      ((continuous_endCoord_apply true b 1).pow 2))

variable {G e}

/-- The coordinates of a point of the box at one end. -/
theorem armDomain_endCoord {x : V} (hx : x ∈ G.armDomain e) (s b : Bool) :
    -3 < endCoord s b x 0 ∧ endCoord s b x 0 < 23 ∧ |endCoord s b x 1| < 2 ∧
      |endCoord s b x 2| < 2 := by
  obtain ⟨h0, h1, h2, -⟩ := hx
  rw [abs_lt] at h0
  cases s <;> cases b <;> simp [endCoord, h1, h2] <;> constructor <;> linarith

theorem endCoord_mem_slab {x : V} (hx : x ∈ G.armDomain e) (s : Bool) {b : Bool}
    (h : endCoord true b x 0 ≤ 6) : endCoord s b x ∈ slab := by
  obtain ⟨a, -, c, d⟩ := armDomain_endCoord hx s b
  rw [abs_lt] at c d
  exact ⟨⟨a.le, (endCoord_coords s b x).1.trans_le h⟩, ⟨c.1.le, c.2.le⟩, d.1.le, d.2.le⟩

/-- A point near an end, turned into the constituent, lies in its region. -/
theorem turn_endCoord_mem {x : V} (hx : x ∈ G.armDomain e) {b : Bool}
    (h : endCoord true b x 0 ≤ 6) :
    (G.kind (G.attach (e, b)).1).turn (G.attach (e, b)).2 (endCoord (G.reversal (e, b)) b x) ∈
        (G.kind (G.attach (e, b)).1).region ∧
      (G.kind (G.attach (e, b)).1).turn (G.attach (e, b)).2 (endCoord (G.reversal (e, b)) b x) ∈
        (G.kind (G.attach (e, b)).1).domain := by
  refine Constituent.turn_mem' _ _ (endCoord_mem_slab hx _ h) fun hk => ?_
  obtain ⟨e0, e1, -, -⟩ := endCoord_coords (G.reversal (e, b)) b x
  rw [e0, e1]
  exact (hx.2.2.2 b hk).le

/-- Away from both ends a point lies in the edge's region. -/
theorem mem_edgeRegion_of_le {x : V} (hx : x ∈ G.armDomain e)
    (h : ∀ b, 4 ≤ endCoord true b x 0) : x ∈ edgeRegion := by
  have hf := h false
  have ht := h true
  simp [endCoord] at hf ht
  obtain ⟨-, h1, h2, -⟩ := hx
  rw [abs_lt] at h1 h2
  exact ClasperModels.mem_edgeRegion.2
    ⟨⟨by linarith, by linarith⟩, ⟨h1.1.le, h1.2.le⟩, h2.1.le, h2.2.le⟩

/-- On a joint the chart at the constituent and the chart of the edge agree. -/
theorem nearChart_endCoord_eq {x : V} (hx : x ∈ G.armDomain e) {b : Bool}
    (h4 : 4 ≤ endCoord true b x 0) (h6 : endCoord true b x 0 ≤ 6) :
    G.nearChart (e, b) (endCoord (G.reversal (e, b)) b x) = G.edgeChart e x := by
  have hp : endCoord (G.reversal (e, b)) b x ∈ joint :=
    ⟨⟨(endCoord_coords _ b x).1 ▸ h4, (endCoord_coords _ b x).1 ▸ h6⟩,
      (endCoord_mem_slab hx _ h6).2⟩
  rw [G.nearChart_eq_farChart _ hp]
  show G.edgeChart e (edgeTurn b (joinMap _ _)) = _
  rw [edgeTurn_joinMap_endCoord]

theorem armChart_eq_near {x : V} (hx : x ∈ G.armDomain e) {b : Bool}
    (h : endCoord true b x 0 ≤ 6) :
    G.armChart e x = G.nearChart (e, b) (endCoord (G.reversal (e, b)) b x) := by
  have hn : endCoord true (!b) x 0 = 20 - endCoord true b x 0 := endCoord_not _ _ b x
  unfold armChart
  cases b <;> simp only [Bool.not_false, Bool.not_true] at hn <;> split_ifs <;>
    first
      | rfl
      | linarith
      | exact (nearChart_endCoord_eq hx (by linarith) h).symm

theorem armChart_eq_edge {x : V} (hx : x ∈ G.armDomain e) (h : ∀ b, 4 ≤ endCoord true b x 0) :
    G.armChart e x = G.edgeChart e x := by
  unfold armChart
  split_ifs with h1 h2
  · exact nearChart_endCoord_eq hx (h _) (by linarith)
  · exact nearChart_endCoord_eq hx (h _) (by linarith)
  · rfl

/-- Each point of the box is near an end or away from both. -/
theorem near_or_far (x : V) :
    (∃ b, endCoord true b x 0 < 5) ∨ ∀ b, 5 ≤ endCoord true b x 0 := by
  rcases lt_or_ge (endCoord true false x 0) 5 with h | h
  · exact .inl ⟨false, h⟩
  rcases lt_or_ge (endCoord true true x 0) 5 with h' | h'
  · exact .inl ⟨true, h'⟩
  exact .inr fun b => by cases b <;> assumption

theorem armChart_mem_region {x : V} (hx : x ∈ G.armDomain e) : G.armChart e x ∈ G.region := by
  rcases near_or_far x with ⟨b, h⟩ | h
  · rw [armChart_eq_near hx (b := b) (by linarith)]
    exact .inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (turn_endCoord_mem hx (by linarith)).1⟩)
  · rw [armChart_eq_edge hx fun b => by linarith [h b]]
    exact .inr (mem_iUnion.2
      ⟨e, mem_image_of_mem _ (mem_edgeRegion_of_le hx fun b => by linarith [h b])⟩)

/-- The chart along an edge whose ends are at two constituents is injective. -/
theorem armChart_injOn (hv : (G.attach (e, false)).1 ≠ (G.attach (e, true)).1) :
    InjOn (G.armChart e) (G.armDomain e) := by
  have hmixed : ∀ {x y : V}, x ∈ G.armDomain e → y ∈ G.armDomain e →
      ∀ {b}, endCoord true b x 0 < 5 → (∀ c, 5 ≤ endCoord true c y 0) →
      G.armChart e x = G.armChart e y → x = y := by
    intro x y hx hy b hb hy' h
    have h6 : endCoord true b x 0 ≤ 6 := by linarith
    obtain ⟨hr, hd⟩ := turn_endCoord_mem hx h6
    rw [armChart_eq_near hx h6, armChart_eq_edge hy fun c => by linarith [hy' c]] at h
    have hmem : G.nearChart (e, b) (endCoord (G.reversal (e, b)) b x) ∈
        G.constituentChart (G.attach (e, b)).1 '' (G.kind (G.attach (e, b)).1).region ∩
          G.edgeChart e '' edgeRegion :=
      ⟨mem_image_of_mem _ hr, h ▸ mem_image_of_mem _
        (mem_edgeRegion_of_le hy fun c => by linarith [hy' c])⟩
    obtain ⟨j, -, _, ⟨r, hrj, rfl⟩, e'⟩ := by simpa only [mem_iUnion] using G.inter_subset _ _ hmem
    have e'' := (G.constituentChart_isPositiveEmbeddingOn _).injOn
      (Constituent.turn_mem _ _ ⟨⟨by linarith [hrj.1.1], hrj.1.2⟩, hrj.2⟩
        (by nlinarith [hrj.1.1, sq_nonneg (r 1)])).2 hd e'
    obtain ⟨-, rfl⟩ := turn_joint_eq_turn hrj
      ⟨(armDomain_endCoord hx _ b).2.2.1, (armDomain_endCoord hx _ b).2.2.2⟩ e''
    rw [nearChart_endCoord_eq hx ((endCoord_coords _ b x).1 ▸ hrj.1.1) h6] at h
    exact (G.edgeChart_isPositiveEmbeddingOn e).injOn (mem_univ _) (mem_univ _) h
  intro x hx y hy h
  rcases near_or_far x with ⟨b, hb⟩ | hx' <;> rcases near_or_far y with ⟨c, hc⟩ | hy'
  · obtain ⟨hr, hd⟩ := turn_endCoord_mem hx (b := b) (by linarith)
    obtain ⟨hr', hd'⟩ := turn_endCoord_mem hy (b := c) (by linarith)
    rw [armChart_eq_near hx (b := b) (by linarith), armChart_eq_near hy (b := c) (by linarith)] at h
    obtain rfl : b = c := by
      by_contra hbc
      have hne : (G.attach (e, b)).1 ≠ (G.attach (e, c)).1 := by
        cases b <;> cases c <;> first | exact absurd rfl hbc | exact hv | exact hv.symm
      exact disjoint_left.1 (G.constituents_disjoint hne) (mem_image_of_mem _ hr) ⟨_, hr', h.symm⟩
    have e' := nodeTurn_injective _
      ((G.constituentChart_isPositiveEmbeddingOn _).injOn hd hd' h)
    rw [← edgeTurn_joinMap_endCoord (G.reversal (e, b)) b x, e', edgeTurn_joinMap_endCoord]
  · exact hmixed hx hy hb hy' h
  · exact (hmixed hy hx hc hx' h.symm).symm
  · rw [armChart_eq_edge hx fun b => by linarith [hx' b],
      armChart_eq_edge hy fun b => by linarith [hy' b]] at h
    exact (G.edgeChart_isPositiveEmbeddingOn e).injOn (mem_univ _) (mem_univ _) h

/-- The chart along an edge is smooth and preserves orientation. -/
theorem armChart_smooth {x : V} (hx : x ∈ G.armDomain e) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (G.armChart e) x ∧
      PreservesOrientationAt (standardOrientation 3) o (G.armChart e) x := by
  have hopen := (G.isOpen_armDomain e).mem_nhds hx
  rcases near_or_far x with ⟨b, hb⟩ | h
  · have ev : G.armChart e =ᶠ[𝓝 x]
        fun y => G.nearChart (e, b) (endCoord (G.reversal (e, b)) b y) := by
      filter_upwards [hopen, (isOpen_lt (continuous_endCoord_apply true b 0)
        continuous_const).mem_nhds hb] with y hy hy5
      exact armChart_eq_near hy (le_trans (le_of_lt hy5) (by norm_num))
    obtain ⟨L, hL, hLd⟩ := exists_nodeTurn_linear
      (Fin.castLE (G.kind (G.attach (e, b)).1).numEnds_le (G.attach (e, b)).2)
    obtain ⟨D, hD, hDs, hDd⟩ := exists_endCoord_affine (G.reversal (e, b)) b
    obtain ⟨h1, h2⟩ := (G.constituentChart_isPositiveEmbeddingOn (G.attach (e, b)).1).smooth_comp
      (g := (G.kind (G.attach (e, b)).1).turn (G.attach (e, b)).2 ∘
        endCoord (G.reversal (e, b)) b) (L := L.comp D) (p := x)
      (Constituent.isOpen_chartDomain _) (turn_endCoord_mem hx (by linarith)).2
      (by rw [Constituent.turn_eq, ← hL]; exact L.contDiff.comp hDs)
      (by rw [Constituent.turn_eq, ← hL]; exact L.hasFDerivAt.comp x (hD x))
      (by rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]; exact mul_pos hLd hDd)
    exact ⟨h1.congr_of_eventuallyEq ev, h2.congr ev⟩
  · have ev : G.armChart e =ᶠ[𝓝 x] G.edgeChart e := by
      filter_upwards [hopen, eventually_all.2 fun b => (isOpen_lt continuous_const
        (continuous_endCoord_apply true b 0)).mem_nhds (show 4 < endCoord true b x 0 by
          linarith [h b])] with y hy hy4
      exact armChart_eq_edge hy fun b => le_of_lt (hy4 b)
    have he := G.edgeChart_isPositiveEmbeddingOn e
    exact ⟨(he.contMDiffAt isOpen_univ (mem_univ x)).congr_of_eventuallyEq ev,
      (he.preservesOrientationAt (mem_univ x)).congr ev⟩

theorem isLocalDiffeomorphAt_armChart (hv : (G.attach (e, false)).1 ≠ (G.attach (e, true)).1)
    {x : V} (hx : x ∈ G.armDomain e) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G.armChart e) x :=
  isLocalDiffeomorphAt_of_injOn (G.isOpen_armDomain e)
    (fun _ hy => (armChart_smooth hy).1.contMDiffWithinAt) (armChart_injOn hv)
    (fun _ hy => (armChart_smooth hy).2.bijective) hx

/-- The box of the disc at an end without a hole, and every oval, lie in the domain. -/
theorem mem_armDomain {b : Bool} {x : V} (hx : x ∈ ovalDisc b)
    (hk : G.kind (G.attach (e, b)).1 = .leaf →
      1 / 4 < endCoord true b x 0 ^ 2 + endCoord true b x 1 ^ 2) :
    x ∈ G.armDomain e := by
  obtain ⟨h2, ⟨h0, h0'⟩, h1⟩ := hx
  have hbox : |x 0| < 13 ∧ |x 1| < 2 ∧ |x 2| < 2 := by
    cases b <;> simp [endCoord] at h0 h0' h1 h2 <;> simp [h2, abs_lt] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith [abs_le.1 h1], by linarith [abs_le.1 h1]⟩
  refine ⟨hbox.1, hbox.2.1, hbox.2.2, fun c hc => ?_⟩
  by_cases hcb : c = b
  · subst hcb; exact hk hc
  · obtain rfl : c = !b := by cases b <;> cases c <;> simp at hcb ⊢
    rw [endCoord_not true true b x]
    nlinarith [sq_nonneg (endCoord true (!b) x 1)]

theorem oval_subset_armDomain (b : Bool) : oval b ⊆ G.armDomain e := fun _ hx =>
  mem_armDomain (oval_subset b hx).1 fun _ => (oval_subset b hx).2.2.2.1

/-- The chart along an edge carries an oval onto the component of that half. -/
theorem armChart_image_oval (b : Bool) :
    G.armChart e '' oval b = G.halfEdgeImage (e, b) hairpin := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hd := oval_subset_armDomain b hx (G := G) (e := e)
    set s := G.reversal (e, b)
    rcases le_or_gt (endCoord true b x 0) 6 with h | h
    · rw [armChart_eq_near hd h]
      exact .inl (mem_image_of_mem _ (mem_image_of_mem _
        (((mem_oval s).1 ((endCoord_coords s b x).1.trans_le h)).1 hx)))
    · have hn : endCoord true (!b) x 0 = 20 - endCoord true b x 0 := endCoord_not _ _ b x
      have h23 := (oval_subset b hx).1.2.1.2
      rw [armChart_eq_edge hd fun c => by
        cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hn <;> linarith]
      refine .inr (mem_image_of_mem _ ⟨joinMap s (endCoord s b x), ?_,
        edgeTurn_joinMap_endCoord s b x⟩)
      exact ((mem_oval s).2 (by linarith [(endCoord_coords s b x).1])).1 hx
  · set s := G.reversal (e, b)
    rintro _ (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    · set x := edgeTurn b (joinMap s q) with hx
      have ec : endCoord s b x = q := endCoord_edgeTurn_joinMap s b q
      have hxo : x ∈ oval b := ((mem_oval s).1 (by rw [ec]; exact hq.1)).2 (by rwa [ec])
      refine ⟨x, hxo, ?_⟩
      rw [armChart_eq_near (oval_subset_armDomain b hxo)
        (show endCoord true b x 0 ≤ 6 by rw [← (endCoord_coords s b x).1, ec]; exact hq.1), ec]
      rfl
    · set x := edgeTurn b q with hx
      have ec : endCoord s b x = joinMap s q := by
        rw [hx, ← joinMap_joinMap s q, endCoord_edgeTurn_joinMap, joinMap_joinMap]
      have h4 : 4 ≤ endCoord s b x 0 := by
        rw [ec]; simp [joinMap]; linarith [hq.1]
      have hxo : x ∈ oval b := ((mem_oval s).2 h4).2 (by rwa [ec, joinMap_joinMap])
      refine ⟨x, hxo, armChart_eq_edge (oval_subset_armDomain b hxo) fun c => ?_⟩
      have h13 := (oval_subset b hxo).2.2.1
      have hn : endCoord true (!b) x 0 = 20 - endCoord true b x 0 := endCoord_not _ _ b x
      have := (endCoord_coords s b x).1
      cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hn <;> linarith

/-- The chart along an edge carries the box of a disc at an end without a hole into the boxes of
the hairpins' discs of that half. -/
theorem armChart_image_ovalDisc {b : Bool} (hk : G.kind (G.attach (e, b)).1 ≠ .leaf) :
    G.armChart e '' ovalDisc b ⊆ G.halfEdgeImage (e, b) hairpinBox := by
  rintro _ ⟨x, hx, rfl⟩
  have hd : x ∈ G.armDomain e := mem_armDomain hx fun h => absurd h hk
  obtain ⟨h2, ⟨h0, h0'⟩, h1⟩ := hx
  set s := G.reversal (e, b)
  obtain ⟨e0, -, e1, e2⟩ := endCoord_coords s b x
  rcases le_or_gt (endCoord true b x 0) 6 with h | h
  · rw [armChart_eq_near hd h]
    exact .inl (mem_image_of_mem _ (mem_image_of_mem _
      ⟨e2.2 h2, ⟨e0.symm ▸ h0, e0.symm ▸ h⟩, e1.symm ▸ h1⟩))
  · have hn : endCoord true (!b) x 0 = 20 - endCoord true b x 0 := endCoord_not _ _ b x
    rw [armChart_eq_edge hd fun c => by
      cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hn <;> linarith]
    refine .inr (mem_image_of_mem _ ⟨joinMap s (endCoord s b x), ?_,
      edgeTurn_joinMap_endCoord s b x⟩)
    cases hs : s <;> simp [hairpinBox, joinMap, hs] at e0 e1 e2 ⊢ <;>
      simp [e0, e1, e2, h2, h1] <;> constructor <;> linarith

/-- In the window of an oval its plane goes into the framing planes of that half. -/
theorem armChart_mem_framingPlane {b : Bool} {x : V} (hd : x ∈ G.armDomain e)
    (hw : x ∈ ovalWindow b) (hp : endCoord true b x 2 = 0) :
    G.armChart e x ∈ G.halfEdgeImage (e, b) framingPlane := by
  obtain ⟨hw0, hw0', hwq, hwq'⟩ := hw
  set s := G.reversal (e, b)
  obtain ⟨e0, e1, e1', e2⟩ := endCoord_coords s b x
  rcases le_or_gt (endCoord true b x 0) 6 with h | h
  · rw [armChart_eq_near hd h]
    exact .inl (mem_image_of_mem _ (mem_image_of_mem _
      ⟨endCoord_mem_slab hd s h, e2.2 hp, by rw [e0, e1]; exact hwq.le⟩))
  · have hn : endCoord true (!b) x 0 = 20 - endCoord true b x 0 := endCoord_not _ _ b x
    rw [armChart_eq_edge hd fun c => by
      cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hn <;> linarith]
    refine .inr (mem_image_of_mem _ ⟨joinMap s (endCoord s b x), ?_,
      edgeTurn_joinMap_endCoord s b x⟩)
    obtain ⟨-, -, h1, h2⟩ := armDomain_endCoord hd s b
    rw [abs_lt] at h1 h2
    cases hs : s <;> simp [framingPlane, slab, joinMap, hs] at e0 e1 e2 h1 h2 ⊢ <;>
      simp [e0, e1, e2, hp] <;> and_intros <;> linarith

end GraphClasper

end Canon
