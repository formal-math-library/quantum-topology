/-
A tangle of the planar operad with three internal discs and one closed string.
-/
import Canon.Lemmas.Planar.AxisRegions
import Canon.Lemmas.Planar.CircleArc
import Canon.Lemmas.Planar.TwoDiscs
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# A tangle with three internal discs and a circle

A picture in the closed unit disc, built as a `PlanarAlgebra.PlanarTangle` for the tests of
labelled tangles and their classes.  Its internal discs have colour `0` and lie on the vertical
axis: `D₁` of radius `1 / 16` around `-3 i / 8`, `D₂` of radius `1 / 4` around `i / 2` and `D₃`
of radius `1 / 16` around `-5 i / 8`.  Its one string is the circle of radius `1 / 4` around
`-i / 2`, which has `D₁` and `D₃` inside and `D₂` outside.

* `PlanarAlgebra.ThreeDiscs.threeDiscsDiagram`: the discs and the circle.  The complement has
  two regions, `loopInside` and `loopOutside`.
* `PlanarAlgebra.ThreeDiscs.threeDiscsTangle`: black inside the circle and white outside.
* `PlanarAlgebra.ThreeDiscs.exists_prop_tangleClasses`: whether an internal disc away from the
  closure of the black set carries the label `true` is a property of the class of a tangle
  with boolean labels; in the picture above that disc is `D₂`
  (`PlanarAlgebra.ThreeDiscs.exists_disjoint_closure_black_iff`).
-/

open Set Metric PlanarCurve
open scoped ContDiff Real

namespace PlanarAlgebra.ThreeDiscs

/-- The map `z ↦ r z + c`, for `r > 0`, is an orientation-preserving diffeomorphism of the
plane. -/
theorem isOrientedDiffeo_discChart (c : ℂ) (r : ℝ) (hr : 0 < r) :
    IsOrientedDiffeo (discChart c r hr) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hs : ⇑(discChart c r hr).symm = fun w => (r : ℂ)⁻¹ * (w - c) := by
    funext w
    rw [Homeomorph.symm_apply_eq, discChart_apply, mul_inv_cancel_left₀ hr', sub_add_cancel]
  refine ⟨(contDiff_const.mul contDiff_id).add contDiff_const, ?_, fun z => ?_⟩
  · rw [hs]
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  · have h : fderiv ℝ (⇑(discChart c r hr)) z = ContinuousLinearMap.mul ℝ ℂ (r : ℂ) := by
      show fderiv ℝ (fun w : ℂ => (r : ℂ) * w + c) z = _
      rw [fderiv_add_const]
      exact (ContinuousLinearMap.mul ℝ ℂ (r : ℂ)).hasFDerivAt.fderiv
    have h' : ((ContinuousLinearMap.mul ℝ ℂ (r : ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.mul ℝ ℂ (r : ℂ) := rfl
    rw [h, h', ← Algebra.coe_lmul_eq_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hr'

/-- The heights of the centres of the three discs. -/
noncomputable def discHeight : Fin 3 → ℝ := ![-(3 / 8), 1 / 2, -(5 / 8)]

/-- The radii of the three discs. -/
noncomputable def discRadius : Fin 3 → ℝ := ![1 / 16, 1 / 4, 1 / 16]

/-- The centres of the three discs, on the vertical axis. -/
noncomputable def discCentre (j : Fin 3) : ℂ := ⟨0, discHeight j⟩

/-- The radii of the three discs are positive. -/
theorem discRadius_pos (j : Fin 3) : 0 < discRadius j := by
  fin_cases j <;> norm_num [discRadius]

/-- The three discs lie in the open unit disc. -/
theorem discs_subset_ball (j : Fin 3) : closedBall (discCentre j) (discRadius j) ⊆ ball 0 1 := by
  apply closedBall_subset_ball'
  rw [discCentre, dist_axis_zero]
  fin_cases j <;> norm_num [discRadius, discHeight]

/-- The three discs are pairwise disjoint. -/
theorem discs_disjoint {i j : Fin 3} (h : i ≠ j) :
    Disjoint (closedBall (discCentre i) (discRadius i))
      (closedBall (discCentre j) (discRadius j)) := by
  apply closedBall_disjoint_closedBall
  rw [discCentre, discCentre, dist_axis]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | norm_num [discRadius, discHeight]

/-- The two small discs lie inside the circle of radius `1 / 4` around `-i / 2`. -/
theorem discs_subset_loop {j : Fin 3} (h : j ≠ 1) :
    closedBall (discCentre j) (discRadius j) ⊆ ball ⟨0, -(1 / 2)⟩ (1 / 4) := by
  apply closedBall_subset_ball'
  rw [discCentre, dist_axis]
  fin_cases j <;> first
    | exact absurd rfl h
    | norm_num [discRadius, discHeight]

/-- The large disc lies outside the circle of radius `1 / 4` around `-i / 2`. -/
theorem disc_one_disjoint_loop :
    Disjoint (closedBall (discCentre 1) (discRadius 1)) (closedBall ⟨0, -(1 / 2)⟩ (1 / 4)) := by
  apply closedBall_disjoint_closedBall
  rw [discCentre, dist_axis]
  norm_num [discRadius, discHeight]

/-- The closed disc bounded by the circle lies in the open unit disc. -/
theorem loop_subset_ball : closedBall (⟨0, -(1 / 2)⟩ : ℂ) (1 / 4) ⊆ ball 0 1 := by
  apply closedBall_subset_ball'
  rw [dist_axis_zero]
  norm_num

/-- The circle of radius `1 / 4` around `-i / 2` meets none of the three discs. -/
theorem loop_disjoint_discs (j : Fin 3) :
    Disjoint (sphere (⟨0, -(1 / 2)⟩ : ℂ) (1 / 4)) (closedBall (discCentre j) (discRadius j)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  by_cases hj : j = 1
  · subst hj
    exact Set.disjoint_left.1 disc_one_disjoint_loop hz' (sphere_subset_closedBall hz)
  · have h1 := discs_subset_loop hj hz'
    rw [mem_sphere] at hz
    rw [mem_ball, hz] at h1
    exact lt_irrefl _ h1

/-- The charts of the outer disc and of the three internal discs. -/
noncomputable def threeDiscsChart : Fin 4 → ℂ ≃ₜ ℂ :=
  Fin.cases (Homeomorph.refl ℂ) fun i => discChart (discCentre i) (discRadius i) (discRadius_pos i)

/-- The chart of the internal disc `i` carries the closed unit disc onto the closed disc of radius
`discRadius i` around `discCentre i`. -/
theorem threeDiscsChart_succ_image (i : Fin 3) :
    threeDiscsChart i.succ '' closedBall 0 1 = closedBall (discCentre i) (discRadius i) := by
  rw [threeDiscsChart, Fin.cases_succ, discChart_image_closedBall, mul_zero, zero_add, mul_one]

/-- Each of the four charts `threeDiscsChart i` is an oriented diffeomorphism. -/
theorem isOrientedDiffeo_threeDiscsChart (i : Fin 4) : IsOrientedDiffeo (threeDiscsChart i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨contDiff_refl, contDiff_refl_symm, fun z => by
      rw [threeDiscsChart, Fin.cases_zero, det_fderiv_refl]
      exact zero_lt_one⟩
  · rw [threeDiscsChart, Fin.cases_succ]
    exact isOrientedDiffeo_discChart _ _ _

/-- The circle of radius `1 / 4` around `-i / 2`, run once anticlockwise, as a curve system
with one closed curve. -/
noncomputable def loopSystem : CurveSystem where
  m := 0
  l := 1
  curve := fun _ => circleArc ⟨0, -(1 / 2)⟩ (1 / 4) 0 (2 * π)
  smooth := fun _ => contDiff_circleArc _ _ _ _
  regular := fun _ => deriv_circleArc_ne_zero _ 0 (by norm_num) (by simp [Real.pi_ne_zero])
  injOn_arc := fun a => a.elim0
  periodic := fun _ => circleArc_periodic _ _ _
  injOn_loop := fun _ => injOn_circleArc_Ico _ 0 (by norm_num) (by simp [Real.pi_ne_zero])
    (by simp [abs_of_pos Real.pi_pos])
  disjoint := by
    rintro (a | a) (a' | a') h
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact absurd (congrArg Sum.inr (Subsingleton.elim a a')) h

/-- The support of `loopSystem` is the circle of radius `1 / 4` around `-i / 2`. -/
theorem support_loopSystem : loopSystem.support = sphere ⟨0, -(1 / 2)⟩ (1 / 4) := by
  have hs : loopSystem.support = circleArc ⟨0, -(1 / 2)⟩ (1 / 4) 0 (2 * π) '' Icc 0 1 := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => Subset.rfl
    · exact subset_iUnion
        (fun _ : Fin 0 ⊕ Fin 1 => circleArc ⟨0, -(1 / 2)⟩ (1 / 4) 0 (2 * π) '' Icc 0 1) (Sum.inr 0)
  rw [hs]
  exact image_circleArc_Icc _ 0 (by norm_num)

/-- The circle lies in the open unit disc and outside the three discs. -/
theorem loopSystem_interior :
    loopSystem.support \ range loopSystem.endpoint ⊆
      ball 0 1 \ ⋃ i : Fin 3, threeDiscsChart i.succ '' closedBall 0 1 := by
  intro z hz
  rw [support_loopSystem] at hz
  refine ⟨loop_subset_ball (sphere_subset_closedBall hz.1), fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  rw [threeDiscsChart_succ_image] at hi
  exact Set.disjoint_left.1 (loop_disjoint_discs _) hz.1 hi

/-- The diagram with three internal discs of colour `0` on the vertical axis and one closed
string, the circle of radius `1 / 4` around `-i / 2`: the small discs `D₁` and `D₃` lie inside
the circle and the large disc `D₂` outside. -/
noncomputable def threeDiscsDiagram : PlanarDiagram where
  n := 3
  chart := threeDiscsChart
  chart_diffeo := isOrientedDiffeo_threeDiscsChart
  chart_zero := rfl
  inside := fun i => (threeDiscsChart_succ_image i).trans_subset (discs_subset_ball _)
  disjoint := fun i j hij => by
    simp only [threeDiscsChart_succ_image]
    exact discs_disjoint hij
  colour := fun _ => 0
  marks := fun _ => ∅
  card_marks := fun _ => rfl
  marks_sub := fun _ => by simp
  curves := loopSystem
  interior := loopSystem_interior
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨_, hi⟩ => by simp at hi⟩

/-- The internal disc `D_{i+1}` of the diagram. -/
theorem disc_threeDiscsDiagram (i : Fin 3) :
    threeDiscsDiagram.disc i.succ = closedBall (discCentre i) (discRadius i) :=
  threeDiscsChart_succ_image i

/-- The part of the unit disc inside the circle: the open disc bounded by the circle without
the two small discs. -/
def loopInside : Set ℂ :=
  ball ⟨0, -(1 / 2)⟩ (1 / 4) \
    (closedBall ⟨0, -(3 / 8)⟩ (1 / 16) ∪ closedBall ⟨0, -(5 / 8)⟩ (1 / 16))

/-- The part of the unit disc outside the circle: the open unit disc without the large disc and
the closed disc bounded by the circle. -/
def loopOutside : Set ℂ :=
  ball 0 1 \ (closedBall ⟨0, 1 / 2⟩ (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4))

/-- The complement of the diagram: the open unit disc without the circle and the three
discs. -/
theorem mem_complement_threeDiscsDiagram (z : ℂ) :
    z ∈ threeDiscsDiagram.complement ↔ z ∈ ball (0 : ℂ) 1 ∧
      z ∉ sphere (⟨0, -(1 / 2)⟩ : ℂ) (1 / 4) ∧
      ∀ j, z ∉ closedBall (discCentre j) (discRadius j) := by
  have hs : threeDiscsDiagram.curves.support = sphere ⟨0, -(1 / 2)⟩ (1 / 4) :=
    support_loopSystem
  rw [PlanarDiagram.complement, hs, mem_sdiff, mem_union, not_or, mem_iUnion, not_exists]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j => disc_threeDiscsDiagram j ▸ h j, fun h i => (disc_threeDiscsDiagram i).symm ▸ h i⟩

/-- The complement of the diagram lies inside or outside the circle. -/
theorem complement_threeDiscsDiagram_subset :
    threeDiscsDiagram.complement ⊆
      ball ⟨0, -(1 / 2)⟩ (1 / 4) ∪ (closedBall ⟨0, -(1 / 2)⟩ (1 / 4))ᶜ := by
  intro z hz
  have h := ((mem_complement_threeDiscsDiagram z).1 hz).2.1
  rw [mem_sphere] at h
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (mem_ball.2 h)
  · exact Or.inr fun h' => not_le.2 h (mem_closedBall.1 h')

/-- The part of the complement inside the circle. -/
theorem complement_threeDiscsDiagram_inside :
    threeDiscsDiagram.complement ∩ ball ⟨0, -(1 / 2)⟩ (1 / 4) = loopInside := by
  ext z
  rw [mem_inter_iff, mem_complement_threeDiscsDiagram, loopInside, mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨⟨-, -, h⟩, hz⟩
    exact ⟨hz, h 0, h 2⟩
  · rintro ⟨hz, h0, h2⟩
    refine ⟨⟨loop_subset_ball (ball_subset_closedBall hz), fun h => ?_, fun j => ?_⟩, hz⟩
    · rw [mem_sphere] at h
      rw [mem_ball, h] at hz
      exact lt_irrefl _ hz
    · fin_cases j
      · exact h0
      · exact fun h => Set.disjoint_left.1 disc_one_disjoint_loop h (ball_subset_closedBall hz)
      · exact h2

/-- The part of the complement outside the circle. -/
theorem complement_threeDiscsDiagram_outside :
    threeDiscsDiagram.complement ∩ (closedBall ⟨0, -(1 / 2)⟩ (1 / 4))ᶜ = loopOutside := by
  ext z
  rw [mem_inter_iff, mem_complement_threeDiscsDiagram, loopOutside, mem_sdiff, mem_union, not_or,
    mem_compl_iff]
  constructor
  · rintro ⟨⟨hz, -, h⟩, hc⟩
    exact ⟨hz, h 1, hc⟩
  · rintro ⟨hz, h1, hc⟩
    refine ⟨⟨hz, fun h => hc (sphere_subset_closedBall h), fun j => ?_⟩, hc⟩
    by_cases hj : j = 1
    · subst hj
      exact h1
    · exact fun h => hc (ball_subset_closedBall (discs_subset_loop hj h))

/-- The complement of the diagram is made of the part inside the circle and the part
outside. -/
theorem complement_threeDiscsDiagram :
    threeDiscsDiagram.complement = loopInside ∪ loopOutside := by
  rw [← complement_threeDiscsDiagram_inside, ← complement_threeDiscsDiagram_outside,
    ← inter_union_distrib_left]
  exact (inter_eq_left.2 complement_threeDiscsDiagram_subset).symm

/-- The part inside the circle is one region of the diagram. -/
theorem component_loopInside {x : ℂ} (hx : x ∈ loopInside) :
    connectedComponentIn threeDiscsDiagram.complement x = loopInside := by
  rw [← complement_threeDiscsDiagram_inside] at hx ⊢
  exact connectedComponentIn_eq_inter_of_isPreconnected complement_threeDiscsDiagram_subset
    isOpen_ball isClosed_closedBall.isOpen_compl
    (disjoint_compl_right.mono_left ball_subset_closedBall)
    (complement_threeDiscsDiagram_inside ▸ isPreconnected_quarter_ball_diff_twoDiscs) hx

/-- The part outside the circle is one region of the diagram. -/
theorem component_loopOutside {x : ℂ} (hx : x ∈ loopOutside) :
    connectedComponentIn threeDiscsDiagram.complement x = loopOutside := by
  rw [← complement_threeDiscsDiagram_outside] at hx ⊢
  exact connectedComponentIn_eq_inter_of_isPreconnected
    (complement_threeDiscsDiagram_subset.trans (union_comm _ _).le)
    isClosed_closedBall.isOpen_compl isOpen_ball
    (disjoint_compl_left.mono_right ball_subset_closedBall)
    (complement_threeDiscsDiagram_outside ▸ isPreconnected_ball_diff_twoDiscs) hx

/-- The part inside the circle and the part outside are disjoint. -/
theorem disjoint_loopInside_loopOutside : Disjoint loopInside loopOutside :=
  Set.disjoint_left.2 fun _ hx hx' => hx'.2 (Or.inr (ball_subset_closedBall hx.1))

/-- The tangle with three internal discs and a circle: the region inside the circle, around the
two small discs, is black, and the region outside is white.  All colours are `0`, so there are
no stars. -/
noncomputable def threeDiscsTangle : PlanarTangle where
  diagram := threeDiscsDiagram
  black := loopInside
  black_sub := complement_threeDiscsDiagram.symm.subset.trans' subset_union_left
  black_union := fun _ hx => (component_loopInside hx).le
  alternate := by
    intro x hx y hy hne _
    rw [complement_threeDiscsDiagram] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd ((component_loopInside hx).trans (component_loopInside hy).symm) hne
    · exact iff_of_true hx (Set.disjoint_right.1 disjoint_loopInside_loopOutside hy)
    · exact iff_of_false (Set.disjoint_right.1 disjoint_loopInside_loopOutside hx)
        (not_not.2 hy)
    · exact absurd ((component_loopOutside hx).trans (component_loopOutside hy).symm) hne
  star := fun _ => ∅
  star_zero := fun _ _ => rfl
  star_spec := fun _ h => (h rfl).elim

/-- The region next to the outer circle of the tangle with three discs is white. -/
theorem not_isOuterBlack_threeDiscsTangle : ¬threeDiscsTangle.IsOuterBlack := by
  rintro ⟨r, hr, h⟩
  have ht0 : 0 ≤ (max r 0 + 1) / 2 := by linarith [le_max_right r 0]
  have hmax : max r 0 < 1 := max_lt hr one_pos
  have hn : ‖(((max r 0 + 1) / 2 : ℝ) : ℂ)‖ = (max r 0 + 1) / 2 := Complex.norm_of_nonneg ht0
  have hb : (((max r 0 + 1) / 2 : ℝ) : ℂ) ∈ loopInside :=
    h ⟨by rw [hn]; linarith [le_max_left r 0], by rw [hn]; linarith⟩
  have h1 := mem_ball.1 hb.1
  have h2 := Complex.abs_im_le_norm ((((max r 0 + 1) / 2 : ℝ) : ℂ) - ⟨0, -(1 / 2)⟩)
  have him : ((((max r 0 + 1) / 2 : ℝ) : ℂ) - ⟨0, -(1 / 2)⟩).im = 1 / 2 := by
    rw [Complex.sub_im, Complex.ofReal_im]
    norm_num
  rw [dist_eq_norm] at h1
  rw [him, abs_of_pos (by norm_num)] at h2
  linarith

/-- Whether some internal disc away from the closure of the black set carries the label `true`
is a property of the class of a tangle with boolean labels: orientation-preserving
diffeomorphisms and renumberings of the discs respect it. -/
theorem exists_prop_tangleClasses :
    ∃ f : TangleClasses (fun _ => Bool) 0 → Prop, ∀ T, f (Quot.mk _ T) ↔
      ∃ i, Disjoint (T.1.diagram.disc i.succ) (closure T.1.black) ∧ T.1.label i = true := by
  refine ⟨Quot.lift (fun T => ∃ i, Disjoint (T.1.diagram.disc i.succ) (closure T.1.black) ∧
    T.1.label i = true) ?_, fun T => Iff.rfl⟩
  rintro T S ⟨σ, ⟨φ, -, -, hd, -, hb⟩, hl⟩
  have key : ∀ i, (Disjoint (T.1.diagram.disc i.succ) (closure T.1.black) ∧
      T.1.label i = true) ↔ (Disjoint (S.1.diagram.disc (σ i).succ) (closure S.1.black) ∧
      S.1.label (σ i) = true) := by
    intro i
    have h1 := (hd i.succ (σ i).succ (Or.inr ⟨i, rfl, rfl⟩)).1
    have h2 : T.1.label i = S.1.label (σ i) := eq_of_heq (Sigma.mk.inj (hl i)).2
    have h3 : S.1.black = φ '' T.1.black := hb.symm
    rw [← h1, h3, ← φ.image_closure, disjoint_image_iff φ.injective, h2]
  refine propext ⟨fun ⟨i, hi⟩ => ⟨σ i, (key i).1 hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, (key _).2 ?_⟩⟩
  rwa [σ.apply_symm_apply]

/-- The two small discs touch the black region. -/
theorem not_disjoint_disc_closure_loopInside {j : Fin 3} (hj : j ≠ 1) :
    ¬Disjoint (closedBall (discCentre j) (discRadius j)) (closure loopInside) := by
  have hax : ∀ y : ℝ, |y + 1 / 2| < 1 / 4 → 1 / 16 < |y + 3 / 8| → 1 / 16 < |y + 5 / 8| →
      (⟨0, y⟩ : ℂ) ∈ loopInside := by
    intro y h1 h2 h3
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_axis]
      rwa [sub_neg_eq_add]
    · rw [mem_union, not_or, mem_closedBall, mem_closedBall, dist_axis, dist_axis, not_le,
        not_le, sub_neg_eq_add, sub_neg_eq_add]
      exact ⟨h2, h3⟩
  rw [Set.not_disjoint_iff]
  fin_cases j
  · refine ⟨⟨0, -(5 / 16)⟩, ?_, (mem_closure_axis (a := -(5 / 16)) (b := -(9 / 32))
      (by norm_num) fun y hy => hax y ?_ ?_ ?_).1⟩
    · rw [mem_closedBall, discCentre, dist_axis]
      norm_num [discHeight, discRadius]
    · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    · rw [lt_abs]; left; linarith [hy.1]
    · rw [lt_abs]; left; linarith [hy.1]
  · exact absurd rfl hj
  · refine ⟨⟨0, -(11 / 16)⟩, ?_, (mem_closure_axis (a := -(23 / 32)) (b := -(11 / 16))
      (by norm_num) fun y hy => hax y ?_ ?_ ?_).2⟩
    · rw [mem_closedBall, discCentre, dist_axis]
      norm_num [discHeight, discRadius]
    · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    · rw [lt_abs]; right; linarith [hy.2]
    · rw [lt_abs]; right; linarith [hy.2]

/-- In the tangle with three discs and a circle, some internal disc away from the closure of
the black region carries the label `true` exactly when the large disc `D₂` does. -/
theorem exists_disjoint_closure_black_iff (ℓ : Fin 3 → Bool) :
    (∃ i : Fin 3, Disjoint (threeDiscsDiagram.disc i.succ) (closure threeDiscsTangle.black) ∧
      ℓ i = true) ↔ ℓ 1 = true := by
  constructor
  · rintro ⟨i, hd, hl⟩
    by_cases hj : i = 1
    · rw [← hj]
      exact hl
    · exact absurd (disc_threeDiscsDiagram i ▸ hd) (not_disjoint_disc_closure_loopInside hj)
  · intro h
    refine ⟨1, ?_, h⟩
    exact (disc_threeDiscsDiagram 1 ▸ disc_one_disjoint_loop).mono_right
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall)

end PlanarAlgebra.ThreeDiscs
