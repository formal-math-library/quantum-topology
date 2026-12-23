/-
The middle halves of the axes of a system of tubes, as data outside the boxes at the coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.MapColours
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Rows

/-!
# Axes of tubes

The middle half of the axis of each tube joins the boxes of the two coupons at the ends of its
ribbon. In any colours carried along a functor these halves are data outside the boxes.

## Main definitions

* `StandardForms.SkeinBaseChange.axesShape`: the ribbons along the middle halves of the axes.

## Main results

* `StandardForms.SkeinBaseChange.isOuter_axesShape`: they are data outside the boxes.
* `StandardForms.SkeinBaseChange.fst_figure_axesShape`: their coloured points.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- A parameter of the middle half of a height, of unit speed near both ends. -/
theorem exists_axisParam : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
    (∀ t, t ≤ 1 / 8 → h t = t + 1 / 4) ∧ ∀ t, 7 / 8 ≤ t → h t = t - 1 / 4 :=
  exists_smooth_increasing_glue (f := fun t => t + 1 / 4) (g := fun t => t - 1 / 4)
    (contDiff_id.add contDiff_const) (contDiff_id.sub contDiff_const)
    (fun t => by simp) (fun t => by simp) (by norm_num) (by norm_num)

/-- The parameter of the middle half of a height. -/
def axisParam : ℝ → ℝ :=
  exists_axisParam.choose

/-- The parameter is smooth and increases. -/
theorem axisParam_spec : ContDiff ℝ ∞ axisParam ∧ (∀ t, 0 < deriv axisParam t) ∧
    (∀ t, t ≤ 1 / 8 → axisParam t = t + 1 / 4) ∧ ∀ t, 7 / 8 ≤ t → axisParam t = t - 1 / 4 :=
  exists_axisParam.choose_spec

/-- The parameter runs through the middle half. -/
theorem axisParam_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : axisParam s ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨-, h2, h3, h4⟩ := axisParam_spec
  have hm := (strictMono_of_deriv_pos h2).monotone
  refine ⟨?_, ?_⟩
  · exact le_of_eq_of_le (by rw [h3 0 (by norm_num)]; norm_num) (hm hs.1)
  · exact le_of_le_of_eq (hm hs.2) (by rw [h4 1 (by norm_num)]; norm_num)

/-- Every height of the middle half is taken. -/
theorem exists_axisParam_eq {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ s ∈ Icc (0 : ℝ) 1, axisParam s = t := by
  obtain ⟨h1, -, h3, h4⟩ := axisParam_spec
  have h := intermediate_value_Icc zero_le_one h1.continuous.continuousOn
  rw [h3 0 (by norm_num), h4 1 (by norm_num)] at h
  obtain ⟨s, hs, he⟩ := @h t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨s, hs, he⟩

/-- The point of the axis of the cube at a height. -/
def axisPoint (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, t)

/-- A point of the axis near the cube lies in the collared cube. -/
theorem axisPoint_mem {η t : ℝ} (ht : t ∈ Icc (-η) (1 + η)) : axisPoint t ∈ collaredCube η :=
  ⟨⟨by norm_num [axisPoint], by norm_num [axisPoint]⟩,
    ⟨by norm_num [axisPoint], by norm_num [axisPoint]⟩, ht⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Shape C}
  {N : Set (ℝ × ℝ × ℝ)}

/-- The end at which a ribbon of coherent data leaves a top base. -/
def topEnd (hS : IsCoherent S) (r : Fin S.graph.ribbons) : Bool :=
  (hS r).choose

/-- The coupon whose top base a ribbon of coherent data leaves. -/
def topCoupon (hS : IsCoherent S) (r : Fin S.graph.ribbons) : Fin S.graph.coupons :=
  (hS r).choose_spec.choose

/-- The coupon whose bottom base a ribbon of coherent data enters. -/
def bottomCoupon (hS : IsCoherent S) (r : Fin S.graph.ribbons) : Fin S.graph.coupons :=
  (hS r).choose_spec.choose_spec.choose

/-- The two ends of a ribbon of coherent data. -/
theorem topEnd_spec (hS : IsCoherent S) (r : Fin S.graph.ribbons) :
    (r, topEnd hS r) ∈ S.graph.legs (topCoupon hS r) true ∧
      (r, !topEnd hS r) ∈ S.graph.legs (bottomCoupon hS r) false :=
  (hS r).choose_spec.choose_spec.choose_spec

/-- A base lies at one place only. -/
theorem eq_of_mem_legs {b : Fin S.graph.ribbons × Bool} {c c' : Fin S.graph.coupons}
    {top top' : Bool} (h : b ∈ S.graph.legs c top) (h' : b ∈ S.graph.legs c' top') :
    c = c' ∧ top = top' := by
  by_contra hne
  exact S.graph.legs_disjoint c top c' top' (fun e => hne (Prod.mk.inj e)) h h'

/-- A base at a top base is the end at which the ribbon leaves one, and a base at a bottom base
the other. -/
theorem eq_topEnd (hS : IsCoherent S) {r : Fin S.graph.ribbons} {e : Bool}
    {c : Fin S.graph.coupons} {top : Bool} (h : (r, e) ∈ S.graph.legs c top) :
    e = if top then topEnd hS r else !topEnd hS r := by
  obtain ⟨h1, h2⟩ := topEnd_spec hS r
  cases top
  · by_contra hne
    have he : e = topEnd hS r := by cases e <;> cases hc : topEnd hS r <;> simp_all
    subst he
    exact absurd (eq_of_mem_legs h h1).2 (by simp)
  · by_contra hne
    have he : e = !topEnd hS r := by cases e <;> cases hc : topEnd hS r <;> simp_all
    subst he
    exact absurd (eq_of_mem_legs h h2).2 (by simp)

/-- The signed colour of a ribbon of coherent data, at both of its ends. -/
def axisLetter (hS : IsCoherent S) (r : Fin S.graph.ribbons) : C × Bool :=
  legLetter S true (r, topEnd hS r)

/-- The letter of every leg is the letter of its ribbon. -/
theorem legLetter_eq (hS : IsCoherent S) {r : Fin S.graph.ribbons} {e : Bool}
    {c : Fin S.graph.coupons} {top : Bool} (h : (r, e) ∈ S.graph.legs c top) :
    legLetter S top (r, e) = axisLetter hS r := by
  rw [eq_topEnd hS h]
  refine Prod.ext rfl ?_
  cases top <;> cases hc : topEnd hS r <;> cases hd : S.graph.dir r <;>
    simp [legLetter, axisLetter, RibbonGraphB.upward, hc, hd]

/-- The ribbons along the middle halves of the axes. -/
abbrev axesGraph (hS : IsCoherent S) : RibbonGraphB where
  ribbons := S.graph.ribbons
  coupons := 0
  dir r := (axisLetter hS r).2
  annular _ := false
  legs c := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] (F : C ⥤ V)

/-- The middle halves of the axes of the tubes, in the colours carried along. -/
abbrev axesShape (hS : IsCoherent S) (Q : TubeSystem S N) : Shape V :=
  Shape.mk (axesGraph hS)
    { ribbon := fun r => F.obj (S.colouring.ribbon r)
      coupon := fun c => c.elim0 }
    (fun r s => Q.tube r (axisPoint (axisParam s)))
    (fun r s => fderiv ℝ (Q.tube r) (axisPoint (axisParam s)) (1, 0, 0)) fun c => c.elim0

variable {F} {hS : IsCoherent S} {Q : TubeSystem S N}

/-- The derivative of an axis. -/
theorem deriv_axis (r : Fin S.graph.ribbons) (s : ℝ) :
    deriv (fun s => Q.tube r (axisPoint (axisParam s))) s =
      fderiv ℝ (Q.tube r) (axisPoint (axisParam s)) (0, 0, deriv axisParam s) := by
  refine HasDerivAt.deriv ((Q.isBoxes_tube.differentiable r _).hasFDerivAt.comp_hasDerivAt s ?_)
  exact (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
    ((axisParam_spec.1.differentiable (by simp) s).hasDerivAt))

/-- Near an end a tube is a translated strip, to first order across. -/
theorem fderiv_tube_across {r : Fin S.graph.ribbons} {c : Fin S.graph.coupons} {n i : ℕ}
    {d t : ℝ} (ht : t ∈ Icc (-Q.collar) (1 + Q.collar))
    (h : ∀ p ∈ collaredCube Q.collar, p.2.2 = t →
      Q.tube r p = Q.box c (stripMap Q.prof n i d p)) :
    fderiv ℝ (Q.tube r) (axisPoint t) (1, 0, 0) =
      fderiv ℝ (Q.box c) (stripMap Q.prof n i d (axisPoint t)) (1, 0, 0) := by
  set y := (stripMap Q.prof n i d (axisPoint t)).2.1 with hy
  have h1 : HasDerivAt (fun x : ℝ => Q.tube r ((x, 1 / 2, t) : ℝ × ℝ × ℝ))
      (fderiv ℝ (Q.tube r) (axisPoint t) (1, 0, 0)) (1 / 2) :=
    (Q.isBoxes_tube.differentiable r (axisPoint t)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const _ (1 / 2 : ℝ)).prodMk (hasDerivAt_const _ t)))
  have h2 : HasDerivAt (fun x : ℝ => Q.box c ((x, y, t + d) : ℝ × ℝ × ℝ))
      (fderiv ℝ (Q.box c) (stripMap Q.prof n i d (axisPoint t)) (1, 0, 0)) (1 / 2) :=
    (Q.isBoxes_box.differentiable c (stripMap Q.prof n i d (axisPoint t))).hasFDerivAt
      |>.comp_hasDerivAt (1 / 2 : ℝ)
        ((hasDerivAt_id (1 / 2 : ℝ)).prodMk
          ((hasDerivAt_const _ y).prodMk (hasDerivAt_const _ (t + d))))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
  exact h _ ⟨hx, ⟨by norm_num, by norm_num⟩, ht⟩ rfl

/-- The strip at the point of the axis. -/
theorem stripMap_axisPoint {C' : Type*} (l : List (C' × Bool)) (j : Fin (ends (listRow l)).length)
    (d t : ℝ) :
    stripMap Q.prof l.length j d (axisPoint t) = (1 / 2, rowY (listRow l) j, t + d) := by
  rw [rowY_listRow]
  simp only [stripMap, axisPoint, Q.prof_eq (1 / 2) ⟨by norm_num, by norm_num⟩]

/-- Near the top of the box of a coupon an axis is vertical. -/
theorem tube_eq_top (c : Fin S.graph.coupons) (i : Fin (S.graph.legs c true).length)
    {t : ℝ} (ht : t ∈ Icc (-Q.collar) (1 / 4 + Q.collar)) :
    Q.tube ((S.graph.legs c true).get i).1 (axisPoint t) =
        Q.box c (stripMap Q.prof (S.graph.legs c true).length i (3 / 4) (axisPoint t)) ∧
      fderiv ℝ (Q.tube ((S.graph.legs c true).get i).1) (axisPoint t) (1, 0, 0) =
        fderiv ℝ (Q.box c) (stripMap Q.prof (S.graph.legs c true).length i (3 / 4) (axisPoint t))
          (1, 0, 0) := by
  have h0 := Q.collar_le
  exact ⟨Q.lower c i _ (axisPoint_mem ⟨ht.1, by linarith [ht.2, Q.collar_pos]⟩) ht.2,
    fderiv_tube_across ⟨ht.1, by linarith [ht.2, Q.collar_pos]⟩
      fun p hp he => Q.lower c i p hp (he ▸ ht.2)⟩

/-- Near the bottom of the box of a coupon an axis is vertical. -/
theorem tube_eq_bottom (c : Fin S.graph.coupons) (i : Fin (S.graph.legs c false).length)
    {t : ℝ} (ht : t ∈ Icc (3 / 4 - Q.collar) (1 + Q.collar)) :
    Q.tube ((S.graph.legs c false).get i).1 (axisPoint t) =
        Q.box c (stripMap Q.prof (S.graph.legs c false).length i (-(3 / 4)) (axisPoint t)) ∧
      fderiv ℝ (Q.tube ((S.graph.legs c false).get i).1) (axisPoint t) (1, 0, 0) =
        fderiv ℝ (Q.box c)
          (stripMap Q.prof (S.graph.legs c false).length i (-(3 / 4)) (axisPoint t)) (1, 0, 0) := by
  have h0 := Q.collar_le
  exact ⟨Q.upper c i _ (axisPoint_mem ⟨by linarith [ht.1, Q.collar_pos], ht.2⟩) ht.1,
    fderiv_tube_across ⟨by linarith [ht.1, Q.collar_pos], ht.2⟩
      fun p hp he => Q.upper c i p hp (he ▸ ht.1)⟩

/-- The second coordinate of a place of a right bracketed row stays in the unit interval. -/
theorem listPlace_app_mem : ∀ n i : ℕ, ∀ y ∈ Icc (0 : ℝ) 1,
    ((listPlace n i).app (1 / 2, y)).1 = 1 / 2 ∧
      ((listPlace n i).app (1 / 2, y)).2 ∈ Icc (0 : ℝ) 1
  | 0, _, y, hy => by simpa [listPlace] using hy
  | 1, _, y, hy => by simpa [listPlace] using hy
  | _ + 2, 0, y, hy => by
    simp only [listPlace, Block.app_comp, Block.app_one, Block.lHalf, Block.app_rect]
    exact ⟨by norm_num, by constructor <;> linarith [hy.1, hy.2]⟩
  | n + 2, i + 1, y, hy => by
    obtain ⟨h1, h2⟩ := listPlace_app_mem (n + 1) i y hy
    simp only [listPlace, Block.app_comp, Block.rHalf, Block.app_rect]
    exact ⟨by rw [h1]; norm_num, by constructor <;> linarith [h2.1, h2.2]⟩

/-- A strip at a height of the collared cube lies there. -/
theorem stripMap_mem_collaredCube (n i : ℕ) (d : ℝ) {t : ℝ}
    (ht : t + d ∈ Icc (-Q.collar) (1 + Q.collar)) :
    stripMap Q.prof n i d (axisPoint t) ∈ collaredCube Q.collar := by
  refine ⟨⟨by norm_num [stripMap, axisPoint], by norm_num [stripMap, axisPoint]⟩, ?_, ht⟩
  simp only [stripMap, axisPoint, Q.prof_eq (1 / 2) ⟨by norm_num, by norm_num⟩]
  exact (listPlace_app_mem n i _ ⟨by norm_num, by norm_num⟩).2

/-- The row of the legs of a base in the carried colours. -/
abbrev carriedRow (F : C ⥤ V) (S : Shape C) (c : Fin S.graph.coupons) (top : Bool) :
    FreeMonoidalCategory (V × Bool) :=
  listRow (((S.graph.legs c top).map (legLetter S top)).map (mapSigned F))

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- A free end of an axis lies at the point of its leg. -/
theorem isOuterEnd_axis {c : Fin S.graph.coupons} {top : Bool}
    (i : Fin (S.graph.legs c top).length) (j : Fin (ends (carriedRow F S c top)).length)
    (hij : (i : ℕ) = j) :
    IsOuterEnd (Q.box c) (fun s => Q.tube ((S.graph.legs c top).get i).1 (axisPoint (axisParam s)))
      (fun s => fderiv ℝ (Q.tube ((S.graph.legs c top).get i).1) (axisPoint (axisParam s))
        (1, 0, 0))
      (!top) top (1 / 2, rowY (carriedRow F S c top) j) (1, 0) := by
  obtain ⟨-, -, h3, h4⟩ := axisParam_spec
  have hlen : (((S.graph.legs c top).map (legLetter S top)).map (mapSigned F)).length =
      (S.graph.legs c top).length := by simp
  have hη := Q.collar_pos
  have hη' := Q.collar_le
  refine Filter.eventually_of_mem (Icc_mem_nhds (neg_neg_iff_pos.2 hη) hη) fun t ht => ?_
  have key : ∀ d u, stripMap Q.prof (S.graph.legs c top).length i d (axisPoint u) =
      (1 / 2, rowY (carriedRow F S c top) j, u + d) := fun d u => by
    have := stripMap_axisPoint (Q := Q)
      (((S.graph.legs c top).map (legLetter S top)).map (mapSigned F)) j d u
    rw [hlen] at this
    rwa [hij]
  cases top
  · have e : fromEnd (!false) t = 1 + t := by simp [fromEnd, level, outward]
    have hp : axisParam (1 + t) = 3 / 4 + t := by
      rw [h4 _ (by linarith [ht.1])]
      ring
    obtain ⟨g1, g2⟩ := tube_eq_bottom (Q := Q) c i (t := 3 / 4 + t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [key] at g1 g2
    simp only [e, hp, level, outward, Bool.false_eq_true, if_false]
    rw [show (0 : ℝ) - -1 * t = 3 / 4 + t + -(3 / 4) by ring]
    exact ⟨g1, g2⟩
  · have e : fromEnd (!true) t = -t := by simp [fromEnd, level, outward]
    have hp : axisParam (-t) = 1 / 4 - t := by
      rw [h3 _ (by linarith [ht.1])]
      ring
    obtain ⟨g1, g2⟩ := tube_eq_top (Q := Q) c i (t := 1 / 4 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [key] at g1 g2
    simp only [e, hp, level, outward, if_true]
    rw [show (1 : ℝ) - 1 * t = 1 / 4 - t + 3 / 4 by ring]
    exact ⟨g1, g2⟩

/-- A point of the boundary of a carried row comes from a leg, at which the axis ends. -/
theorem exists_axis_end {c : Fin S.graph.coupons} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ (boundary (carriedRow F S c top)).pts) :
    ∃ r, (axesShape F hS Q).graph.IsFree (r, !top) ∧
      (axesShape F hS Q).colouring.ribbon r = a.2.2.1 ∧
      a.2.2.2 = (axesShape F hS Q).graph.upward (r, !top) (!top) ∧
      IsOuterEnd (Q.box c) ((axesShape F hS Q).strand r) ((axesShape F hS Q).framing r) (!top)
        top a.1 a.2.1 := by
  obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 ha
  have hj : j.1 < (S.graph.legs c top).length := by
    simpa [ends_listRow] using j.2
  set i : Fin (S.graph.legs c top).length := ⟨j, hj⟩ with hi
  refine ⟨((S.graph.legs c top).get i).1, ⟨rfl, fun c' => c'.elim0⟩, ?_, ?_,
    isOuterEnd_axis i j rfl⟩
  all_goals
    have hL := legLetter_eq hS (r := ((S.graph.legs c top).get i).1)
      (e := ((S.graph.legs c top).get i).2) (List.get_mem _ i)
    have hE : rowEnd (carriedRow F S c top) j =
        mapSigned F (axisLetter hS ((S.graph.legs c top).get i).1) := by
      rw [rowEnd_listRow, ← hL]
      simp [hi]
    rw [hE]
  · rfl
  · change (axisLetter hS _).2 = _
    simp [RibbonGraphB.upward]
    cases top <;> cases (axisLetter hS _).2 <;> rfl

/-- The axes meet the boxes at their ends only. -/
theorem eq_level_of_axis_mem_box {r : Fin S.graph.ribbons} {c : Fin S.graph.coupons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : Q.tube r (axisPoint (axisParam s)) ∈ Q.box c '' Icc 0 1) :
    s = 0 ∨ s = 1 := by
  obtain ⟨p', hp', he⟩ := h
  obtain ⟨h1, h2⟩ := axisParam_mem hs
  have hη := Q.collar_pos
  have hη' := Q.collar_le
  obtain ⟨-, -, hp3⟩ := mem_Icc_space_iff.1 hp'
  have hinj := strictMono_of_deriv_pos axisParam_spec.2.1
  have hp : axisPoint (axisParam s) ∈ collaredCube Q.collar :=
    axisPoint_mem ⟨by linarith, by linarith⟩
  rcases Q.meet r c _ hp p' (Icc_subset_collaredCube hη.le hp') he.symm with
    ⟨e, i, hi, hle⟩ | ⟨e, i, hi, hle⟩
  · left
    have hle' : axisParam s ≤ 1 / 4 + Q.collar := hle
    have g := (tube_eq_top (Q := Q) c i (t := axisParam s) ⟨by linarith, hle'⟩).1
    rw [hi] at g
    have hmem : stripMap Q.prof (S.graph.legs c true).length i (3 / 4)
        (axisPoint (axisParam s)) ∈ collaredCube Q.collar :=
      stripMap_mem_collaredCube (Q := Q) _ _ _ (⟨by linarith, by linarith⟩)
    have := Q.injOn_box c hmem (Icc_subset_collaredCube hη.le hp') (g.symm.trans he.symm)
    have h3 : axisParam s + 3 / 4 ≤ 1 := by
      rw [← this] at hp3
      exact hp3.2
    exact le_antisymm (hinj.le_iff_le.1 (by rw [axisParam_spec.2.2.1 0 (by norm_num)]; linarith))
      hs.1
  · right
    have hle' : 3 / 4 - Q.collar ≤ axisParam s := hle
    have g := (tube_eq_bottom (Q := Q) c i (t := axisParam s) ⟨hle', by linarith⟩).1
    rw [hi] at g
    have hmem : stripMap Q.prof (S.graph.legs c false).length i (-(3 / 4))
        (axisPoint (axisParam s)) ∈ collaredCube Q.collar :=
      stripMap_mem_collaredCube (Q := Q) _ _ _ (⟨by linarith, by linarith⟩)
    have := Q.injOn_box c hmem (Icc_subset_collaredCube hη.le hp') (g.symm.trans he.symm)
    have h3 : 0 ≤ axisParam s + -(3 / 4) := by
      rw [← this] at hp3
      exact hp3.1
    exact le_antisymm hs.2
      (hinj.le_iff_le.1 (by rw [axisParam_spec.2.2.2 1 (by norm_num)]; linarith))

/-- **The axes are data outside the boxes at the coupons.** -/
theorem isOuter_axesShape :
    IsOuter Q.box (fun c => boundary (carriedRow F S c false))
      (fun c => boundary (carriedRow F S c true)) (axesShape F hS Q) where
  strand_contDiff _ := (Q.isBoxes_tube.contDiff _).comp
    (contDiff_const.prodMk (contDiff_const.prodMk axisParam_spec.1))
  framing_contDiff _ := contDiff_fderiv_comp_apply (Q.isBoxes_tube.contDiff _)
    (contDiff_const.prodMk (contDiff_const.prodMk axisParam_spec.1)) contDiff_const
  plaque_contDiff c := c.elim0
  framing_independent r s _ := by
    change LinearIndependent ℝ ![deriv (fun s => Q.tube r (axisPoint (axisParam s))) s, _]
    rw [deriv_axis]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    change a • fderiv ℝ (Q.tube r) _ _ + b • fderiv ℝ (Q.tube r) _ _ = 0 at hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have := Q.isBoxes_tube.injective_fderiv r _ (hab.trans (map_zero _).symm)
    simpa [(axisParam_spec.2.1 s).ne', and_comm] using this
  plaque_immersion c := c.elim0
  annular_periodic _ h := absurd h (by simp)
  strand_injective r r' s hs s' hs' h := by
    have hη := Q.collar_pos
    have hm : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → axisPoint (axisParam u) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      fun hu => by
        obtain ⟨h1, h2⟩ := axisParam_mem hu
        exact mem_Icc_space_iff.2 ⟨⟨by norm_num [axisPoint], by norm_num [axisPoint]⟩,
          ⟨by norm_num [axisPoint], by norm_num [axisPoint]⟩,
          ⟨by simp only [axisPoint]; linarith, by simp only [axisPoint]; linarith⟩⟩
    obtain ⟨hr, hp⟩ := Q.isBoxes_tube.eq_of_eq (hm hs) (hm hs') h
    exact ⟨hr, Or.inl ((strictMono_of_deriv_pos axisParam_spec.2.1).injective
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp))⟩
  plaque_injective c := c.elim0
  strand_plaque _ c := c.elim0
  legs_attached c := c.elim0
  free_end := by
    rintro ⟨r, e⟩ hb
    have main : ∀ {c top f}, (r, f) ∈ S.graph.legs c top → e = !top → ∃ j t, ∃ a ∈ (if t then
        boundary (carriedRow F S j true) else boundary (carriedRow F S j false)).pts,
        (axesShape F hS Q).colouring.ribbon r = a.2.2.1 ∧
          a.2.2.2 = (axesShape F hS Q).graph.upward (r, e) (!t) ∧
          IsOuterEnd (Q.box j) ((axesShape F hS Q).strand r) ((axesShape F hS Q).framing r) e t
            a.1 a.2.1 := by
      intro c top f hf he
      subst he
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hf
      have hj : i.1 < (ends (carriedRow F S c top)).length := by rw [ends_listRow]; simp
      have hpt := (mem_boundary_pts_iff (carriedRow F S c top)).2 ⟨⟨i, hj⟩, rfl⟩
      obtain ⟨r', hr', h1, h2, h3⟩ := exists_axis_end (hS := hS) (Q := Q) hpt
      have hrr : r' = r := by
        have h4 := h3.apply_level
        have h5 := (isOuterEnd_axis (F := F) (Q := Q) i ⟨i, hj⟩ rfl).apply_level
        have hl : axisParam (level (!top)) ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
          axisParam_mem (level_mem_Icc _)
        have hη := Q.collar_pos
        have hm : axisPoint (axisParam (level (!top))) ∈ collaredCube Q.collar :=
          axisPoint_mem ⟨by linarith [hl.1], by linarith [hl.2]⟩
        by_contra hne
        refine (Q.disjoint_tube (i := r') (j := ((S.graph.legs c top).get i).1) ?_).le_bot
          ⟨⟨_, hm, rfl⟩, ⟨_, hm, (h5.trans h4.symm)⟩⟩
        rw [hi]
        exact hne
      subst hrr
      refine ⟨c, top, _, ?_, h1, h2, h3⟩
      cases top <;> exact hpt
    obtain ⟨h1, h2⟩ := topEnd_spec hS r
    cases e
    exacts [main h1 rfl, main h2 rfl]
  boundary_covered j top a ha := by
    have ha' : a ∈ (boundary (carriedRow F S j top)).pts := by cases top <;> exact ha
    obtain ⟨r, hr, -, -, h⟩ := exists_axis_end (hS := hS) (Q := Q) ha'
    exact ⟨(r, !top), hr, h.apply_level⟩
  strand_box c r s hs h := by
    rcases eq_level_of_axis_mem_box hs h with rfl | rfl
    exacts [⟨false, ⟨rfl, fun c' => c'.elim0⟩, rfl⟩, ⟨true, ⟨rfl, fun c' => c'.elim0⟩, rfl⟩]
  plaque_box _ c := c.elim0

/-- **The coloured points of the axes** are those of the data in the middle halves of the tubes,
in the carried colours. -/
theorem fst_figure_axesShape
    (hstraight : ∀ r, IsStraightThrough (Q.tube r)
      (boundary (FreeMonoidalCategory.of (axisLetter hS r))) Q.collar (shapeFigure S)) :
    (shapeFigure (axesShape F hS Q)).1 = mapPoint F '' {z ∈ (shapeFigure S).1 |
      ∃ r, z.1 ∈ Q.tube r '' {p ∈ collaredCube Q.collar | p.2.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)}} := by
  have hη := Q.collar_pos
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, k, rfl⟩
    obtain ⟨h1, h2⟩ := axisParam_mem hs
    have hm : axisPoint (axisParam s) ∈ collaredCube Q.collar :=
      axisPoint_mem ⟨by linarith, by linarith⟩
    have hw := (hstraight r).line.symm.subset ⟨(axisPoint (axisParam s),
      (0, 0, a * deriv axisParam s * outward (axisLetter hS r).2),
      (b, 0, k * deriv axisParam s), (axisLetter hS r).1),
      ⟨⟨_, centre_mem_boundary_of _, a * deriv axisParam s,
        mul_pos ha (axisParam_spec.2.1 s), b, hb, rfl, rfl, rfl, rfl, rfl,
        by simp, by simp, rfl⟩, hm⟩, rfl⟩
    refine ⟨_, ⟨hw.1, r, _, ⟨hm, h1, h2⟩, rfl⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · change fderiv ℝ (Q.tube r) _ _ = (a * outward (axisLetter hS r).2) •
        deriv (fun s => Q.tube r (axisPoint (axisParam s))) s
      rw [deriv_axis, ← map_smul]
      congr 1
      simp
      ring
    · change fderiv ℝ (Q.tube r) _ _ = b • fderiv ℝ (Q.tube r) _ _ +
        k • deriv (fun s => Q.tube r (axisPoint (axisParam s))) s
      rw [deriv_axis, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
  · rintro ⟨z, ⟨hz, r, p, ⟨hp, hp3⟩, hpe⟩, rfl⟩
    obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (hstraight r).line.subset ⟨hz, p, hp, hpe⟩
    obtain rfl : p = w.1 := Q.injOn_tube r hp hwQ hpe
    obtain ⟨s, hs, hst⟩ := exists_axisParam_eq hp3
    obtain ⟨pt, hpt, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hw
    obtain rfl : pt = ((1 / 2, 1 / 2), (1, 0), (axisLetter hS r).1, (axisLetter hS r).2) := hpt
    have hd := axisParam_spec.2.1 s
    obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩ := w
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 hst
    subst e1 e2 e3 e4 e5 e6 e7 e8 hst
    refine ⟨r, s, hs, x / deriv axisParam s, div_pos hx hd, y, hy,
      n3 / deriv axisParam s, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · change fderiv ℝ (Q.tube r) (axisPoint (axisParam s)) _ =
        (x / deriv axisParam s * outward (axisLetter hS r).2) •
          deriv (fun s => Q.tube r (axisPoint (axisParam s))) s
      rw [deriv_axis, ← map_smul]
      congr 1
      simp
      field_simp
    · change fderiv ℝ (Q.tube r) (axisPoint (axisParam s)) _ =
        y • fderiv ℝ (Q.tube r) _ _ +
          (n3 / deriv axisParam s) • deriv (fun s => Q.tube r (axisPoint (axisParam s))) s
      rw [deriv_axis, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
      field_simp

end StandardForms.SkeinBaseChange

end
