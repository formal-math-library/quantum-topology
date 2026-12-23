/-
The surface of Seifert's algorithm over a layout, in the position of discs and bands.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.BandModel
import Canon.Lemmas.Knot.SeifertAlgorithm.Planar
import Canon.Lemmas.Knot.SeifertAlgorithm.Spread
import Canon.Lemmas.Knot.SeifertAlgorithm.Surface
import Canon.StandardForms.AlexanderBreadth

/-!
# Discs and bands over a layout

The surface of a layout of a knot diagram consists of cups below the plane and of half-twisted
bands above it, one for each window.  After the isotopy that spreads the smoothing away from the
strands it is in the position of discs and bands over the diagram.

## Main statements

* `StandardForms.AlexanderBreadth.exists_isDiscBandPosition_of_isLayout`: the position.
-/

noncomputable section

open Set Diagram Knot.SeifertAlgorithm
open scoped Manifold ContDiff

namespace StandardForms.AlexanderBreadth

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

/-- The part `|x|, |y| ≤ 3/4` of the window of the crossing `c` of a layout, in the coordinates of
the square `[-1, 1]²`. -/
def layoutBox (o : P.Orientation) (D : PlaneDiagram 1) (par : P.Dart → ℝ) (l : ℝ) (c : P.Crossing)
    (p : ℝ × ℝ) : E2 :=
  (layoutWindows o D par l).win c !₂[3 / 4 * p.1, 3 / 4 * p.2]

/-- The coordinates in the window of the points of the box. -/
theorem image_layoutBox (c : P.Crossing) (T : Set E2) :
    layoutBox o D par l c '' {p | !₂[3 / 4 * p.1, 3 / 4 * p.2] ∈ T} =
      (layoutWindows o D par l).win c '' T := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have e : (!₂[3 / 4 * (4 / 3 * q 0), 3 / 4 * (4 / 3 * q 1)] : E2) = q := by
      ext i
      fin_cases i
      · show 3 / 4 * (4 / 3 * q 0) = q 0
        ring
      · show 3 / 4 * (4 / 3 * q 1) = q 1
        ring
    refine ⟨(4 / 3 * q 0, 4 / 3 * q 1), ?_, ?_⟩
    · show !₂[3 / 4 * (4 / 3 * q 0), 3 / 4 * (4 / 3 * q 1)] ∈ T
      rwa [e]
    · show (layoutWindows o D par l).win c !₂[3 / 4 * (4 / 3 * q 0), 3 / 4 * (4 / 3 * q 1)] = _
      rw [e]

/-- The box is the square `|x|, |y| ≤ 3/4` of the window. -/
theorem image_layoutBox_square (c : P.Crossing) :
    layoutBox o D par l c '' PlaneDiagram.square =
      (layoutWindows o D par l).win c '' {p | |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4} := by
  rw [← image_layoutBox]
  congr 1
  ext p
  have key : ∀ x : ℝ, x ∈ Icc (-1) 1 ↔ |3 / 4 * x| ≤ 3 / 4 := fun x => by
    rw [mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact and_congr (key p.1) (key p.2)

/-- The over strand runs upwards along the diagonal of the box. -/
theorem apply_over_eq_layoutBox (h : IsLayout o D par step l) (c : P.Crossing) {y : ℝ}
    (hy : |y| ≤ 1) :
    D 0 (par (overOut o c) + 3 / 4 * l * y) = layoutBox o D par l c (y, y) := by
  have hl := h.l_pos
  have hle : |3 / 4 * l * y| ≤ l := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hdiv : 3 / 4 * l * y / l = 3 / 4 * y := by field_simp
  rw [h.apply_add_of_isOver (isOver_overOut o c) hle, overOut_fst, hdiv, layoutBox]

/-- The under strand runs upwards along the other diagonal of the box. -/
theorem apply_under_eq_layoutBox (h : IsLayout o D par step l) (c : P.Crossing) {y : ℝ}
    (hy : |y| ≤ 1) :
    D 0 (par (underOut o c) + 3 / 4 * l * y) = layoutBox o D par l c (-y, y) := by
  have hl := h.l_pos
  have hle : |3 / 4 * l * y| ≤ l := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hdiv : 3 / 4 * l * y / l = 3 / 4 * y := by field_simp
  rw [h.apply_add_of_not_isOver (isOver_underOut o c) hle, underOut_fst, hdiv, layoutBox, mul_neg]

/-- A point of the curve in the window square of a crossing lies on one of the diagonals. -/
theorem abs_eq_of_mem_range (h : IsLayout o D par step l) {c : P.Crossing} {p : E2}
    (hp : p ∈ square) (hD : (layoutWindows o D par l).win c p ∈ range (D 0)) : |p 0| = |p 1| := by
  obtain ⟨θ, hθ⟩ := hD
  obtain ⟨d, rfl, ϑ, k, hϑ, rfl⟩ := h.exists_of_mem_square c θ (hθ ▸ mem_image_of_mem _ hp)
  rw [(D.periodic 0).int_mul k] at hθ
  cases hd : P.isOver d
  · rw [h.apply_add_of_not_isOver hd hϑ] at hθ
    rw [← (layoutWindows o D par l).win_injective d.1 hθ]
    exact abs_neg _
  · rw [h.apply_add_of_isOver hd hϑ] at hθ
    rw [← (layoutWindows o D par l).win_injective d.1 hθ]
    rfl

/-- **The boxes of a layout are windows of the diagram**, also for the smoothing after the
spreading. -/
theorem isWindow_layoutBox (h : IsLayout o D par step l) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (c : P.Crossing) :
    IsWindow D ((layoutWindows o D par l).center c) (layoutBox o D par l c)
      fun y => 4 / 3 * spreadRho δ (3 / 4 * y) := by
  have hl := h.l_pos
  have hmono : ∀ a : ℝ, StrictMono fun y => a + 3 / 4 * l * y := fun a x y hxy =>
    add_lt_add_right (mul_lt_mul_of_pos_left hxy (by positivity)) a
  have hcont : ∀ a : ℝ, Continuous fun y => a + 3 / 4 * l * y := fun a => by fun_prop
  have hsq : ∀ {p : ℝ × ℝ}, p ∈ PlaneDiagram.square →
      (!₂[3 / 4 * p.1, 3 / 4 * p.2] : E2) ∈ square := fun {p} hp => by
    have h1 := abs_le.2 hp.1
    have h2 := abs_le.2 hp.2
    constructor
    · show |3 / 4 * p.1| ≤ 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    · show |3 / 4 * p.2| ≤ 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
  refine ⟨?_, fun p _ q _ hpq => ?_, ?_, ?_,
    ⟨0, 0, _, _, (hmono (par (overOut o c))).strictMonoOn _,
      (hmono (par (underOut o c))).strictMonoOn _, (hcont _).continuousOn, (hcont _).continuousOn,
      fun y hy => ⟨apply_over_eq_layoutBox h c (abs_le.2 hy),
        apply_under_eq_layoutBox h c (abs_le.2 hy)⟩⟩,
    (continuous_const.mul ((continuous_spreadRho δ).comp
      (continuous_const.mul continuous_id))).continuousOn, ?_, ?_, fun y hy => ?_⟩
  · have : Continuous (layoutBox o D par l c) := by
      unfold layoutBox SeifertPicture.win
      fun_prop
    exact this.continuousOn
  · have h1 := (layoutWindows o D par l).win_injective c hpq
    have h2 : 3 / 4 * p.1 = 3 / 4 * q.1 := congrArg (fun v : E2 => v 0) h1
    have h3 : 3 / 4 * p.2 = 3 / 4 * q.2 := congrArg (fun v : E2 => v 1) h1
    exact Prod.ext (by linarith) (by linarith)
  · have h0 : (!₂[3 / 4 * (0 : ℝ), 3 / 4 * (0 : ℝ)] : E2) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [layoutBox, h0, SeifertPicture.win, map_zero, add_zero]
  · ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h1 : |3 / 4 * p.1| = |3 / 4 * p.2| := abs_eq_of_mem_range h (hsq hp) hi
      rw [abs_mul, abs_mul] at h1
      exact mem_image_of_mem _ ⟨hp, mul_left_cancel₀ (by norm_num) h1⟩
    · rintro ⟨p, ⟨hp, hpp⟩, rfl⟩
      refine ⟨mem_iUnion.2 ⟨0, ?_⟩, mem_image_of_mem _ hp⟩
      have hy : |p.2| ≤ 1 := abs_le.2 hp.2
      rcases abs_eq_abs.1 hpp with h1 | h1
      · exact ⟨_, (apply_over_eq_layoutBox h c hy).trans (congrArg _ (Prod.ext h1.symm rfl))⟩
      · exact ⟨_, (apply_under_eq_layoutBox h c hy).trans (congrArg _ (Prod.ext h1.symm rfl))⟩
  · show 4 / 3 * spreadRho δ (3 / 4 * -1) = 1
    rw [spreadRho_eq (by rw [abs_mul, abs_neg, abs_one]; norm_num)]
    norm_num
  · show 4 / 3 * spreadRho δ (3 / 4 * 1) = 1
    rw [spreadRho_eq (by rw [mul_one]; norm_num)]
    norm_num
  · have hy' : |3 / 4 * y| < 3 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith [abs_lt.2 hy]
    have h1 := abs_lt_spreadRho hδ hy'
    have h2 := spreadRho_le hδ.le hδ' hy'.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h1
    constructor
    · show |y| < 4 / 3 * spreadRho δ (3 / 4 * y)
      linarith
    · show 4 / 3 * spreadRho δ (3 / 4 * y) ≤ 1
      linarith

/-! ### The smoothed diagram -/

/-- Off the middle parts of the windows the Seifert circles are not moved. -/
theorem apply_of_notMem_zone {Φ : E3 → E3} {δ : ℝ}
    (hs : (layoutWindows o D par l).IsSpread Φ δ) {x : E3}
    (hx : vertProj x ∉ ⋃ c, (layoutWindows o D par l).win c '' zone) : Φ x = x :=
  hs.apply_of_notMem fun c ⟨p, hp, hpx⟩ =>
    hx (mem_iUnion.2 ⟨c, p, ⟨hp.1.le.trans (by norm_num), hp.2⟩, hpx⟩)

/-- **The Seifert circles after the spreading** are the diagram outside the boxes and the arcs of
the smoothings in the boxes. -/
theorem image_circles_eq (h : IsLayout o D par step l) {Φ : E3 → E3} {δ : ℝ}
    (hs : (layoutWindows o D par l).IsSpread Φ δ) :
    Φ '' {q | q 2 = 0 ∧ vertProj q ∈ ⋃ j, (layoutPicture o D par step l bandModel).circle j} =
      (fun q => PlaneDiagram.lift q 0) ''
        (((⋃ i, range (D i)) \ ⋃ c, layoutBox o D par l c '' PlaneDiagram.square) ∪
          ⋃ c, smoothingArcs (layoutBox o D par l c) fun y => 4 / 3 * spreadRho δ (3 / 4 * y)) := by
  have hcancel : ∀ y : ℝ, 3 / 4 * (4 / 3 * y) = y := fun y => by ring
  have hy1 : ∀ {y : ℝ}, |y| ≤ 3 / 4 → 4 / 3 * y ∈ Icc (-1 : ℝ) 1 := fun {y} hy => by
    rw [abs_le] at hy
    constructor <;> linarith
  have hy2 : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → |3 / 4 * y| ≤ 3 / 4 := fun {y} hy => by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  -- the arcs of the smoothing, in the coordinates of the window
  have hright : ∀ c {y : ℝ}, |y| ≤ 3 / 4 →
      (layoutWindows o D par l).win c !₂[spreadRho δ y, y] ∈
        smoothingArcs (layoutBox o D par l c) fun y => 4 / 3 * spreadRho δ (3 / 4 * y) :=
    fun c y hy => Or.inl ⟨4 / 3 * y, hy1 hy, by simp only [layoutBox, hcancel]⟩
  have hleft : ∀ c {y : ℝ}, |y| ≤ 3 / 4 →
      (layoutWindows o D par l).win c !₂[-spreadRho δ y, y] ∈
        smoothingArcs (layoutBox o D par l c) fun y => 4 / 3 * spreadRho δ (3 / 4 * y) :=
    fun c y hy => Or.inr ⟨4 / 3 * y, hy1 hy, by simp only [layoutBox, hcancel, mul_neg]⟩
  rw [h.iUnion_circle bandModel]
  apply subset_antisymm
  · rintro _ ⟨q, ⟨hq0, ⟨hqD, hqz⟩ | hq⟩, rfl⟩
    · rw [apply_of_notMem_zone hs hqz]
      refine ⟨vertProj q, ?_, by rw [← hq0]; exact lift_vertProj q⟩
      by_cases hbox : vertProj q ∈ ⋃ c, layoutBox o D par l c '' PlaneDiagram.square
      · refine Or.inr ?_
        obtain ⟨c, hc⟩ := mem_iUnion.1 hbox
        rw [image_layoutBox_square] at hc
        obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ := hc
        have hbs : b ∈ square := ⟨hb0.trans (by norm_num), hb1.trans (by norm_num)⟩
        have habs : |b 0| = |b 1| := abs_eq_of_mem_range h hbs (hb ▸ hqD)
        have h34 : |b 1| = 3 / 4 := le_antisymm hb1 (not_lt.1 fun hlt =>
          hqz (mem_iUnion.2 ⟨c, b, ⟨hbs.1, hlt⟩, hb⟩))
        refine mem_iUnion.2 ⟨c, ?_⟩
        rw [← hb]
        rcases abs_choice (b 0) with h0 | h0
        · have e : b = !₂[spreadRho δ (b 1), b 1] := by
            ext i
            fin_cases i
            · show b 0 = spreadRho δ (b 1)
              rw [spreadRho_eq h34, ← h34, ← habs, h0]
            · rfl
          rw [e]
          exact hright c hb1
        · have e : b = !₂[-spreadRho δ (b 1), b 1] := by
            ext i
            fin_cases i
            · show b 0 = -spreadRho δ (b 1)
              rw [spreadRho_eq h34, ← h34, ← habs, h0, neg_neg]
            · rfl
          rw [e]
          exact hleft c hb1
      · exact Or.inl ⟨mem_iUnion.2 ⟨0, hqD⟩, hbox⟩
    · obtain ⟨c, b, ⟨hb, hb1⟩, hbq⟩ := mem_iUnion.1 hq
      have hb0 : |b 0| = bandRho (b 1) := hb
      have hqb : q = lift ((layoutWindows o D par l).win c b) 0 := by
        rw [hbq, ← hq0, lift_vertProj]
      rcases abs_choice (b 0) with h0 | h0
      · have e : b = !₂[bandRho (b 1), b 1] := by
          ext i
          fin_cases i
          · show b 0 = bandRho (b 1)
            rw [← hb0, h0]
          · rfl
        refine ⟨_, Or.inr (mem_iUnion.2 ⟨c, hright c hb1⟩), ?_⟩
        rw [hqb, e]
        exact (hs.apply_right c hb1).symm
      · have e : b = !₂[-bandRho (b 1), b 1] := by
          ext i
          fin_cases i
          · show b 0 = -bandRho (b 1)
            rw [← hb0, h0, neg_neg]
          · rfl
        refine ⟨_, Or.inr (mem_iUnion.2 ⟨c, hleft c hb1⟩), ?_⟩
        rw [hqb, e]
        exact (hs.apply_left c hb1).symm
  · rintro _ ⟨p, ⟨hp, hbox⟩ | hp, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hz : p ∉ ⋃ c, (layoutWindows o D par l).win c '' zone := by
        intro hmem
        obtain ⟨c, b, ⟨hb0, hb1⟩, rfl⟩ := mem_iUnion.1 hmem
        refine hbox (mem_iUnion.2 ⟨c, ?_⟩)
        rw [image_layoutBox_square]
        refine mem_image_of_mem _ ⟨?_, hb1.le⟩
        rw [abs_eq_of_mem_range h ⟨hb0, hb1.le.trans (by norm_num)⟩ hi]
        exact hb1.le
      exact ⟨lift p 0, ⟨rfl, by rw [vertProj_lift]; exact Or.inl ⟨hi, hz⟩⟩,
        apply_of_notMem_zone hs (by rwa [vertProj_lift])⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      have harc : ∀ {b : E2}, |b 0| = bandRho (b 1) → |b 1| ≤ 3 / 4 →
          lift ((layoutWindows o D par l).win c b) 0 ∈
            {q : E3 | q 2 = 0 ∧ vertProj q ∈
              (range (D 0) \ ⋃ c, (layoutWindows o D par l).win c '' zone) ∪
                ⋃ c, (layoutWindows o D par l).win c ''
                  (arcs bandModel.ρ ∩ {p | |p 1| ≤ 3 / 4})} := fun {b} h0 h1 =>
        ⟨rfl, by rw [vertProj_lift]; exact Or.inr (mem_iUnion.2 ⟨c, b, ⟨h0, h1⟩, rfl⟩)⟩
      rcases hc with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · refine ⟨_, harc (b := !₂[bandRho (3 / 4 * y), 3 / 4 * y])
          (abs_of_pos (bandRho_pos _)) (hy2 hy), ?_⟩
        rw [hs.apply_right c (hy2 hy)]
        simp only [layoutBox, hcancel]
        rfl
      · refine ⟨_, harc (b := !₂[-bandRho (3 / 4 * y), 3 / 4 * y])
          ((abs_neg _).trans (abs_of_pos (bandRho_pos _))) (hy2 hy), ?_⟩
        rw [hs.apply_left c (hy2 hy)]
        simp only [layoutBox, hcancel, mul_neg]
        rfl

/-! ### The bands -/

/-- The knot over a box consists of the two strands of the model. -/
theorem edge_inter_layoutBox (h : IsLayout o D par step l) (c : P.Crossing) :
    (layoutPicture o D par step l bandModel).edge bandModel ∩
        vertProj ⁻¹' (layoutBox o D par l c '' PlaneDiagram.square) =
      (layoutWindows o D par l).win3 c '' strands bandOver bandUnder := by
  rw [image_layoutBox_square]
  have hedge : (layoutPicture o D par step l bandModel).edge bandModel =
      {q | q 2 = 0 ∧ vertProj q ∈ range (D 0) \ ⋃ c, (layoutWindows o D par l).win c '' zone} ∪
        ⋃ c, (layoutWindows o D par l).win3 c '' strands bandOver bandUnder := by
    rw [← h.iUnion_circle_diff bandModel]
    rfl
  have hstr : ∀ {q : E3}, q ∈ strands bandOver bandUnder →
      vertProj q ∈ {p : E2 | |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4} := by
    rintro q ⟨y, hy, rfl | rfl⟩
    · exact ⟨hy, hy⟩
    · exact ⟨(abs_neg y).trans_le hy, hy⟩
  have hbs : {p : E2 | |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4} ⊆ square := fun p hp =>
    ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  rw [hedge]
  apply subset_antisymm
  · rintro q ⟨⟨hq0, hqD, hqz⟩ | hq, b, hb, hbq⟩
    · have habs : |b 0| = |b 1| := abs_eq_of_mem_range h (hbs hb) (hbq ▸ hqD)
      have h34 : 3 / 4 ≤ |b 1| := not_lt.1 fun hlt =>
        hqz (mem_iUnion.2 ⟨c, b, ⟨(hbs hb).1, hlt⟩, hbq⟩)
      have hqb : q = (layoutWindows o D par l).win3 c (lift b 0) := by
        rw [(layoutWindows o D par l).win3_lift, hbq, ← hq0, lift_vertProj]
      rw [hqb]
      refine mem_image_of_mem _ ⟨b 1, hb.2, ?_⟩
      rcases abs_eq_abs.1 habs with h0 | h0
      · exact Or.inl (eq_of_apply h0 rfl (bandOver_eq_zero h34).symm)
      · exact Or.inr (eq_of_apply h0 rfl (bandUnder_eq_zero h34).symm)
    · obtain ⟨c', q', hq', rfl⟩ := mem_iUnion.1 hq
      by_cases hc : c' = c
      · subst hc
        exact mem_image_of_mem _ hq'
      · rw [(layoutWindows o D par l).vertProj_win3] at hbq
        exact absurd (mem_image_of_mem _ (hbs hb)) (disjoint_left.1 (h.win_disjoint hc)
          (hbq ▸ mem_image_of_mem _ (hbs (hstr hq'))))
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩), ?_⟩
    rw [mem_preimage, (layoutWindows o D par l).vertProj_win3]
    exact mem_image_of_mem _ (hstr hq)

/-- The band in the window of the crossing `c` after the spreading, with parameters in the square
`[-1, 1]²`. -/
def layoutBand (o : P.Orientation) (D : PlaneDiagram 1) (par : P.Dart → ℝ) (l : ℝ) (Φ : E3 → E3)
    (c : P.Crossing) (p : ℝ × ℝ) : E3 :=
  Φ ((layoutWindows o D par l).win3 c (bandMap (3 / 4 * p.2, p.1)))

/-- The parameters of the band at the points of the square `[-1, 1]²`. -/
theorem mem_bandRect {p : ℝ × ℝ} (hp : p ∈ PlaneDiagram.square) :
    (3 / 4 * p.2, p.1) ∈ bandRect :=
  ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, hp.1⟩

/-- **The bands after the spreading** lie over their boxes, on or above the plane; they meet the
plane in two opposite sides only, the arcs of the smoothing. -/
theorem layoutBand_spec {Φ : E3 → E3} {δ : ℝ} (hs : (layoutWindows o D par l).IsSpread Φ δ)
    (c : P.Crossing) :
    (∀ p ∈ PlaneDiagram.square,
      vertProj (layoutBand o D par l Φ c p) ∈ layoutBox o D par l c '' PlaneDiagram.square ∧
        0 ≤ layoutBand o D par l Φ c p 2 ∧ (layoutBand o D par l Φ c p 2 = 0 → |p.2| = 1)) ∧
      layoutBand o D par l Φ c '' (Icc (-1) 1 ×ˢ {1}) =
        (fun y => PlaneDiagram.lift
          (layoutBox o D par l c (4 / 3 * spreadRho δ (3 / 4 * y), y)) 0) '' Icc (-1) 1 ∧
      layoutBand o D par l Φ c '' (Icc (-1) 1 ×ˢ {-1}) =
        (fun y => PlaneDiagram.lift
          (layoutBox o D par l c (-(4 / 3 * spreadRho δ (3 / 4 * y)), y)) 0) '' Icc (-1) 1 ∧
      layoutBand o D par l Φ c '' PlaneDiagram.square =
        Φ '' ((layoutWindows o D par l).win3 c '' band) ∧
      layoutBand o D par l Φ c '' ({-1, 1} ×ˢ Icc (-1) 1) =
        (layoutWindows o D par l).win3 c '' strands bandOver bandUnder := by
  have hright : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → layoutBand o D par l Φ c (t, 1) =
      PlaneDiagram.lift (layoutBox o D par l c (4 / 3 * spreadRho δ (3 / 4 * t), t)) 0 := by
    intro t ht
    have e : bandMap (3 / 4 * 1, t) = lift !₂[bandRho (3 / 4 * t), 3 / 4 * t] 0 := by
      rw [mul_one, bandMap_right, mul_comm t]
      rfl
    have ht' : |3 / 4 * t| ≤ 3 / 4 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show Φ ((layoutWindows o D par l).win3 c (bandMap (3 / 4 * 1, t))) = _
    rw [e, (layoutWindows o D par l).win3_lift, hs.apply_right c ht', layoutBox,
      show 3 / 4 * (4 / 3 * spreadRho δ (3 / 4 * t)) = spreadRho δ (3 / 4 * t) by ring]
    rfl
  have hleft : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → layoutBand o D par l Φ c (-t, -1) =
      PlaneDiagram.lift (layoutBox o D par l c (-(4 / 3 * spreadRho δ (3 / 4 * t)), t)) 0 := by
    intro t ht
    have e : bandMap (3 / 4 * -1, -t) = lift !₂[-bandRho (3 / 4 * t), 3 / 4 * t] 0 := by
      rw [mul_neg, mul_one, bandMap_left, neg_mul, neg_neg, bandRho_neg, mul_comm t]
      rfl
    have ht' : |3 / 4 * t| ≤ 3 / 4 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show Φ ((layoutWindows o D par l).win3 c (bandMap (3 / 4 * -1, -t))) = _
    rw [e, (layoutWindows o D par l).win3_lift, hs.apply_left c ht', layoutBox,
      show 3 / 4 * -(4 / 3 * spreadRho δ (3 / 4 * t)) = -spreadRho δ (3 / 4 * t) by ring]
    rfl
  refine ⟨fun p hp => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h0, h2, -⟩ := subset_band (mem_image_of_mem bandMap (mem_bandRect hp))
    have h0' := h0.trans (bandRho_le h1)
    have hz : layoutBand o D par l Φ c p 2 = bandMap (3 / 4 * p.2, p.1) 2 := hs.apply_two _
    refine ⟨?_, hz ▸ h2, fun h3 => ?_⟩
    · rw [image_layoutBox_square, layoutBand, hs.apply_win3 c _
        ⟨h0'.trans (by norm_num), h1.trans (by norm_num)⟩,
        (layoutWindows o D par l).vertProj_win3]
      exact mem_image_of_mem _ ⟨abs_mul_spread_le h0' hs.pos.le hs.le, h1⟩
    · rw [hz] at h3
      have h4 := bandUnder_le_bandMap_apply_two (mem_bandRect hp)
      have h5 : 3 / 4 ≤ |3 / 4 * p.2| :=
        not_lt.1 fun hlt => (bandUnder_pos hlt).not_ge (h4.trans h3.le)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h5
      exact le_antisymm (abs_le.2 hp.2) (by linarith)
  · ext x
    constructor
    · rintro ⟨⟨t, _⟩, ⟨ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (hright ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t, 1), ⟨ht, rfl⟩, hright ht⟩
  · ext x
    constructor
    · rintro ⟨⟨t, _⟩, ⟨ht, rfl⟩, rfl⟩
      have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
      exact ⟨-t, ht', (hleft ht').symm.trans (by rw [neg_neg])⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(-t, -1), ⟨⟨neg_le_neg ht.2, neg_le.2 ht.1⟩, rfl⟩, hleft ht⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_bandRect hp)))
    · rintro ⟨_, ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(w.2, 4 / 3 * w.1), ⟨hw2, by linarith [hw1.1], by linarith [hw1.2]⟩, ?_⟩
      rw [layoutBand, show ((3 / 4 * (4 / 3 * w.1), w.2) : ℝ × ℝ) = w from
        Prod.ext (by ring) rfl]
  · rw [← image_bandSides]
    have hside : ∀ {p : ℝ × ℝ}, p ∈ ({-1, 1} ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) →
        (3 / 4 * p.2, p.1) ∈ bandSides := fun {p} hp =>
      ⟨mem_bandRect ⟨by rcases hp.1 with h | h <;> rw [h] <;> norm_num, hp.2⟩, hp.1.symm⟩
    have hfix : ∀ {w}, w ∈ bandSides → Φ ((layoutWindows o D par l).win3 c (bandMap w)) =
        (layoutWindows o D par l).win3 c (bandMap w) := fun {w} hw =>
      hs.apply_of_mem_strands c (image_bandSides ▸ mem_image_of_mem _ hw)
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, mem_image_of_mem _ (hside hp), (hfix (hside hp)).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(w.2, 4 / 3 * w.1),
        ⟨hw.2.symm, by linarith [hw.1.1.1], by linarith [hw.1.1.2]⟩, ?_⟩
      rw [layoutBand, show ((3 / 4 * (4 / 3 * w.1), w.2) : ℝ × ℝ) = w from
        Prod.ext (by ring) rfl, hfix hw]

/-! ### The position -/

/-- **The surface over a layout is in the position of discs and bands** after an ambient isotopy
which fixes the knot: the discs lie below the plane and the bands above it. -/
theorem exists_isDiscBandPosition_of_isLayout (h : IsLayout o D par step l)
    {L : Knot.Link (𝓡 3) E3 1}
    (hL : L.carrier = (layoutPicture o D par step l bandModel).edge bandModel)
    {cup : P.Circle (P.seifertResolution o) → Set E3}
    (hcup : IsCupSystem (layoutPicture o D par step l bandModel).circle cup) :
    ∃ Φ : E3 → E3, Knot.SmoothAmbientIsotopic (𝓡 3) id Φ ∧ (∀ x ∈ L.carrier, Φ x = x) ∧
      IsDiscBandPosition P o D L
        (Φ '' (layoutPicture o D par step l bandModel).surface bandModel cup) := by
  obtain ⟨Φ, δ, hΦ, hs⟩ := (layoutWindows o D par l).exists_isSpread h.win_disjoint
  obtain ⟨hinj, hcont⟩ : Function.Injective Φ ∧ Continuous Φ := by
    obtain ⟨ψ, -, -, rfl⟩ := hΦ.exists_family
    exact ⟨(ψ 1).injective, (ψ 1).continuous⟩
  refine ⟨Φ, hΦ, fun x hx => ?_, ?_⟩
  · rw [hL] at hx
    rcases hx with ⟨-, -, hz⟩ | hx
    · exact apply_of_notMem_zone hs hz
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact hs.apply_of_mem_strands c hq
  choose e he_inj he_range he_zero using hcup.exists_disc
  -- the crossings of the code and of the plane diagram
  let E : P.Crossing ≃ D.crossings :=
    (Equiv.Set.univ _).symm.trans h.isMarking.bijOn.equiv
  have hE : ∀ x : D.crossings, (x : E2) = (layoutWindows o D par l).center (E.symm x) := fun x => by
    conv_lhs => rw [← E.apply_symm_apply x]
    exact h.apply_par (E.symm x, 0)
  have hunion : ∀ {X : Type} (f : P.Crossing → Set X),
      (⋃ x : D.crossings, f (E.symm x)) = ⋃ c, f c := fun f => E.symm.surjective.iUnion_comp f
  have hwin : ∀ c, Function.Injective ((layoutWindows o D par l).win3 c) ∧
      Continuous ((layoutWindows o D par l).win3 c) := fun c => by
    obtain ⟨θ, hθ⟩ := (layoutWindows o D par l).exists_diffeomorph_win3 c
    rw [← funext hθ]
    exact ⟨θ.injective, θ.continuous⟩
  refine ⟨-1, fun x => layoutBox o D par l (E.symm x), fun _ y => 4 / 3 * spreadRho δ (3 / 4 * y),
    fun k z => Φ (e k z), fun x => layoutBand o D par l Φ (E.symm x), Or.inr rfl,
    fun x => hE x ▸ isWindow_layoutBox h hs.pos hs.le (E.symm x), fun x y hxy => ?_,
    fun p hp hout => ?_, fun k => ?_, fun k k' hk => ?_, fun k z => ⟨?_, ?_⟩, ?_, fun x => ?_, ?_⟩
  · have hbox : ∀ c, layoutBox o D par l c '' PlaneDiagram.square ⊆
        (layoutWindows o D par l).win c '' square := fun c => by
      rw [image_layoutBox_square]
      exact image_mono fun p hp => ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
    exact (h.win_disjoint (E.symm.injective.ne hxy)).mono (hbox _) (hbox _)
  · rw [hL] at hp
    rcases hp with ⟨hp0, -⟩ | hp
    · exact hp0
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      have hc' : p ∈ (layoutWindows o D par l).win3 c '' strands bandOver bandUnder := hc
      rw [← edge_inter_layoutBox h c] at hc'
      exact absurd hc'.2 (by simpa using hout (E c))
  · exact ((hcont.comp (e k).continuous).isClosedEmbedding (hinj.comp (he_inj k))).isEmbedding
  · show Disjoint (range (Φ ∘ e k)) (range (Φ ∘ e k'))
    rw [range_comp, range_comp, he_range, he_range]
    exact (disjoint_image_iff hinj).2 (hcup.disjoint hk)
  · have := hcup.le k (e k z) (he_range k ▸ mem_range_self z)
    rw [hs.apply_two]
    linarith
  · rw [hs.apply_two]
    exact he_zero k z
  · rw [hunion fun c => layoutBox o D par l c '' PlaneDiagram.square,
      hunion fun c => smoothingArcs (layoutBox o D par l c) fun y =>
        4 / 3 * spreadRho δ (3 / 4 * y), ← image_circles_eq h hs]
    ext x
    constructor
    · intro hx
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
      have hz0 : e k z 2 = 0 := (he_zero k z).2 hz
      exact mem_image_of_mem _ ⟨hz0, mem_iUnion.2
        ⟨k, (hcup.rim k _ hz0).1 (he_range k ▸ mem_range_self z)⟩⟩
    · rintro ⟨q, ⟨hq0, hq⟩, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      obtain ⟨z, rfl⟩ : q ∈ range (e k) := he_range k ▸ (hcup.rim k q hq0).2 hk
      exact mem_iUnion.2 ⟨k, z, (he_zero k z).1 hq0, rfl⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := layoutBand_spec hs (E.symm x)
    refine ⟨?_, ?_, fun p hp => ⟨(h1 p hp).1, by linarith [(h1 p hp).2.1], (h1 p hp).2.2⟩, h2, h3,
      ?_⟩
    · exact (hcont.comp ((hwin (E.symm x)).2.comp (contDiff_bandMap.continuous.comp
        ((continuous_const.mul continuous_snd).prodMk continuous_fst)))).continuousOn
    · intro p hp q hq hpq
      have hpq' := injOn_bandMap (mem_bandRect hp) (mem_bandRect hq)
        ((hwin (E.symm x)).1 (hinj hpq))
      have h6 : 3 / 4 * p.2 = 3 / 4 * q.2 := congrArg Prod.fst hpq'
      exact Prod.ext (congrArg Prod.snd hpq') (by linarith)
    · rw [h5, hL, edge_inter_layoutBox h]
  · rw [SeifertPicture.surface, image_union, image_iUnion, image_iUnion]
    congr 1
    · refine iUnion_congr fun k => ?_
      rw [← he_range]
      exact (range_comp Φ (e k)).symm
    · rw [hunion fun c => layoutBand o D par l Φ c '' PlaneDiagram.square]
      exact iUnion_congr fun c => (layoutBand_spec hs c).2.2.2.1.symm

end StandardForms.AlexanderBreadth
