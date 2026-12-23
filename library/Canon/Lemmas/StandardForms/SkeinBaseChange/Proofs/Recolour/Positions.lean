/-
The places of the coloured points of data in the boxes and tubes of a system of tubes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cutting
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Axes
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Expressions

/-!
# Positions in a system of tubes

Near the faces of a box of a coupon the data lie on the axes of tubes, and near its faces a tube
lies in boxes of coupons. So the parts of the data in given heights of boxes and tubes cover one
another.

## Main definitions

* `StandardForms.SkeinBaseChange.boxPart`, `tubePart`: the coloured points of the data in given
  heights of the boxes, of the tubes.

## Main results

* `StandardForms.SkeinBaseChange.left_parts_eq`, `right_parts_eq`, `parts_eq_univ`: the three
  coverings used in changing colours.
* `StandardForms.SkeinBaseChange.image_standard_eq`, `image_column_eq`: these parts as images of
  the standard drawing and of vertical lines.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Shape C}
  {N : Set (ℝ × ℝ × ℝ)} {hS : IsCoherent S} {Q : TubeSystem S N}

/-- The coloured points of the data in the heights `J` of the box of a coupon. -/
def boxPart (Q : TubeSystem S N) (c : Fin S.graph.coupons) (J : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z ∈ (shapeFigure S).1 | z.1 ∈ Q.box c '' {p ∈ collaredCube Q.collar | p.2.2 ∈ J}}

/-- The coloured points of the data in the heights `J` of the tube of a ribbon. -/
def tubePart (Q : TubeSystem S N) (r : Fin S.graph.ribbons) (J : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z ∈ (shapeFigure S).1 | z.1 ∈ Q.tube r '' {p ∈ collaredCube Q.collar | p.2.2 ∈ J}}

/-- Inside the tube of a ribbon the data run straight over the letter of the ribbon. -/
theorem straight_axisLetter (hS : IsCoherent S) (Q : TubeSystem S N) (r : Fin S.graph.ribbons) :
    IsStraightThrough (Q.tube r) (boundary (FreeMonoidalCategory.of (axisLetter hS r))) Q.collar
      (shapeFigure S) :=
  Q.straight r _ _ (topEnd_spec hS r).1

/-- The data meet a tube on its axis only. -/
theorem eq_axisPoint_of_tube {r : Fin S.graph.ribbons}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hS : IsCoherent S)
    (hz : z ∈ (shapeFigure S).1) {p : ℝ × ℝ × ℝ} (hp : p ∈ collaredCube Q.collar)
    (he : Q.tube r p = z.1) : p = axisPoint p.2.2 := by
  obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ :=
    (straight_axisLetter hS Q r).line.subset ⟨hz, p, hp, he⟩
  obtain rfl : p = w.1 := Q.injOn_tube r hp hwQ he
  obtain ⟨a, rfl, -, -, -, -, h1, h2, -⟩ := hw
  exact Prod.ext h1 (Prod.ext h2 rfl)

/-- Near its top the box of a coupon holds points of the axes of tubes. -/
theorem tube_of_box_top {c : Fin S.graph.coupons}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    {p' : ℝ × ℝ × ℝ} (hp' : p' ∈ collaredCube Q.collar) (he : Q.box c p' = z.1)
    (ht : 3 / 4 - Q.collar ≤ p'.2.2) :
    ∃ r, axisPoint (p'.2.2 - 3 / 4) ∈ collaredCube Q.collar ∧
      Q.tube r (axisPoint (p'.2.2 - 3 / 4)) = z.1 := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (Q.points_box c).subset ⟨hz, p', hp', he⟩
  obtain rfl : p' = w.1 := Q.injOn_box c hp' hwQ he
  have hcol : w ∈ (boundary (legsRow S c true)).column := by
    rcases hw with hw | ⟨-, hw⟩ | ⟨hw, -⟩
    · rcases (mem_figure_standardCoupon_iff _ w).1 hw with ⟨-, -, h1⟩ | h | ⟨h, -⟩
      · exact absurd h1 (by linarith)
      · exact absurd (height_of_mem_couponMiddlePoints h).2 (by linarith)
      · exact h
    · exact absurd hw (by linarith)
    · exact hw
  obtain ⟨i, h1, h2⟩ := exists_of_mem_column_listRow hcol
  have hi : i.1 < (S.graph.legs c true).length := by simpa using i.2
  have ht' : w.1.2.2 - 3 / 4 ∈ Icc (-Q.collar) (1 / 4 + Q.collar) :=
    ⟨by linarith, by linarith [hp'.2.2.2]⟩
  refine ⟨((S.graph.legs c true).get ⟨i, hi⟩).1,
    axisPoint_mem ⟨ht'.1, by linarith [ht'.2]⟩, ?_⟩
  rw [(tube_eq_top (Q := Q) c ⟨i, hi⟩ ht').1]
  congr 1
  refine Prod.ext h1.symm (Prod.ext ?_ (by simp [stripMap, axisPoint]))
  rw [h2]
  simp only [stripMap, axisPoint, List.length_map]
  rw [Q.prof_eq (1 / 2) ⟨by norm_num, by norm_num⟩]

/-- Near its bottom the box of a coupon holds points of the axes of tubes. -/
theorem tube_of_box_bottom {c : Fin S.graph.coupons}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    {p' : ℝ × ℝ × ℝ} (hp' : p' ∈ collaredCube Q.collar) (he : Q.box c p' = z.1)
    (ht : p'.2.2 < 1 / 4) :
    ∃ r, axisPoint (p'.2.2 + 3 / 4) ∈ collaredCube Q.collar ∧
      Q.tube r (axisPoint (p'.2.2 + 3 / 4)) = z.1 := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (Q.points_box c).subset ⟨hz, p', hp', he⟩
  obtain rfl : p' = w.1 := Q.injOn_box c hp' hwQ he
  have hcol : w ∈ (boundary (legsRow S c false)).column := by
    rcases hw with hw | ⟨hw, -⟩ | ⟨-, hw⟩
    · rcases (mem_figure_standardCoupon_iff _ w).1 hw with ⟨h, -⟩ | h | ⟨-, h0, -⟩
      · exact h
      · exact absurd (height_of_mem_couponMiddlePoints h).1 (by linarith)
      · exact absurd h0 (by linarith)
    · exact hw
    · exact absurd hw (by linarith)
  obtain ⟨i, h1, h2⟩ := exists_of_mem_column_listRow hcol
  have hi : i.1 < (S.graph.legs c false).length := by simpa using i.2
  have ht' : w.1.2.2 + 3 / 4 ∈ Icc (3 / 4 - Q.collar) (1 + Q.collar) :=
    ⟨by linarith [hp'.2.2.1], by linarith⟩
  refine ⟨((S.graph.legs c false).get ⟨i, hi⟩).1,
    axisPoint_mem ⟨by linarith [ht'.1], ht'.2⟩, ?_⟩
  rw [(tube_eq_bottom (Q := Q) c ⟨i, hi⟩ ht').1]
  congr 1
  refine Prod.ext h1.symm (Prod.ext ?_ (by simp [stripMap, axisPoint]))
  rw [h2]
  simp only [stripMap, axisPoint, List.length_map]
  rw [Q.prof_eq (1 / 2) ⟨by norm_num, by norm_num⟩]

/-- Near its lower face a tube lies in the box of the coupon below it. -/
theorem box_of_tube_low (hS : IsCoherent S) {r : Fin S.graph.ribbons}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ collaredCube Q.collar) (he : Q.tube r p = z.1)
    (ht : p.2.2 ≤ 1 / 4 + Q.collar) :
    ∃ c, ∃ p' ∈ collaredCube Q.collar, Q.box c p' = z.1 ∧ p'.2.2 = p.2.2 + 3 / 4 := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 (topEnd_spec hS r).1
  have hpx := eq_axisPoint_of_tube hS hz hp he
  obtain ⟨-, -, hp0, hp1⟩ := hp
  have g := (tube_eq_top (Q := Q) (topCoupon hS r) i (t := p.2.2) ⟨hp0, ht⟩).1
  rw [hi, ← hpx, he] at g
  refine ⟨_, _, ?_, g.symm, rfl⟩
  rw [hpx]
  exact stripMap_mem_collaredCube _ _ _ ⟨by linarith, by linarith⟩

/-- Near its upper face a tube lies in the box of the coupon above it. -/
theorem box_of_tube_high (hS : IsCoherent S) {r : Fin S.graph.ribbons}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ collaredCube Q.collar) (he : Q.tube r p = z.1)
    (ht : 3 / 4 - Q.collar ≤ p.2.2) :
    ∃ c, ∃ p' ∈ collaredCube Q.collar, Q.box c p' = z.1 ∧ p'.2.2 = p.2.2 - 3 / 4 := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 (topEnd_spec hS r).2
  have hpx := eq_axisPoint_of_tube hS hz hp he
  obtain ⟨-, -, hp0, hp1⟩ := hp
  have g := (tube_eq_bottom (Q := Q) (bottomCoupon hS r) i (t := p.2.2) ⟨ht, hp1⟩).1
  rw [hi, ← hpx, he] at g
  refine ⟨_, _, ?_, g.symm, by simp [stripMap]; ring⟩
  rw [hpx]
  exact stripMap_mem_collaredCube _ _ _ ⟨by linarith, by linarith⟩

/-- The two heights of a point of the data in a box and in a tube differ by `3/4`. -/
theorem height_eq_of_box_tube (hS : IsCoherent S) {r : Fin S.graph.ribbons}
    {c : Fin S.graph.coupons} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (shapeFigure S).1) {p p' : ℝ × ℝ × ℝ} (hp : p ∈ collaredCube Q.collar)
    (hp' : p' ∈ collaredCube Q.collar) (he : Q.tube r p = z.1) (he' : Q.box c p' = z.1) :
    (p.2.2 ≤ 1 / 4 + Q.collar ∧ p'.2.2 = p.2.2 + 3 / 4) ∨
      (3 / 4 - Q.collar ≤ p.2.2 ∧ p'.2.2 = p.2.2 - 3 / 4) := by
  rcases Q.meet r c p hp p' hp' (he.trans he'.symm) with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
  · obtain ⟨c', p'', hp'', he'', h3⟩ := box_of_tube_low hS hz hp he h
    by_cases hc : c' = c
    · subst hc
      exact Or.inl ⟨h, (Q.injOn_box c' hp' hp'' (he'.trans he''.symm)) ▸ h3⟩
    · exact absurd ⟨p', hp', he'.trans he''.symm⟩
        (Set.disjoint_left.1 (Q.disjoint_box hc) (mem_image_of_mem _ hp''))
  · obtain ⟨c', p'', hp'', he'', h3⟩ := box_of_tube_high hS hz hp he h
    by_cases hc : c' = c
    · subst hc
      exact Or.inr ⟨h, (Q.injOn_box c' hp' hp'' (he'.trans he''.symm)) ▸ h3⟩
    · exact absurd ⟨p', hp', he'.trans he''.symm⟩
        (Set.disjoint_left.1 (Q.disjoint_box hc) (mem_image_of_mem _ hp''))

/-- **The first colours.** The data outside the middles of the tubes are those in the middles of
the boxes. -/
theorem left_parts_eq (hS : IsCoherent S) :
    {z ∈ (shapeFigure S).1 |
        ∀ r, z ∉ tubePart Q r (Ioo (1 / 12) (11 / 12))} =
      ⋃ c, boxPart Q c (Icc (1 / 6) (5 / 6)) := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨hz, hout⟩
    rcases Q.cover z hz with ⟨c, p', hp', he⟩ | ⟨r, p, hp, he⟩
    · have hp'' := Icc_subset_collaredCube hη0.le hp'
      obtain ⟨-, -, h0, h1⟩ := mem_Icc_space_iff.1 hp'
      refine ⟨c, hz, p', ⟨hp'', ?_, ?_⟩, he⟩
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, hr, hre⟩ := tube_of_box_bottom hz hp'' he (by linarith)
        exact hout r ⟨hz, _, ⟨hr, by simp only [axisPoint]; linarith,
          by simp only [axisPoint]; linarith⟩, hre⟩
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, hr, hre⟩ := tube_of_box_top hz hp'' he (by linarith)
        exact hout r ⟨hz, _, ⟨hr, by simp only [axisPoint]; linarith,
          by simp only [axisPoint]; linarith⟩, hre⟩
    · have hp' := Icc_subset_collaredCube hη0.le hp
      obtain ⟨-, -, h0, h1⟩ := mem_Icc_space_iff.1 hp
      have : ¬ p.2.2 ∈ Ioo (1 / 12 : ℝ) (11 / 12) := fun h => hout r ⟨hz, p, ⟨hp', h⟩, he⟩
      rcases le_or_gt p.2.2 (1 / 12) with h | h
      · obtain ⟨c, p', hp'', he', h3⟩ := box_of_tube_low hS hz hp' he (by linarith)
        exact ⟨c, hz, p', ⟨hp'', by linarith, by linarith⟩, he'⟩
      · have h' : 11 / 12 ≤ p.2.2 := le_of_not_gt fun h' => this ⟨h, h'⟩
        obtain ⟨c, p', hp'', he', h3⟩ := box_of_tube_high hS hz hp' he (by linarith)
        exact ⟨c, hz, p', ⟨hp'', by linarith, by linarith⟩, he'⟩
  · rintro ⟨c, hz, p', ⟨hp', h0, h1⟩, he'⟩
    refine ⟨hz, fun r hr => ?_⟩
    obtain ⟨-, p, ⟨hp, g0, g1⟩, he⟩ := hr
    rcases height_eq_of_box_tube hS hz hp hp' he he' with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith

/-- **The second colours.** The data in the middles of the tubes are those in the middle halves
of the tubes and near the faces of the boxes. -/
theorem right_parts_eq (hS : IsCoherent S) :
    (⋃ r, tubePart Q r (Icc (1 / 6) (5 / 6))) = (⋃ r, tubePart Q r (Icc (1 / 4) (3 / 4))) ∪
      ⋃ c, boxPart Q c (Icc 0 (1 / 12) ∪ Icc (11 / 12) 1) := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨r, hz, p, ⟨hp, h0, h1⟩, he⟩
    by_cases hlo : p.2.2 < 1 / 4
    · obtain ⟨c, p', hp', he', h3⟩ := box_of_tube_low hS hz hp he (by linarith)
      exact Or.inr ⟨c, hz, p', ⟨hp', Or.inr ⟨by linarith, by linarith⟩⟩, he'⟩
    by_cases hhi : 3 / 4 < p.2.2
    · obtain ⟨c, p', hp', he', h3⟩ := box_of_tube_high hS hz hp he (by linarith)
      exact Or.inr ⟨c, hz, p', ⟨hp', Or.inl ⟨by linarith, by linarith⟩⟩, he'⟩
    exact Or.inl ⟨r, hz, p, ⟨hp, by linarith, by linarith⟩, he⟩
  · rintro (⟨r, hz, p, ⟨hp, h0, h1⟩, he⟩ | ⟨c, hz, p', ⟨hp', ⟨h0, h1⟩ | ⟨h0, h1⟩⟩, he'⟩)
    · exact ⟨r, hz, p, ⟨hp, by linarith, by linarith⟩, he⟩
    · obtain ⟨r, hr, hre⟩ := tube_of_box_bottom hz hp' he' (by linarith)
      exact ⟨r, hz, _, ⟨hr, by simp only [axisPoint]; linarith,
        by simp only [axisPoint]; linarith⟩, hre⟩
    · obtain ⟨r, hr, hre⟩ := tube_of_box_top hz hp' he' (by linarith)
      exact ⟨r, hz, _, ⟨hr, by simp only [axisPoint]; linarith,
        by simp only [axisPoint]; linarith⟩, hre⟩

/-- **Covering.** The middle halves of the tubes and the boxes hold all the data. -/
theorem parts_eq_univ (hS : IsCoherent S) :
    (shapeFigure S).1 =
      (⋃ r, tubePart Q r (Icc (1 / 4) (3 / 4))) ∪ ⋃ c, boxPart Q c (Icc 0 1) := by
  have hη := Q.collar_le
  have hη0 := Q.collar_pos
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · intro hz
    rcases Q.cover z hz with ⟨c, p', hp', he⟩ | ⟨r, p, hp, he⟩
    · exact Or.inr ⟨c, hz, p', ⟨Icc_subset_collaredCube hη0.le hp',
        (mem_Icc_space_iff.1 hp').2.2⟩, he⟩
    · have hp' := Icc_subset_collaredCube hη0.le hp
      obtain ⟨-, -, h0, h1⟩ := mem_Icc_space_iff.1 hp
      by_cases hlo : p.2.2 < 1 / 4
      · obtain ⟨c, p', hp'', he', h3⟩ := box_of_tube_low hS hz hp' he (by linarith)
        exact Or.inr ⟨c, hz, p', ⟨hp'', by linarith, by linarith⟩, he'⟩
      by_cases hhi : 3 / 4 < p.2.2
      · obtain ⟨c, p', hp'', he', h3⟩ := box_of_tube_high hS hz hp' he (by linarith)
        exact Or.inr ⟨c, hz, p', ⟨hp'', by linarith, by linarith⟩, he'⟩
      exact Or.inl ⟨r, hz, p, ⟨hp', by linarith, by linarith⟩, he⟩
  · rintro (⟨r, hz, -⟩ | ⟨c, hz, -⟩) <;> exact hz

/-- A coloured point of space moved by a map of space. -/
def moveBy (σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {V : Type*}
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V :=
  (σ w.1, fderiv ℝ σ w.1 w.2.1, fderiv ℝ σ w.1 w.2.2.1, w.2.2.2)

/-- The part of a box in given heights of the cube is the image of the standard drawing there. -/
theorem image_standard_eq (c : Fin S.graph.coupons) {J : Set ℝ} (hJ : J ⊆ Icc 0 1) :
    moveBy (Q.box c) '' {w ∈ (standardCoupon (legsMorphism S c)).figure.1 | w.1.2.2 ∈ J} =
      boxPart Q c J := by
  have hη0 := Q.collar_pos
  obtain ⟨Λ, hΛ⟩ := (standardCoupon (legsMorphism S c)).isDrawn
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwJ⟩, rfl⟩
    have hwQ : w.1 ∈ collaredCube Q.collar := Icc_subset_collaredCube hη0.le
      (Λ.figure_subset_cube.1 w (hΛ ▸ hw))
    exact ⟨((Q.points_box c).symm.subset ⟨w, ⟨Or.inl hw, hwQ⟩, rfl⟩).1, w.1, ⟨hwQ, hwJ⟩, rfl⟩
  · rintro ⟨hz, p, ⟨hp, hpJ⟩, he⟩
    obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (Q.points_box c).subset ⟨hz, p, hp, he⟩
    obtain rfl : p = w.1 := Q.injOn_box c hp hwQ he
    refine ⟨w, ⟨?_, hpJ⟩, rfl⟩
    obtain ⟨h0, h1⟩ := hJ hpJ
    rcases hw with hw | ⟨hw, h⟩ | ⟨hw, h⟩
    · exact hw
    · exact (mem_figure_standardCoupon_iff _ w).2 (Or.inl ⟨hw, h0, by linarith⟩)
    · exact (mem_figure_standardCoupon_iff _ w).2 (Or.inr (Or.inr ⟨hw, by linarith, h1⟩))

/-- The part of a tube in given heights of the cube is the image of the vertical line there. -/
theorem image_column_eq (hS : IsCoherent S) (r : Fin S.graph.ribbons) {J : Set ℝ}
    (hJ : J ⊆ Icc 0 1) :
    moveBy (Q.tube r) '' {w ∈ (boundary (FreeMonoidalCategory.of (axisLetter hS r))).column |
      w.1.2.2 ∈ J} = tubePart Q r J := by
  have hη0 := Q.collar_pos
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwJ⟩, rfl⟩
    have hwQ : w.1 ∈ collaredCube Q.collar := by
      obtain ⟨a, rfl, -, -, -, -, h1, h2, -⟩ := id hw
      obtain ⟨h0, h3⟩ := hJ hwJ
      exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by linarith, by linarith⟩
    exact ⟨((straight_axisLetter hS Q r).line.symm.subset ⟨w, ⟨hw, hwQ⟩, rfl⟩).1,
      w.1, ⟨hwQ, hwJ⟩, rfl⟩
  · rintro ⟨hz, p, ⟨hp, hpJ⟩, he⟩
    obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (straight_axisLetter hS Q r).line.subset ⟨hz, p, hp, he⟩
    obtain rfl : p = w.1 := Q.injOn_tube r hp hwQ he
    exact ⟨w, ⟨hw, hpJ⟩, rfl⟩

end StandardForms.SkeinBaseChange

end
