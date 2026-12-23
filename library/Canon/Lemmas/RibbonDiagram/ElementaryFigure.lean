/-
The elementary graphs that are not upright are told apart by their figures.
-/
import Canon.Lemmas.RibbonDiagram.SplitFigure

/-!
# The figures of elementary graphs

Coupons, cups, caps, the two crossings and the two full twists of rows with entries are told
apart by their figures: by a square, by a horizontal tangent vector, by a point on the bottom
face, by a point off the plane `x = 1 / 2` at the middle height, by the half in which the front
ribbon starts, and by the direction in which the framing turns in the lower half of the cube.

## Main definitions

* `RibbonGraphB.figureKind`: the number read off from a figure.
* `RibbonDiagramB.kind`: the same number read off from an expression.

## Main results

* `RibbonDiagramB.figureKind_figure`: the two numbers agree.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- A figure has a point with horizontal tangent vector. -/
def HasHorizontalTangent (F : Figure C) : Prop :=
  ∃ z ∈ F.1, z.2.1.2.2 = 0

/-- A figure has a point on the bottom face. -/
def MeetsBottom (F : Figure C) : Prop :=
  ∃ z ∈ F.1, z.1.2.2 = 0

/-- A figure has a point at the middle height off the plane `x = 1 / 2`. -/
def LeavesMidPlane (F : Figure C) : Prop :=
  ∃ z ∈ F.1, z.1.2.2 = 1 / 2 ∧ z.1.1 ≠ 1 / 2

/-- At the height `1 / 3` a figure has a point in front in the half `y < 1 / 2`, or behind in
the half `y > 1 / 2`. -/
def StartsInFront (F : Figure C) : Prop :=
  ∃ z ∈ F.1, z.1.2.2 = 1 / 3 ∧
    ((1 / 2 < z.1.1 ∧ z.1.2.1 < 1 / 2) ∨ (z.1.1 < 1 / 2 ∧ 1 / 2 < z.1.2.1))

/-- Below the middle height a figure has a point at which the framing, made horizontal along
the tangent vector, has positive second coordinate. -/
def TurnsTowardsY (F : Figure C) : Prop :=
  ∃ z ∈ F.1, z.1.2.2 < 1 / 2 ∧
    0 < z.2.1.2.2 * (z.2.1.2.2 * z.2.2.1.2.1 - z.2.1.2.1 * z.2.2.1.2.2)

open scoped Classical in
/-- The kind of a figure of an elementary graph: `0` with a square, `1` and `2` for an arc away
from and on the bottom face, `3` and `4` for the two crossings, `5` and `6` for the two
twists. -/
def figureKind (F : Figure C) : ℕ :=
  if F.2.Nonempty then 0
  else if HasHorizontalTangent F then (if MeetsBottom F then 2 else 1)
  else if LeavesMidPlane F then (if StartsInFront F then 3 else 4)
  else if TurnsTowardsY F then 5 else 6

/-- A tube has no horizontal tangent vector. -/
theorem not_hasHorizontalTangent_tubeFigure (A : Boundary C) {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) : ¬HasHorizontalTangent (A.tubeFigure P) := by
  rintro ⟨z, hz, h⟩
  obtain ⟨a, -, t, -, x, hx, y, -, w, rfl⟩ := (A.mem_tubeFigure_fst hP z).1 hz
  simp only [Prod.smul_snd, smul_eq_mul, Block.deriv_tube_height hP a.1 t, mul_one] at h
  exact mul_ne_zero hx.ne' (by cases a.2.2.2 <;> simp [outward]) h

/-- A union has a horizontal tangent vector exactly when one of the figures has one. -/
theorem hasHorizontalTangent_sup_iff (S T : Figure C) :
    HasHorizontalTangent (S ⊔ T) ↔ HasHorizontalTangent S ∨ HasHorizontalTangent T := by
  simp [HasHorizontalTangent, Prod.fst_sup, or_and_right, exists_or]

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The kind of an expression; `7` for an expression without a kind. -/
def kind : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → ℕ
  | _, _, RibbonDiagramB.coupon _ _ _ => 0
  | _, _, RibbonDiagramB.cup _ => 1
  | _, _, RibbonDiagramB.cap _ => 2
  | _, _, RibbonDiagramB.crossing _ _ => 3
  | _, _, RibbonDiagramB.crossingInv _ _ => 4
  | _, _, RibbonDiagramB.twist _ => 5
  | _, _, RibbonDiagramB.twistInv _ => 6
  | _, _, _ => 7

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- At the middle height a full turn keeps the points of a row in the plane `x = 1 / 2`. -/
theorem fst_eq_half_of_mem_fullTurn {X : FreeMonoidalCategory (C × Bool)} {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) (hhalf : P (1 / 2) = Block.fullTurn (1 / 2)) :
    ¬LeavesMidPlane ((boundary X).tubeFigure P) := by
  rintro ⟨z, hz, h, hne⟩
  obtain ⟨a, ha, t, -, x, -, y, -, w, rfl⟩ := ((boundary X).mem_tubeFigure_fst hP z).1 hz
  obtain rfl : t = 1 / 2 := h
  refine hne ?_
  show ((P (1 / 2)).app a.1).1 = 1 / 2
  rw [hhalf, Block.app_fst, (boundary_point_shape ha).1, Block.fullTurn,
    smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num),
    show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  simp [Block.spin]
  ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The framing invariant of a point of a tube over a row. -/
theorem turn_eq_of_mem_tubeFigure {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (hfr : a.2.1 = (1, 0)) (t x y w : ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hz : z = (Block.tube P (a.1.1, a.1.2, t),
      (x * outward a.2.2.2) • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t,
      y • (((P t).lin a.2.1).1, ((P t).lin a.2.1).2, (0 : ℝ)) +
        w • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t, a.2.2.1)) :
    z.2.1.2.2 * (z.2.1.2.2 * z.2.2.1.2.1 - z.2.1.2.1 * z.2.2.1.2.2) =
      (x * outward a.2.2.2) ^ 2 * y * ((P t).lin (1, 0)).2 := by
  subst hz
  simp only [hfr, Prod.smul_snd, Prod.smul_fst, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    Block.deriv_tube_height hP a.1 t]
  ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The middle of a crossing lies off the plane `x = 1 / 2`. -/
theorem leavesMidPlane_cross {X : FreeMonoidalCategory (C × Bool)}
    (hX : (boundary X).pts.Nonempty) {a w b b' : ℝ} (haw : a + w / 2 ≠ 1 / 2) :
    LeavesMidPlane ((boundary X).tubeFigure
      (Block.cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2))
        (Block.rect 0 1 b' (1 / 2)))) := by
  obtain ⟨p, hp⟩ := hX
  obtain ⟨z, hz, hz1, -⟩ := exists_mem_tubeFigure_point
    (Block.contDiff_cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2))
      (Block.rect 0 1 b' (1 / 2))) hp (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨z, hz, by rw [hz1], ?_⟩
  rw [hz1]
  show ((Block.cross _ _ _ (1 / 2)).app p.1).1 ≠ 1 / 2
  rw [cross_app_fst_of_mem_boundary hp]
  exact haw

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The place of a point of a crossing at the height `1 / 3`. -/
theorem pos_of_mem_cross_third {X : FreeMonoidalCategory (C × Bool)} {a w b b' : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((boundary X).tubeFigure (Block.cross (Block.rect a w 0 1)
      (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2)))).1) (h : z.1.2.2 = 1 / 3) :
    z.1.1 = a + w / 2 ∧ z.1.2.1 ∈ Ioo b (b + 1 / 2) := by
  obtain ⟨p, hp, t, -, x, -, y, -, u, rfl⟩ :=
    ((boundary X).mem_tubeFigure_fst (Block.contDiff_cross _ _ _) z).1 hz
  obtain rfl : t = 1 / 3 := h
  obtain ⟨h1, -, h2⟩ := boundary_point_shape hp
  simp only [Block.tube, Block.cross_third, Block.app_comp, Block.app_rect, h1]
  exact ⟨by ring, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Over every point of a row a crossing has a point at the height `1 / 3`. -/
theorem exists_mem_cross_third {X : FreeMonoidalCategory (C × Bool)}
    (hX : (boundary X).pts.Nonempty) (a w b b' : ℝ) :
    ∃ z ∈ ((boundary X).tubeFigure (Block.cross (Block.rect a w 0 1)
      (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2)))).1, z.1.2.2 = 1 / 3 := by
  obtain ⟨p, hp⟩ := hX
  obtain ⟨z, hz, hz1, -⟩ := exists_mem_tubeFigure_point
    (Block.contDiff_cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2))
      (Block.rect 0 1 b' (1 / 2))) hp (t := 1 / 3) ⟨by norm_num, by norm_num⟩
  exact ⟨z, hz, by rw [hz1]⟩

/-- **The kind of an elementary graph that is not upright is read off from its figure.** -/
theorem figureKind_figure {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (hD : IsElementary D) (hu : ¬IsUprightFigure D.figure) : figureKind D.figure = kind D := by
  cases D with
  | id X => exact absurd (isUprightFigure_id X) hu
  | comp f g => exact hD.elim
  | tensor f g => exact hD.elim
  | struct s => exact absurd (isUprightFigure_struct s) hu
  | coupon X Y f =>
    obtain ⟨w, hw, -⟩ := exists_mid_square X Y f
    exact if_pos ⟨w, hw⟩
  | cup V =>
    obtain ⟨z, hz, -, -, h3⟩ := exists_mid_arc true (V, true)
    have e : (RibbonDiagramB.cup V : RibbonDiagramB C _ _).figure =
        arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V := arcsFigure_point true (V, true)
    have h2 : ¬MeetsBottom (RibbonDiagramB.cup V : RibbonDiagramB C _ _).figure := by
      rintro ⟨z', hz', h⟩
      rw [e] at hz'
      have := (of_mem_arcFigure_centre (by simp [outward]) hz').2.2.2.1
      rw [h] at this
      norm_num [level, outward] at this
    rw [figureKind, if_neg (by rw [e]; exact Set.not_nonempty_empty), if_pos ⟨z, hz, h3⟩,
      if_neg h2]
    rfl
  | cap V =>
    obtain ⟨z, hz, -, -, h3⟩ := exists_mid_arc false (V, true)
    have e : (RibbonDiagramB.cap V : RibbonDiagramB C _ _).figure =
        arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V :=
      arcsFigure_point false (V, true)
    have h2 : MeetsBottom (RibbonDiagramB.cap V : RibbonDiagramB C _ _).figure := by
      obtain ⟨⟨z', hz', h⟩, -⟩ := exists_mem_arcFigure_centre false (-outward true) V
      exact ⟨z', by rw [e]; exact hz', by rw [h]; simp [level]⟩
    rw [figureKind, if_neg (by rw [e]; exact Set.not_nonempty_empty), if_pos ⟨z, hz, h3⟩,
      if_pos h2]
    rfl
  | crossing X Y =>
    change figureKind ((boundary X).tubeFigure (Block.cross (Block.rect (1 / 2) (1 / 2) 0 1)
        (Block.rect 0 1 0 (1 / 2)) (Block.rect 0 1 (1 / 2) (1 / 2))) ⊔
      (boundary Y).tubeFigure (Block.cross (Block.rect 0 (1 / 2) 0 1)
        (Block.rect 0 1 (1 / 2) (1 / 2)) (Block.rect 0 1 0 (1 / 2)))) = _
    have hne : (boundary X).pts.Nonempty ∨ (boundary Y).pts.Nonempty := by
      by_contra hn
      rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hn
      refine hu ?_
      show IsUprightFigure ((boundary X).tubeFigure _ ⊔ (boundary Y).tubeFigure _)
      rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 hn.1, (Boundary.tubeFigure_eq_bot_iff _ _).2 hn.2,
        sup_idem]
      exact isUprightFigure_bot
    rw [figureKind, if_neg (by simp [Boundary.tubeFigure_snd]), if_neg (fun h =>
      ((hasHorizontalTangent_sup_iff _ _).1 h).elim
        (not_hasHorizontalTangent_tubeFigure _ (Block.contDiff_cross _ _ _))
        (not_hasHorizontalTangent_tubeFigure _ (Block.contDiff_cross _ _ _))), if_pos, if_pos]
    · rfl
    · rcases hne with h | h
      · obtain ⟨z, hz, hz'⟩ := exists_mem_cross_third h (1 / 2) (1 / 2) 0 (1 / 2)
        obtain ⟨h1, -, h2⟩ := pos_of_mem_cross_third hz hz'
        exact ⟨z, Or.inl hz, hz', Or.inl ⟨by rw [h1]; norm_num, by linarith⟩⟩
      · obtain ⟨z, hz, hz'⟩ := exists_mem_cross_third h 0 (1 / 2) (1 / 2) 0
        obtain ⟨h1, h2, -⟩ := pos_of_mem_cross_third hz hz'
        exact ⟨z, Or.inr hz, hz', Or.inr ⟨by rw [h1]; norm_num, h2⟩⟩
    · rcases hne with h | h
      · obtain ⟨z, hz, h'⟩ := leavesMidPlane_cross (X := X) h (a := 1 / 2) (w := 1 / 2) (b := 0)
          (b' := 1 / 2) (by norm_num)
        exact ⟨z, Or.inl hz, h'⟩
      · obtain ⟨z, hz, h'⟩ := leavesMidPlane_cross (X := Y) h (a := 0) (w := 1 / 2) (b := 1 / 2)
          (b' := 0) (by norm_num)
        exact ⟨z, Or.inr hz, h'⟩
  | crossingInv X Y =>
    change figureKind ((boundary Y).tubeFigure (Block.cross (Block.rect 0 (1 / 2) 0 1)
        (Block.rect 0 1 0 (1 / 2)) (Block.rect 0 1 (1 / 2) (1 / 2))) ⊔
      (boundary X).tubeFigure (Block.cross (Block.rect (1 / 2) (1 / 2) 0 1)
        (Block.rect 0 1 (1 / 2) (1 / 2)) (Block.rect 0 1 0 (1 / 2)))) = _
    have hne : (boundary Y).pts.Nonempty ∨ (boundary X).pts.Nonempty := by
      by_contra hn
      rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hn
      refine hu ?_
      show IsUprightFigure ((boundary Y).tubeFigure _ ⊔ (boundary X).tubeFigure _)
      rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 hn.1, (Boundary.tubeFigure_eq_bot_iff _ _).2 hn.2,
        sup_idem]
      exact isUprightFigure_bot
    rw [figureKind, if_neg (by simp [Boundary.tubeFigure_snd]), if_neg (fun h =>
      ((hasHorizontalTangent_sup_iff _ _).1 h).elim
        (not_hasHorizontalTangent_tubeFigure _ (Block.contDiff_cross _ _ _))
        (not_hasHorizontalTangent_tubeFigure _ (Block.contDiff_cross _ _ _))), if_pos, if_neg]
    · rfl
    · rintro ⟨z, hz | hz, hz', h⟩
      · obtain ⟨h1, -, h2⟩ := pos_of_mem_cross_third hz hz'
        rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith
      · obtain ⟨h1, h2, -⟩ := pos_of_mem_cross_third hz hz'
        rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith
    · rcases hne with h | h
      · obtain ⟨z, hz, h'⟩ := leavesMidPlane_cross (X := Y) h (a := 0) (w := 1 / 2) (b := 0)
          (b' := 1 / 2) (by norm_num)
        exact ⟨z, Or.inl hz, h'⟩
      · obtain ⟨z, hz, h'⟩ := leavesMidPlane_cross (X := X) h (a := 1 / 2) (w := 1 / 2)
          (b := 1 / 2) (b' := 0) (by norm_num)
        exact ⟨z, Or.inr hz, h'⟩
  | twist X =>
    change figureKind ((boundary X).tubeFigure Block.fullTurn) = _
    have hne : (boundary X).pts.Nonempty := by
      refine nonempty_iff_ne_empty.2 fun h => hu ?_
      show IsUprightFigure ((boundary X).tubeFigure _)
      rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 h]
      exact isUprightFigure_bot
    rw [figureKind, if_neg (by simp [Boundary.tubeFigure_snd]),
      if_neg (not_hasHorizontalTangent_tubeFigure _ Block.contDiff_fullTurn),
      if_neg (fst_eq_half_of_mem_fullTurn Block.contDiff_fullTurn rfl), if_pos]
    · rfl
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨t, ⟨ht0, ht⟩, hpos⟩ := Block.exists_fullTurn_lin_snd_pos
      refine ⟨_, ((boundary X).mem_tubeFigure_fst Block.contDiff_fullTurn _).2
        ⟨p, hp, t, ⟨ht0, by linarith⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ht, ?_⟩
      rw [turn_eq_of_mem_tubeFigure Block.contDiff_fullTurn p (boundary_point_shape hp).2.1
        t 1 1 0 _ rfl]
      have : (1 : ℝ) * outward p.2.2.2 ≠ 0 := by cases p.2.2.2 <;> simp [outward]
      exact mul_pos (mul_pos (pow_two_pos_of_ne_zero this) one_pos) hpos
  | twistInv X =>
    have hP : ContDiff ℝ ∞ fun t => Block.fullTurn (1 - t) :=
      Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id)
    change figureKind ((boundary X).tubeFigure fun t => Block.fullTurn (1 - t)) = _
    rw [figureKind, if_neg (by simp [Boundary.tubeFigure_snd]),
      if_neg (not_hasHorizontalTangent_tubeFigure _ hP),
      if_neg (fst_eq_half_of_mem_fullTurn hP (by norm_num)), if_neg]
    · rfl
    · rintro ⟨z, hz, ht, hpos⟩
      obtain ⟨p, hp, t, -, x, -, y, hy, w, e⟩ := ((boundary X).mem_tubeFigure_fst hP z).1 hz
      rw [turn_eq_of_mem_tubeFigure hP p (boundary_point_shape hp).2.1 t x y w z e] at hpos
      have htl : t < 1 / 2 := by rw [e] at ht; exact ht
      have := Block.fullTurn_lin_snd_nonpos (t := 1 - t) (by linarith)
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg _) hy.le) this))

end RibbonDiagramB

end
