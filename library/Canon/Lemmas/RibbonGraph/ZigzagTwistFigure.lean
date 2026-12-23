/-
The figure of the zigzag of a cap and a cup with a full turn on its middle ribbon and the
reversed full turn on its last ribbon (Cooke, Excision of skein categories and factorisation
homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BalancePaths
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Lemmas.RibbonGraph.ZigzagFamily
import Canon.Lemmas.RibbonGraph.ZigzagFigure
import Mathlib.Topology.Order.IntermediateValue

/-!
# The figure of the twisted zigzag

The twisted zigzag over the object with the single point at the centre of the square is a stack
of three layers: the two layers of the reflected zigzag of a cap and a cup and, between them, a
layer of three vertical ribbons, the second with a full turn and the third with the reversed
full turn. This file shows that the figure of this stack is the figure of a single ribbon: the
ribbon along the curve of the reflected zigzag, `RibbonGraphB.zigStrand`, with its heights
changed so that the two layers make room for the third, and with a framing that turns on the
two vertical parts of the curve which pass through the middle layer.

The curve is cut into five pieces: three vertical ribbons, one in each of the three strips of
the square, and the turns of the two arcs. Each layer of the stack contributes a segment to
each vertical ribbon, and the lower and the upper layer contribute the two turns.

## Main results

* `RibbonGraphB.curveFigureOn_vertical_up`, `RibbonGraphB.curveFigureOn_vertical_down`: a piece
  of a ribbon that runs on a vertical line is a ribbon along this line, parametrised by the
  height; running downwards reverses the direction.
* `RibbonGraphB.Boundary.zigzagTwistFigure_lower`, `RibbonGraphB.Boundary.zigzagTwistFigure_middle`,
  `RibbonGraphB.Boundary.zigzagTwistFigure_upper`: the figures of the three layers.
* `RibbonGraphB.curveFigure_heightMap_zigStrand_centre`: the five pieces of the curve.
* `RibbonGraphB.Boundary.zigzagTwistFigure_eq`: the figure of the stack is the figure of the
  ribbon along the curve.
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-! ### Vertical pieces of ribbons -/

/-- A piece of a ribbon that runs on a vertical line is a ribbon along this line, parametrised
by the height. Let the curve `Γ` be, for parameters in `[a, b]`, on the vertical line over
`(x, y)` at the height `ρ r`, where the derivative `ρ'` of `ρ` has the sign of `ε = ± 1`, and
let its framing there be a positive multiple of `f (ρ r)`. Then the piece of the ribbon over
`[a, b]` is the ribbon along the vertical line, for the heights in the image of `[a, b]`,
framed by `f`; its direction is kept when `ε = 1` and reversed when `ε = -1`. -/
theorem curveFigureOn_vertical_image {a b : ℝ} (hab : a < b) {Γ N : ℝ → ℝ × ℝ × ℝ}
    (hΓ : Differentiable ℝ Γ) {x y : ℝ} {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ r ∈ Icc a b, HasDerivAt ρ (ρ' r) r) {ε : ℝ} (hε : ε * ε = 1)
    (hpos : ∀ r ∈ Icc a b, 0 < ε * ρ' r) (hΓe : ∀ r ∈ Icc a b, Γ r = (x, y, ρ r))
    {f : ℝ → ℝ × ℝ × ℝ} {lam : ℝ → ℝ} (hlam : ∀ r ∈ Icc a b, 0 < lam r)
    (hN : ∀ r ∈ Icc a b, N r = lam r • f (ρ r)) (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) Γ N σ X =
      curveFigureOn (ρ '' Icc a b) (fun z => (x, y, z)) f (ε * σ) X := by
  have hd : ∀ r ∈ Icc a b, deriv Γ r = ρ' r • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    intro r hr
    have hl : HasDerivAt (fun r => ((x, y, ρ r) : ℝ × ℝ × ℝ)) (0, 0, ρ' r) r :=
      (hasDerivAt_const r x).prodMk ((hasDerivAt_const r y).prodMk (hρ r hr))
    rw [deriv_eq_of_eqOn_Icc hab (hΓ r) hl.differentiableAt (fun s hs => hΓe s hs) hr,
      hl.deriv]
    simp
  have hv : ∀ z : ℝ, deriv (fun z : ℝ => ((x, y, z) : ℝ × ℝ × ℝ)) z = (0, 0, 1) := fun z =>
    ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv
  refine Prod.ext (Set.ext fun w => ?_) rfl
  constructor
  · rintro ⟨r, hr, A, hA, B, hB, e, rfl⟩
    refine ⟨ρ r, mem_image_of_mem ρ hr, A * (ε * ρ' r), mul_pos hA (hpos r hr), B * lam r,
      mul_pos hB (hlam r hr), e * ρ' r, ?_⟩
    rw [hd r hr, hv, hΓe r hr, hN r hr, smul_smul, smul_smul, smul_smul]
    have e1 : A * σ * ρ' r = A * (ε * ρ' r) * (ε * σ) := by
      linear_combination (-(A * σ * ρ' r)) * hε
    rw [e1]
  · rintro ⟨_, ⟨r, hr, rfl⟩, A, hA, B, hB, e, rfl⟩
    have hp := hpos r hr
    have hρ0 : ρ' r ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hp
      exact lt_irrefl _ hp
    refine ⟨r, hr, A / (ε * ρ' r), div_pos hA hp, B / lam r, div_pos hB (hlam r hr),
      e / ρ' r, ?_⟩
    rw [hd r hr, hv, hΓe r hr, hN r hr, smul_smul, smul_smul, smul_smul,
      div_mul_cancel₀ B (hlam r hr).ne', div_mul_cancel₀ e hρ0]
    have e1 : A / (ε * ρ' r) * σ * ρ' r = A * (ε * σ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hp.ne']
      linear_combination (-(A * σ * ρ' r)) * hε
    rw [e1]

/-- A piece of a ribbon that runs upwards on a vertical line is a ribbon along this line,
parametrised by the height. Let `g` be a differentiable function with positive derivative,
and let the curve `Γ` be, for parameters in `[a, b]`, on the vertical line over `(x, y)` at the
height `g (α * r + β)` with `0 < α`, with a framing which is a positive multiple of `f` at this
height. Then the piece of the ribbon over `[a, b]` is the ribbon along the vertical line
between the heights `u` and `w` of the two ends, framed by `f`, with the same direction. -/
theorem curveFigureOn_vertical_up {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : ∀ z, 0 < deriv g z) {a b : ℝ} (hab : a < b) {Γ N : ℝ → ℝ × ℝ × ℝ}
    (hΓ : Differentiable ℝ Γ) {x y α β : ℝ} (hα : 0 < α)
    (hΓe : ∀ r ∈ Icc a b, Γ r = (x, y, g (α * r + β))) {f : ℝ → ℝ × ℝ × ℝ} {lam : ℝ → ℝ}
    (hlam : ∀ r ∈ Icc a b, 0 < lam r) (hN : ∀ r ∈ Icc a b, N r = lam r • f (g (α * r + β)))
    {u w : ℝ} (hu : g (α * a + β) = u) (hw : g (α * b + β) = w) (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) Γ N σ X = curveFigureOn (Icc u w) (fun z => (x, y, z)) f σ X := by
  subst hu hw
  have hρ : ∀ r : ℝ, HasDerivAt (fun r => g (α * r + β)) (deriv g (α * r + β) * α) r :=
    fun r => (hg _).hasDerivAt.comp r (hasDerivAt_affine α β r)
  have h := curveFigureOn_vertical_image hab hΓ (ρ := fun r => g (α * r + β))
    (fun r _ => hρ r) (ε := 1) (one_mul 1)
    (fun r _ => by rw [one_mul]; exact mul_pos (hg' _) hα) hΓe hlam hN σ X
  rw [one_mul] at h
  rw [h, ContinuousOn.image_Icc_of_monotoneOn hab.le
    (fun r _ => (hρ r).continuousAt.continuousWithinAt)
    (monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun r _ => (hρ r).continuousAt.continuousWithinAt)
      (fun r _ => (hρ r).differentiableAt.differentiableWithinAt)
      (fun r _ => by rw [(hρ r).deriv]; exact (mul_pos (hg' _) hα).le))]

/-- A piece of a ribbon that runs downwards on a vertical line is a ribbon along this line,
parametrised by the height, with the opposite direction. Let `g` be a differentiable function
with positive derivative, and let the curve `Γ` be, for parameters in `[a, b]`, on the vertical
line over `(x, y)` at the height `g (α * r + β)` with `α < 0`, with a framing which is a
positive multiple of `f` at this height. Then the piece of the ribbon over `[a, b]` is the
ribbon along the vertical line between the heights `u` and `w` of the two ends, framed by `f`,
with the opposite direction. -/
theorem curveFigureOn_vertical_down {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : ∀ z, 0 < deriv g z) {a b : ℝ} (hab : a < b) {Γ N : ℝ → ℝ × ℝ × ℝ}
    (hΓ : Differentiable ℝ Γ) {x y α β : ℝ} (hα : α < 0)
    (hΓe : ∀ r ∈ Icc a b, Γ r = (x, y, g (α * r + β))) {f : ℝ → ℝ × ℝ × ℝ} {lam : ℝ → ℝ}
    (hlam : ∀ r ∈ Icc a b, 0 < lam r) (hN : ∀ r ∈ Icc a b, N r = lam r • f (g (α * r + β)))
    {u w : ℝ} (hu : g (α * b + β) = u) (hw : g (α * a + β) = w) (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) Γ N σ X =
      curveFigureOn (Icc u w) (fun z => (x, y, z)) f (-σ) X := by
  subst hu hw
  have hρ : ∀ r : ℝ, HasDerivAt (fun r => g (α * r + β)) (deriv g (α * r + β) * α) r :=
    fun r => (hg _).hasDerivAt.comp r (hasDerivAt_affine α β r)
  have h := curveFigureOn_vertical_image hab hΓ (ρ := fun r => g (α * r + β))
    (fun r _ => hρ r) (ε := -1) (by norm_num)
    (fun r _ => by nlinarith [mul_pos (hg' (α * r + β)) (neg_pos.2 hα)]) hΓe hlam hN σ X
  rw [neg_one_mul] at h
  rw [h, ContinuousOn.image_Icc_of_antitoneOn hab.le
    (fun r _ => (hρ r).continuousAt.continuousWithinAt)
    (antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun r _ => (hρ r).continuousAt.continuousWithinAt)
      (fun r _ => (hρ r).differentiableAt.differentiableWithinAt)
      (fun r _ => by
        rw [(hρ r).deriv]
        nlinarith [mul_pos (hg' (α * r + β)) (neg_pos.2 hα)]))]

/-- The image, in the middle of three layers, of a ribbon along a vertical line. Move the ribbon
along the vertical line over `(x, y)`, framed by `N`, by the block `m`, retract it to the upper
half of the cube and then to the lower half. The result is the ribbon along the vertical line
over the image of `(x, y)` between the heights `1 / 4` and `1 / 2`, framed by `f`, if the
framing `N` at the height `s`, moved by the linear part of `m`, is a positive multiple of `f`
at the height `s / 4 + 1 / 4`. -/
theorem curveFigure_line_map_tube_middle (m : Block) (x y : ℝ) {N f : ℝ → ℝ × ℝ × ℝ}
    {lam : ℝ → ℝ} (hlam : ∀ s ∈ Icc (0 : ℝ) 1, 0 < lam s)
    (hN : ∀ s ∈ Icc (0 : ℝ) 1,
      ((m.lin ((N s).1, (N s).2.1)).1, (m.lin ((N s).1, (N s).2.1)).2, (N s).2.2 / 2 / 2) =
        lam s • f (1 / 4 * s + 1 / 4)) (σ : ℝ) (X : C) :
    (((curveFigure (fun τ => (x, y, τ)) N σ X).map (Block.tube fun _ => m)).map
        (squeeze true)).map (squeeze false) =
      curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => ((m.app (x, y)).1, (m.app (x, y)).2, z)) f σ
        X := by
  have hγ : Differentiable ℝ fun τ : ℝ => ((x, y, τ) : ℝ × ℝ × ℝ) := by fun_prop
  have hT : Differentiable ℝ
      (Block.tube (fun _ => m) ∘ fun τ : ℝ => ((x, y, τ) : ℝ × ℝ × ℝ)) :=
    ((Block.contDiff_tube_const m).differentiable (by simp)).comp hγ
  have hS : Differentiable ℝ (squeeze true ∘
      (Block.tube (fun _ => m) ∘ fun τ : ℝ => ((x, y, τ) : ℝ × ℝ × ℝ))) :=
    ((contDiff_squeeze true).differentiable (by simp)).comp hT
  have hS' : Differentiable ℝ (squeeze false ∘ (squeeze true ∘
      (Block.tube (fun _ => m) ∘ fun τ : ℝ => ((x, y, τ) : ℝ × ℝ × ℝ)))) :=
    ((contDiff_squeeze false).differentiable (by simp)).comp hS
  rw [curveFigure, curveFigureOn_map_tube_const m hγ, curveFigureOn_map_squeeze true hT,
    curveFigureOn_map_squeeze false hS]
  exact curveFigureOn_vertical_up (g := id) differentiable_id
    (fun z => by rw [deriv_id]; exact one_pos) zero_lt_one hS' (x := (m.app (x, y)).1)
    (y := (m.app (x, y)).2) (α := 1 / 4) (β := 1 / 4) (by norm_num)
    (fun s _ => by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Function.comp_apply, squeeze, Block.tube, level, id]
      norm_num
      ring)
    hlam (fun s hs => hN s hs) (by norm_num) (by norm_num) σ X

/-! ### The reflected zigzag over the centre of the square -/

/-- Up to the parameter `7 / 24` the reflected zigzag over the centre of the square rises over
the point `(1 / 2, 1 / 6)` with speed `2`. -/
theorem zigStrand_centre_of_le (c c' : ℝ) {r : ℝ} (hr : r ≤ 7 / 24) :
    zigStrand true c c' (1 / 2, 1 / 2) r = (1 / 2, 1 / 6, 2 * r + 0) := by
  have e1 : arcBump (4 * r - 1) = 0 := arcBump_of_le (by linarith)
  have e2 : arcBump (4 * r - 2) = 0 := arcBump_of_le (by linarith)
  have e3 : zigSlide r = 2 / 3 := zigSlide_of_le (by linarith)
  have e4 : zigHeight r = 2 * r + 0 := by rw [zigHeight_of_le (by linarith), add_zero]
  simp only [zigStrand, e1, e2, e3, e4, if_true]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp
  · norm_num

/-- Between the parameters `11 / 24` and `13 / 24` the reflected zigzag over the centre of the
square descends over the centre with speed `2`. -/
theorem zigStrand_centre_of_mem (c c' : ℝ) {r : ℝ} (hr : r ∈ Icc (11 / 24 : ℝ) (13 / 24)) :
    zigStrand true c c' (1 / 2, 1 / 2) r = (1 / 2, 1 / 2, -2 * r + 3 / 2) := by
  have e1 : arcBump (4 * r - 1) = 0 := arcBump_of_ge (by linarith [hr.1])
  have e2 : arcBump (4 * r - 2) = 0 := arcBump_of_le (by linarith [hr.2])
  have e3 : zigSlide r = 1 / 3 :=
    zigSlide_of_mem ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have e4 : zigHeight r = -2 * r + 3 / 2 := by
    rw [zigHeight_cup (by linarith [hr.2]), arcHeight_of_ge (by linarith [hr.1])]
    ring
  simp only [zigStrand, e1, e2, e3, e4, if_true]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp
  · norm_num

/-- From the parameter `17 / 24` on the reflected zigzag over the centre of the square rises
over the point `(1 / 2, 5 / 6)` with speed `2`. -/
theorem zigStrand_centre_of_ge (c c' : ℝ) {r : ℝ} (hr : 17 / 24 ≤ r) :
    zigStrand true c c' (1 / 2, 1 / 2) r = (1 / 2, 5 / 6, 2 * r + -1) := by
  have e1 : arcBump (4 * r - 1) = 0 := arcBump_of_ge (by linarith)
  have e2 : arcBump (4 * r - 2) = 0 := arcBump_of_ge (by linarith)
  have e3 : zigSlide r = 0 := zigSlide_of_ge (by linarith)
  have e4 : zigHeight r = 2 * r + -1 := by
    rw [zigHeight_of_ge (by linarith)]
    ring
  simp only [zigStrand, e1, e2, e3, e4, if_true]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp
  · norm_num

/-- Between the parameters `7 / 24` and `11 / 24`, in the turn of its first arc, the zigzag is
at heights between `7 / 12` and `3 / 4`. -/
theorem zigHeight_mem_of_mem_cup {r : ℝ} (hr : r ∈ Icc (7 / 24 : ℝ) (11 / 24)) :
    zigHeight r ∈ Icc (7 / 12 : ℝ) (3 / 4) := by
  refine ⟨?_, zigHeight_le_three_quarters (by linarith [hr.2])⟩
  rcases le_total r (3 / 8) with h | h
  · have e : zigHeight (7 / 24) = 7 / 12 := by
      rw [zigHeight_of_le (by norm_num)]
      norm_num
    rcases eq_or_lt_of_le hr.1 with h' | h'
    · rw [← h', e]
    · rw [← e]
      exact (zigHeight_lt_of_le h' h).le
  · have e : zigHeight (11 / 24) = 7 / 12 := by
      rw [zigHeight_cup (by norm_num), arcHeight_of_ge (by norm_num)]
      norm_num
    rcases eq_or_lt_of_le hr.2 with h' | h'
    · rw [h', e]
    · rw [← e]
      exact (zigHeight_gt_of_mem h' h (by norm_num)).le

/-- Between the parameters `13 / 24` and `17 / 24`, in the turn of its second arc, the zigzag is
at heights between `1 / 4` and `5 / 12`. -/
theorem zigHeight_mem_of_mem_cap {r : ℝ} (hr : r ∈ Icc (13 / 24 : ℝ) (17 / 24)) :
    zigHeight r ∈ Icc (1 / 4 : ℝ) (5 / 12) := by
  refine ⟨quarter_le_zigHeight (by linarith [hr.1]), ?_⟩
  rcases le_total r (5 / 8) with h | h
  · have e : zigHeight (13 / 24) = 5 / 12 := by
      rw [zigHeight_cup (by norm_num), arcHeight_of_ge (by norm_num)]
      norm_num
    rcases eq_or_lt_of_le hr.1 with h' | h'
    · rw [← h', e]
    · rw [← e]
      exact (zigHeight_gt_of_mem h' (by norm_num) h).le
  · have e : zigHeight (17 / 24) = 5 / 12 := by
      rw [zigHeight_of_ge (by norm_num)]
      norm_num
    rcases eq_or_lt_of_le hr.2 with h' | h'
    · rw [h', e]
    · rw [← e]
      exact (zigHeight_lt_of_ge h' h).le

/-- The framing of the zigzag of a point framed by the first coordinate direction is this
direction, at all parameters. -/
theorem zigFrame_one_zero (r : ℝ) : zigFrame (1, 0) r = (1, 0, 0) := by
  simp [zigFrame]

/-! ### The framings of the two turned ribbons -/

/-- The framing, at the height `z`, of the ribbon with a full turn in the middle one of three
layers, moved into a strip of width `1 / 3`: the first coordinate direction turned by the
angle of the full turn, up to a positive factor. -/
def turnFrame (z : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (Block.turnAngle (4 * z - 1)), Real.sin (Block.turnAngle (4 * z - 1)) / 3, 0)

/-- The framing, at the height `z`, of the ribbon with a reversed full turn in the middle one
of three layers, moved into a strip of width `1 / 3`. -/
def turnFrameRev (z : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (Block.turnAngle (2 - 4 * z)), Real.sin (Block.turnAngle (2 - 4 * z)) / 3, 0)

/-- Below the turn the framing of the ribbon with a full turn is the first coordinate
direction. -/
theorem turnFrame_of_le {z : ℝ} (h : z ≤ 13 / 36) : turnFrame z = (1, 0, 0) := by
  rw [turnFrame, Block.turnAngle_of_le (by linarith)]
  simp

/-- Above the turn the framing of the ribbon with a full turn is the first coordinate
direction. -/
theorem turnFrame_of_ge {z : ℝ} (h : 7 / 18 ≤ z) : turnFrame z = (1, 0, 0) := by
  rw [turnFrame, Block.turnAngle_of_ge (by linarith)]
  simp

/-- Below the turn the framing of the ribbon with a reversed full turn is the first coordinate
direction. -/
theorem turnFrameRev_of_le {z : ℝ} (h : z ≤ 13 / 36) : turnFrameRev z = (1, 0, 0) := by
  rw [turnFrameRev, Block.turnAngle_of_ge (by linarith)]
  simp

/-- Above the turn the framing of the ribbon with a reversed full turn is the first coordinate
direction. -/
theorem turnFrameRev_of_ge {z : ℝ} (h : 7 / 18 ≤ z) : turnFrameRev z = (1, 0, 0) := by
  rw [turnFrameRev, Block.turnAngle_of_le (by linarith)]
  simp

/-- The first coordinate direction carried along a full turn. -/
theorem Block.fullTurn_lin_one_zero (t : ℝ) :
    (Block.fullTurn t).lin (1, 0) =
      (Block.turnScale t * Real.cos (Block.turnAngle t),
        Block.turnScale t * Real.sin (Block.turnAngle t)) := by
  rw [Block.fullTurn_eq_spin]
  ext <;> simp [Block.spin, Block.lin_fst, Block.lin_snd]

/-! ### The three layers -/

/-- The lower layer of the twisted zigzag over the centre point, retracted twice to the lower
half of the cube: the vertical ribbon in the first strip up to the height `1 / 4`, the turn of
the arc, and the two legs of the arc, which are vertical ribbons in the second and third
strips between the heights `5 / 24` and `1 / 4`. -/
theorem Boundary.zigzagTwistFigure_lower {P : Boundary C} {X : C} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (c c' : ℝ) :
    ((P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
          (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds)).map
        (squeeze false)).map (squeeze false) =
      curveFigureOn (Icc 0 (1 / 4)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
          (-outward d) X ⊔
        (curveFigureOn (Icc (5 / 24) (1 / 4)) (fun z => (1 / 2, 1 / 2, z)) turnFrame
            (outward d) X ⊔
          curveFigureOn (Icc (13 / 24) (17 / 24))
            (fun r => squeeze false (zigStrand true c c' (1 / 2, 1 / 2) r)) (fun _ => (1, 0, 0))
            (-outward d) X ⊔
          curveFigureOn (Icc (5 / 24) (1 / 4)) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev
            (-outward d) X) := by
  have hZ : Differentiable ℝ (zigStrand true c c' (1 / 2, 1 / 2)) :=
    (contDiff_zigStrand true c c' _).differentiable (by simp)
  have hQ : Differentiable ℝ (squeeze false ∘ zigStrand true c c' (1 / 2, 1 / 2)) :=
    ((contDiff_squeeze false).differentiable (by simp)).comp hZ
  have hhalf : Differentiable ℝ fun t : ℝ => t / 2 := by fun_prop
  have hhalf' : ∀ z : ℝ, 0 < deriv (fun t : ℝ => t / 2) z := fun z => by
    rw [deriv_div_const, deriv_id'']
    norm_num
  have hI : Icc (0 : ℝ) (1 / 4) ∪ Icc (1 / 2) (3 / 4) = Icc 0 (1 / 4) ∪
      (Icc (1 / 2) (13 / 24) ∪ Icc (13 / 24) (17 / 24) ∪ Icc (17 / 24) (3 / 4)) := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [Boundary.zigzagFigure_mirror_lower, hP, iSup_singleton,
    curveFigureOn_map_squeeze false hZ]
  simp only [zigFrame_one_zero, zero_div]
  rw [hI, curveFigureOn_union, curveFigureOn_union, curveFigureOn_union]
  congr 1
  · exact curveFigureOn_vertical_up hhalf hhalf' (by norm_num) hQ (x := 1 / 2) (y := 1 / 6)
      (α := 2) (β := 0) (by norm_num)
      (fun r hr => by
        rw [Function.comp_apply, zigStrand_centre_of_le c c' (by linarith [hr.2])]
        simp [squeeze, level])
      (lam := fun _ => 1) (fun _ _ => one_pos) (fun r _ => by simp) (by norm_num)
      (by norm_num) _ X
  · congr 1
    · congr 1
      have h := curveFigureOn_vertical_down hhalf hhalf' (a := 1 / 2) (b := 13 / 24)
        (by norm_num) hQ (x := 1 / 2) (y := 1 / 2) (α := -2) (β := 3 / 2) (by norm_num)
        (fun r hr => by
          rw [Function.comp_apply,
            zigStrand_centre_of_mem c c' ⟨by linarith [hr.1], hr.2⟩]
          simp [squeeze, level])
        (f := turnFrame) (lam := fun _ => 1) (fun _ _ => one_pos)
        (N := fun _ => (1, 0, 0))
        (fun r hr => by
          have e : turnFrame ((fun t : ℝ => t / 2) (-2 * r + 3 / 2)) = (1, 0, 0) :=
            turnFrame_of_le (by
              show (-2 * r + 3 / 2) / 2 ≤ 13 / 36
              linarith [hr.1])
          rw [e]
          simp)
        (u := 5 / 24) (w := 1 / 4) (by norm_num) (by norm_num) (-outward d) X
      rw [neg_neg] at h
      exact h
    · exact curveFigureOn_vertical_up hhalf hhalf' (a := 17 / 24) (b := 3 / 4) (by norm_num)
        hQ (x := 1 / 2) (y := 5 / 6) (α := 2) (β := -1) (by norm_num)
        (fun r hr => by
          rw [Function.comp_apply, zigStrand_centre_of_ge c c' hr.1]
          simp [squeeze, level])
        (f := turnFrameRev) (lam := fun _ => 1) (fun _ _ => one_pos)
        (fun r hr => by
          have e : turnFrameRev ((fun t : ℝ => t / 2) (2 * r + -1)) = (1, 0, 0) :=
            turnFrameRev_of_le (by
              show (2 * r + -1) / 2 ≤ 13 / 36
              linarith [hr.2])
          rw [e]
          simp)
        (by norm_num) (by norm_num) _ X

/-- The upper layer of the twisted zigzag over the centre point, retracted to the upper half of
the cube: the two legs of the arc, which are vertical ribbons in the first and second strips
between the heights `1 / 2` and `7 / 12`, the turn of the arc, and the vertical ribbon in the
third strip from the height `1 / 2` on. -/
theorem Boundary.zigzagTwistFigure_upper {P : Boundary C} {X : C} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (c c' : ℝ) :
    ((P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
        P.dual.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze true) =
      curveFigureOn (Icc (1 / 2) (7 / 12)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
            (-outward d) X ⊔
          curveFigureOn (Icc (7 / 24) (11 / 24)) (zigStrand true c c' (1 / 2, 1 / 2))
            (fun _ => (1, 0, 0)) (-outward d) X ⊔
          curveFigureOn (Icc (1 / 2) (7 / 12)) (fun z => (1 / 2, 1 / 2, z)) turnFrame
            (outward d) X ⊔
        curveFigureOn (Icc (1 / 2) 1) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev (-outward d)
          X := by
  have hZ : Differentiable ℝ (zigStrand true c c' (1 / 2, 1 / 2)) :=
    (contDiff_zigStrand true c c' _).differentiable (by simp)
  have hid' : ∀ z : ℝ, 0 < deriv (id : ℝ → ℝ) z := fun z => by
    rw [deriv_id]
    exact one_pos
  have hI : Icc (1 / 4 : ℝ) (1 / 2) ∪ Icc (3 / 4) 1 =
      Icc (1 / 4) (7 / 24) ∪ Icc (7 / 24) (11 / 24) ∪ Icc (11 / 24) (1 / 2) ∪ Icc (3 / 4) 1 := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hF : zigFrame (1, 0) = fun _ => (1, 0, 0) := funext zigFrame_one_zero
  rw [Boundary.zigzagFigure_mirror_upper, hP, iSup_singleton]
  simp only [hF]
  rw [hI, curveFigureOn_union, curveFigureOn_union, curveFigureOn_union]
  congr 1
  · congr 1
    · congr 1
      exact curveFigureOn_vertical_up (g := id) differentiable_id hid' (a := 1 / 4)
        (b := 7 / 24) (by norm_num) hZ (x := 1 / 2) (y := 1 / 6) (α := 2) (β := 0)
        (by norm_num) (fun r hr => zigStrand_centre_of_le c c' hr.2) (lam := fun _ => 1)
        (fun _ _ => one_pos) (fun r _ => by simp) (by norm_num) (by norm_num) _ X
    · have h := curveFigureOn_vertical_down (g := id) differentiable_id hid' (a := 11 / 24)
        (b := 1 / 2) (by norm_num) hZ (x := 1 / 2) (y := 1 / 2) (α := -2) (β := 3 / 2)
        (by norm_num)
        (fun r hr => zigStrand_centre_of_mem c c' ⟨hr.1, by linarith [hr.2]⟩)
        (f := turnFrame) (lam := fun _ => 1) (fun _ _ => one_pos)
        (N := fun _ => (1, 0, 0))
        (fun r hr => by
          have e : turnFrame (id (-2 * r + 3 / 2)) = (1, 0, 0) :=
            turnFrame_of_ge (by
              show 7 / 18 ≤ -2 * r + 3 / 2
              linarith [hr.2])
          rw [e]
          simp)
        (u := 1 / 2) (w := 7 / 12) (by norm_num) (by norm_num) (-outward d) X
      rw [neg_neg] at h
      exact h
  · exact curveFigureOn_vertical_up (g := id) differentiable_id hid' (a := 3 / 4) (b := 1)
      (by norm_num) hZ (x := 1 / 2) (y := 5 / 6) (α := 2) (β := -1) (by norm_num)
      (fun r hr => zigStrand_centre_of_ge c c' (by linarith [hr.1])) (f := turnFrameRev)
      (lam := fun _ => 1) (fun _ _ => one_pos)
      (fun r hr => by
        have e : turnFrameRev (id (2 * r + -1)) = (1, 0, 0) :=
          turnFrameRev_of_ge (by
            show 7 / 18 ≤ 2 * r + -1
            linarith [hr.1])
        rw [e]
        simp)
      (by norm_num) (by norm_num) _ X

/-- The middle layer of the twisted zigzag over the centre point, retracted to the upper half
and then to the lower half of the cube: three vertical ribbons between the heights `1 / 4` and
`1 / 2`, one in each strip, the second with a full turn and the third with the reversed full
turn. -/
theorem Boundary.zigzagTwistFigure_middle {P : Boundary C} {X : C} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) :
    ((P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
            (P.tubeFigure Block.fullTurn).map (Block.tube fun _ => Block.mThird) ⊔
          (P.dual.tubeFigure fun t => Block.fullTurn (1 - t)).map
            (Block.tube fun _ => Block.rThird)).map (squeeze true)).map (squeeze false) =
      curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
            (-outward d) X ⊔
          curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => (1 / 2, 1 / 2, z)) turnFrame
            (outward d) X ⊔
        curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev
          (-outward d) X := by
  have hd : P.dual.pts = {((1 / 2, 1 / 2), (1, 0), X, !d)} := by
    show (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => (a.1, a.2.1, a.2.2.1, !a.2.2.2)) '' P.pts = _
    rw [hP, image_singleton]
  have ho : outward (!d) = -outward d := by cases d <;> simp [outward]
  have e1 : P.dual.cylinder =
      curveFigure (fun τ => (1 / 2, 1 / 2, τ)) (fun _ => (1, 0, 0)) (-outward d) X := by
    rw [Boundary.cylinder_eq_iSup_curveFigure, hd, iSup_singleton, ho]
  have e2 : P.tubeFigure Block.fullTurn = curveFigure (fun τ => (1 / 2, 1 / 2, τ))
      (fun τ => (Block.turnScale τ * Real.cos (Block.turnAngle τ),
        Block.turnScale τ * Real.sin (Block.turnAngle τ), 0)) (outward d) X := by
    rw [Boundary.tubeFigure_eq_iSup_curveFigure P Block.contDiff_fullTurn, hP, iSup_singleton]
    simp only [Block.fullTurn_app_centre, Block.fullTurn_lin_one_zero]
  have e3 : (P.dual.tubeFigure fun t => Block.fullTurn (1 - t)) =
      curveFigure (fun τ => (1 / 2, 1 / 2, τ))
        (fun τ => (Block.turnScale (1 - τ) * Real.cos (Block.turnAngle (1 - τ)),
          Block.turnScale (1 - τ) * Real.sin (Block.turnAngle (1 - τ)), 0)) (-outward d) X := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => Block.fullTurn (1 - t) :=
      Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id)
    rw [Boundary.tubeFigure_eq_iSup_curveFigure P.dual hc, hd, iSup_singleton, ho]
    simp only [Block.fullTurn_app_centre, Block.fullTurn_lin_one_zero]
  have a1 : Block.lThird.app (1 / 2, 1 / 2) = (1 / 2, 1 / 6) := by
    rw [Block.lThird, Block.app_rect]
    norm_num
  have a2 : Block.mThird.app (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := by
    rw [Block.mThird, Block.app_rect]
    norm_num
  have a3 : Block.rThird.app (1 / 2, 1 / 2) = (1 / 2, 5 / 6) := by
    rw [Block.rThird, Block.app_rect]
    norm_num
  rw [Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup, e1, e2, e3]
  congr 1
  · congr 1
    · have h := curveFigure_line_map_tube_middle Block.lThird (1 / 2) (1 / 2)
        (N := fun _ => (1, 0, 0)) (f := fun _ => (1, 0, 0)) (lam := fun _ => 1)
        (fun _ _ => one_pos)
        (fun s _ => by
          rw [Block.lThird, Block.lin_rect]
          simp)
        (-outward d) X
      rw [a1] at h
      exact h
    · have h := curveFigure_line_map_tube_middle Block.mThird (1 / 2) (1 / 2)
        (N := fun τ => (Block.turnScale τ * Real.cos (Block.turnAngle τ),
          Block.turnScale τ * Real.sin (Block.turnAngle τ), 0)) (f := turnFrame)
        (lam := Block.turnScale)
        (fun s _ => lt_of_lt_of_le (by norm_num) (Block.turnScale_mem s).1)
        (fun s _ => by
          have e : 4 * (1 / 4 * s + 1 / 4) - 1 = s := by ring
          simp only [Block.mThird, Block.lin_rect, turnFrame, e]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp
          · simp
            ring
          · simp)
        (outward d) X
      rw [a2] at h
      exact h
  · have h := curveFigure_line_map_tube_middle Block.rThird (1 / 2) (1 / 2)
      (N := fun τ => (Block.turnScale (1 - τ) * Real.cos (Block.turnAngle (1 - τ)),
        Block.turnScale (1 - τ) * Real.sin (Block.turnAngle (1 - τ)), 0)) (f := turnFrameRev)
      (lam := fun s => Block.turnScale (1 - s))
      (fun s _ => lt_of_lt_of_le (by norm_num) (Block.turnScale_mem _).1)
      (fun s _ => by
        have e : 2 - 4 * (1 / 4 * s + 1 / 4) = 1 - s := by ring
        simp only [Block.rThird, Block.lin_rect, turnFrameRev, e]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · simp
          ring
        · simp)
      (-outward d) X
    rw [a3] at h
    exact h

/-! ### The curve -/

/-- The ribbon along the reflected zigzag over the centre of the square, with its heights
changed by `h` and framed by `ν`, cut into five pieces: three vertical ribbons, one in each
strip, and the turns of the two arcs. Here `h` is the identity on the heights of the first
turn and halves the heights of the second turn, and `ν` is the first coordinate direction up
to the end of the first turn and on the second turn, and turns with the two full turns on the
second and third vertical ribbons. -/
theorem curveFigure_heightMap_zigStrand_centre (c c' : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hd : ∀ z, 0 < deriv h z) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hlow : ∀ z ∈ Icc (1 / 4 : ℝ) (5 / 12), h z = z / 2)
    (hhigh : ∀ z ∈ Icc (7 / 12 : ℝ) (3 / 4), h z = z) {ν : ℝ → ℝ × ℝ × ℝ}
    (hν₁ : ∀ r ∈ Icc (0 : ℝ) (11 / 24), ν r = (1, 0, 0))
    (hν₂ : ∀ r ∈ Icc (11 / 24 : ℝ) (13 / 24), ν r = turnFrame (h (3 / 2 - 2 * r)))
    (hν₃ : ∀ r ∈ Icc (13 / 24 : ℝ) (17 / 24), ν r = (1, 0, 0))
    (hν₄ : ∀ r ∈ Icc (17 / 24 : ℝ) 1, ν r = turnFrameRev (h (2 * r - 1))) (σ : ℝ) (X : C) :
    curveFigure (fun r => heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r)) ν σ X =
      curveFigureOn (Icc 0 (7 / 12)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0)) σ X ⊔
              curveFigureOn (Icc (7 / 24) (11 / 24)) (zigStrand true c c' (1 / 2, 1 / 2))
                (fun _ => (1, 0, 0)) σ X ⊔
            curveFigureOn (Icc (5 / 24) (7 / 12)) (fun z => (1 / 2, 1 / 2, z)) turnFrame (-σ)
              X ⊔
          curveFigureOn (Icc (13 / 24) (17 / 24))
            (fun r => squeeze false (zigStrand true c c' (1 / 2, 1 / 2) r)) (fun _ => (1, 0, 0))
            σ X ⊔
        curveFigureOn (Icc (5 / 24) 1) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev σ X := by
  have hZ : Differentiable ℝ (zigStrand true c c' (1 / 2, 1 / 2)) :=
    (contDiff_zigStrand true c c' _).differentiable (by simp)
  have hG : Differentiable ℝ fun r => heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r) :=
    fun r => (hasFDerivAt_heightMap (hh _)).differentiableAt.comp r (hZ r)
  have hQ : Differentiable ℝ fun r => squeeze false (zigStrand true c c' (1 / 2, 1 / 2) r) :=
    ((contDiff_squeeze false).differentiable (by simp)).comp hZ
  have h5 : h (5 / 12) = 5 / 24 := by
    rw [hlow _ ⟨by norm_num, le_rfl⟩]
    norm_num
  have h7 : h (7 / 12) = 7 / 12 := hhigh _ ⟨le_rfl, by norm_num⟩
  have hI : Icc (0 : ℝ) 1 = Icc 0 (7 / 24) ∪ Icc (7 / 24) (11 / 24) ∪ Icc (11 / 24) (13 / 24) ∪
      Icc (13 / 24) (17 / 24) ∪ Icc (17 / 24) 1 := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [curveFigure, hI, curveFigureOn_union, curveFigureOn_union, curveFigureOn_union,
    curveFigureOn_union]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact curveFigureOn_vertical_up hh hd (a := 0) (b := 7 / 24) (by norm_num) hG
            (x := 1 / 2) (y := 1 / 6) (α := 2) (β := 0) (by norm_num)
            (fun r hr => by
              show heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r) = _
              rw [zigStrand_centre_of_le c c' hr.2]
              rfl)
            (lam := fun _ => 1) (fun _ _ => one_pos)
            (fun r hr => by
              rw [hν₁ r ⟨hr.1, by linarith [hr.2]⟩]
              simp)
            (by norm_num [h0]) (by norm_num [h7]) σ X
        · exact curveFigureOn_congr (by norm_num) hG hZ
            (fun r hr => by
              show heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r) = _
              exact Prod.ext rfl (Prod.ext rfl (hhigh _ (zigHeight_mem_of_mem_cup hr))))
            (fun r hr => hν₁ r ⟨by linarith [hr.1], hr.2⟩) σ X
      · exact curveFigureOn_vertical_down hh hd (a := 11 / 24) (b := 13 / 24) (by norm_num) hG
          (x := 1 / 2) (y := 1 / 2) (α := -2) (β := 3 / 2) (by norm_num)
          (fun r hr => by
            show heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r) = _
            rw [zigStrand_centre_of_mem c c' hr]
            rfl)
          (lam := fun _ => 1) (fun _ _ => one_pos)
          (fun r hr => by
            rw [hν₂ r hr, show (-2 * r + 3 / 2 : ℝ) = 3 / 2 - 2 * r by ring]
            simp)
          (by norm_num [h5]) (by norm_num [h7]) σ X
    · exact curveFigureOn_congr (by norm_num) hG hQ
        (fun r hr => by
          show heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r) =
            squeeze false (zigStrand true c c' (1 / 2, 1 / 2) r)
          refine Prod.ext rfl (Prod.ext rfl ?_)
          show h (zigHeight r) = (level false + zigHeight r) / 2
          rw [hlow _ (zigHeight_mem_of_mem_cap hr)]
          simp [level])
        (fun r hr => hν₃ r hr) σ X
  · exact curveFigureOn_vertical_up hh hd (a := 17 / 24) (b := 1) (by norm_num) hG
      (x := 1 / 2) (y := 5 / 6) (α := 2) (β := -1) (by norm_num)
      (fun r hr => by
        show heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r) = _
        rw [zigStrand_centre_of_ge c c' hr.1]
        rfl)
      (lam := fun _ => 1) (fun _ _ => one_pos)
      (fun r hr => by
        rw [hν₄ r hr, show (2 * r + -1 : ℝ) = 2 * r - 1 by ring]
        simp)
      (by norm_num [h5]) (by norm_num [h1]) σ X

/-! ### The figure of the stack -/

/-- **The figure of the twisted zigzag over the centre point.** Let the object `P` have the
single point at the centre of the square, framed by the first coordinate direction. Stack
three layers: below, the vertical ribbon over the dual of `P` in the strip `y < 1 / 3` beside
the arc over `P` with its ends on the top, pushed by `c`, in the strip `1 / 3 < y`; in the
middle, the vertical ribbon over the dual of `P` in the first strip, the ribbon over `P` with
a full turn in the second strip and the ribbon over the dual of `P` with the reversed full
turn in the third strip; above, the arc over `P` with its ends on the bottom, pushed by `c'`,
in the strip `y < 2 / 3`, beside the vertical ribbon over the dual of `P` in the strip
`2 / 3 < y`. The figure of the stack of the first two layers below the third is the figure of
the single ribbon along the reflected zigzag over the centre of the square with its heights
changed by `h`, framed by `ν`, if `h` is a differentiable increasing function that fixes `0`
and `1`, is the identity on `[7 / 12, 3 / 4]` and the halving on `[1 / 4, 5 / 12]`, and `ν` is
the first coordinate direction except on the descending part of the curve, where it turns
with the full turn, and on the last ascending part, where it turns with the reversed full
turn. -/
theorem Boundary.zigzagTwistFigure_eq {P : Boundary C} {X : C} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (c c' : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hd : ∀ z, 0 < deriv h z) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hlow : ∀ z ∈ Icc (1 / 4 : ℝ) (5 / 12), h z = z / 2)
    (hhigh : ∀ z ∈ Icc (7 / 12 : ℝ) (3 / 4), h z = z) {ν : ℝ → ℝ × ℝ × ℝ}
    (hν₁ : ∀ r ∈ Icc (0 : ℝ) (11 / 24), ν r = (1, 0, 0))
    (hν₂ : ∀ r ∈ Icc (11 / 24 : ℝ) (13 / 24),
      ν r = (Real.cos (Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1)),
        Real.sin (Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1)) / 3, 0))
    (hν₃ : ∀ r ∈ Icc (13 / 24 : ℝ) (17 / 24), ν r = (1, 0, 0))
    (hν₄ : ∀ r ∈ Icc (17 / 24 : ℝ) 1,
      ν r = (Real.cos (Block.turnAngle (2 - 4 * h (2 * r - 1))),
        Real.sin (Block.turnAngle (2 - 4 * h (2 * r - 1))) / 3, 0)) :
    ((P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
            (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds)).map
          (squeeze false) ⊔
        (P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
            (P.tubeFigure Block.fullTurn).map (Block.tube fun _ => Block.mThird) ⊔
          (P.dual.tubeFigure fun t => Block.fullTurn (1 - t)).map
            (Block.tube fun _ => Block.rThird)).map (squeeze true)).map (squeeze false) ⊔
      ((P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
        P.dual.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze true) =
    curveFigure (fun r => heightMap h (zigStrand true c c' (1 / 2, 1 / 2) r)) ν (-outward d)
      X := by
  have sL : curveFigureOn (Icc 0 (7 / 12)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
      (-outward d) X =
      curveFigureOn (Icc 0 (1 / 4)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
          (-outward d) X ⊔
        curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
          (-outward d) X ⊔
        curveFigureOn (Icc (1 / 2) (7 / 12)) (fun z => (1 / 2, 1 / 6, z)) (fun _ => (1, 0, 0))
          (-outward d) X := by
    rw [← curveFigureOn_union, ← curveFigureOn_union,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have sM : curveFigureOn (Icc (5 / 24) (7 / 12)) (fun z => (1 / 2, 1 / 2, z)) turnFrame
      (outward d) X =
      curveFigureOn (Icc (5 / 24) (1 / 4)) (fun z => (1 / 2, 1 / 2, z)) turnFrame (outward d)
          X ⊔
        curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => (1 / 2, 1 / 2, z)) turnFrame (outward d)
          X ⊔
        curveFigureOn (Icc (1 / 2) (7 / 12)) (fun z => (1 / 2, 1 / 2, z)) turnFrame (outward d)
          X := by
    rw [← curveFigureOn_union, ← curveFigureOn_union,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have sR : curveFigureOn (Icc (5 / 24) 1) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev
      (-outward d) X =
      curveFigureOn (Icc (5 / 24) (1 / 4)) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev
          (-outward d) X ⊔
        curveFigureOn (Icc (1 / 4) (1 / 2)) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev
          (-outward d) X ⊔
        curveFigureOn (Icc (1 / 2) 1) (fun z => (1 / 2, 5 / 6, z)) turnFrameRev (-outward d)
          X := by
    rw [← curveFigureOn_union, ← curveFigureOn_union,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [Figure.map_sup, Boundary.zigzagTwistFigure_lower hP c c',
    Boundary.zigzagTwistFigure_middle hP, Boundary.zigzagTwistFigure_upper hP c c',
    curveFigure_heightMap_zigStrand_centre c c' hh hd h0 h1 hlow hhigh hν₁ hν₂ hν₃ hν₄
      (-outward d) X, neg_neg, sL, sM, sR]
  ac_rfl

end RibbonGraphB

end
