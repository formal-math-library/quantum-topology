/-
The drawing of a coupon with legs is the figure of a ribbon diagram over the square.
-/
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# Coupons with legs are drawn by ribbon diagrams

The figure drawn by an expression in elementary graphs (`RibbonDiagramB.figure`) is known to be
the figure of a ribbon diagram over the square when every coupon of the expression is
(`RibbonDiagramB.isDrawn_of_couponsDrawn`).  This file shows that the figure of every coupon,
with any number of legs, is the figure of a ribbon diagram: the legs and the square are assembled
into a diagram with one coupon, whose ribbons are the legs.  Hence every expression is drawn.

## Main results

* `RibbonDiagramB.isDrawn_coupon`: a coupon between two rows is drawn by a ribbon diagram.
* `RibbonDiagramB.isDrawn`: every expression in elementary graphs is drawn by a ribbon diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The legs -/

/-- The sideways progress of a leg of a coupon at the parameter `s`: it goes from `0` to `1`
along a leg below the coupon and from `1` to `0` along a leg above it, and is constant near
both ends. -/
def legStep (top : Bool) (s : ℝ) : ℝ :=
  if top then 1 - smoothStep (1 / 3) (2 / 3) s else smoothStep (1 / 3) (2 / 3) s

theorem leg_apply (top : Bool) (y s : ℝ) :
    leg top y s = (1 / 2, y + legStep top s * (1 / 4 - y / 2), (if top then 2 / 3 else 0) + s / 3) :=
  rfl

theorem legStep_nonneg (top : Bool) (s : ℝ) : 0 ≤ legStep top s := by
  cases top
  · exact smoothStep_nonneg _ _ _
  · simp only [legStep, if_true]
    linarith [smoothStep_le_one (1 / 3) (2 / 3) s]

theorem legStep_le_one (top : Bool) (s : ℝ) : legStep top s ≤ 1 := by
  cases top
  · exact smoothStep_le_one _ _ _
  · simp only [legStep, if_true]
    linarith [smoothStep_nonneg (1 / 3) (2 / 3) s]

theorem contDiff_legStep (top : Bool) : ContDiff ℝ ∞ (legStep top) := by
  cases top
  · exact contDiff_smoothStep _ _
  · exact contDiff_const.sub (contDiff_smoothStep _ _)

/-- Near its free end a leg has made no sideways progress. -/
theorem legStep_of_free (top : Bool) {s : ℝ} (h : if top then 2 / 3 ≤ s else s ≤ 1 / 3) :
    legStep top s = 0 := by
  cases top
  · exact smoothStep_of_le (by norm_num) h
  · simp only [legStep, if_true]
    rw [smoothStep_of_ge (by norm_num) h, sub_self]

/-- Near the coupon a leg has made all its sideways progress. -/
theorem legStep_of_attached (top : Bool) {s : ℝ} (h : if top then s ≤ 1 / 3 else 2 / 3 ≤ s) :
    legStep top s = 1 := by
  cases top
  · exact smoothStep_of_ge (by norm_num) h
  · simp only [legStep, if_true]
    rw [smoothStep_of_le (by norm_num) h, sub_zero]

/-- The sideways progress of a leg is stationary outside the middle third of the leg. -/
theorem deriv_legStep_of_not_mem (top : Bool) {s : ℝ} (h : s < 1 / 3 ∨ 2 / 3 < s) :
    deriv (legStep top) s = 0 := by
  have h0 : deriv (smoothStep (1 / 3) (2 / 3)) s = 0 := by
    rcases h with h | h
    · exact deriv_smoothStep_of_lt (by norm_num) h
    · exact deriv_smoothStep_of_gt (by norm_num) h
  cases top
  · exact h0
  · have : legStep true = fun s => 1 - smoothStep (1 / 3) (2 / 3) s := rfl
    rw [this, deriv_const_sub, h0, neg_zero]

theorem contDiff_leg (top : Bool) (y : ℝ) : ContDiff ℝ ∞ (leg top y) := by
  have h := contDiff_legStep top
  unfold leg
  exact contDiff_const.prodMk (((contDiff_const.add (h.mul contDiff_const))).prodMk
    (contDiff_const.add (contDiff_id.div_const _)))

/-- The velocity of a leg of a coupon. -/
theorem hasDerivAt_leg (top : Bool) (y s : ℝ) :
    HasDerivAt (leg top y) ((0 : ℝ), deriv (legStep top) s * (1 / 4 - y / 2), (1 / 3 : ℝ)) s := by
  have h1 : HasDerivAt (legStep top) (deriv (legStep top) s) s :=
    ((contDiff_legStep top).differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (fun s => y + legStep top s * (1 / 4 - y / 2))
      (deriv (legStep top) s * (1 / 4 - y / 2)) s := by
    simpa using (h1.mul_const (1 / 4 - y / 2)).const_add y
  have h3 : HasDerivAt (fun s : ℝ => (if top then (2 / 3 : ℝ) else 0) + s / 3) (1 / 3 : ℝ) s := by
    simpa using ((hasDerivAt_id s).div_const 3).const_add (if top then (2 / 3 : ℝ) else 0)
  exact (hasDerivAt_const s (1 / 2 : ℝ)).prodMk (h2.prodMk h3)

theorem deriv_leg (top : Bool) (y s : ℝ) :
    deriv (leg top y) s = ((0 : ℝ), deriv (legStep top) s * (1 / 4 - y / 2), (1 / 3 : ℝ)) :=
  (hasDerivAt_leg top y s).deriv

/-- The second coordinate of a point of a leg over a point of the open interval lies in the
open interval. -/
theorem leg_snd_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (top : Bool) (s : ℝ) :
    (leg top y s).2.1 ∈ Ioo (0 : ℝ) 1 := by
  have h0 := legStep_nonneg top s
  have h1 := legStep_le_one top s
  have e : (leg top y s).2.1 = y * (1 - legStep top s / 2) + legStep top s / 4 := by
    rw [leg_apply]
    ring
  rw [e]
  constructor
  · have : 0 < y * (1 - legStep top s / 2) := mul_pos hy.1 (by linarith)
    linarith
  · have : y * (1 - legStep top s / 2) < 1 * (1 - legStep top s / 2) :=
      mul_lt_mul_of_pos_right hy.2 (by linarith)
    linarith

/-- Legs on the same side of a coupon over different points are disjoint, and a point of a leg
determines its parameter. -/
theorem leg_injective {top : Bool} {y y' s s' : ℝ} (h : leg top y s = leg top y' s') :
    y = y' ∧ s = s' := by
  rw [leg_apply, leg_apply] at h
  have h3 : (if top then (2 / 3 : ℝ) else 0) + s / 3 = (if top then (2 / 3 : ℝ) else 0) + s' / 3 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hs : s = s' := by linarith
  subst hs
  have h2 : y + legStep top s * (1 / 4 - y / 2) = y' + legStep top s * (1 / 4 - y' / 2) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h1 := legStep_le_one top s
  have : (y - y') * (1 - legStep top s / 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨by linarith, rfl⟩
  · exfalso
    linarith

/-! ### The points of a row -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a row do not move the first coordinate. -/
theorem fst_of_mem_places (X : FreeMonoidalCategory (C × Bool)) :
    ∀ m ∈ places X, m.1.1 = 0 ∧ m.2.1.1 = 1 := by
  induction X with
  | of a =>
    intro m hm
    rw [places, List.mem_singleton] at hm
    rw [hm]
    exact ⟨rfl, rfl⟩
  | unit =>
    intro m hm
    simp [places] at hm
  | tensor X Y ihX ihY =>
    intro m hm
    rw [places, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩
    · obtain ⟨h1, h2⟩ := ihX m' hm'
      obtain ⟨h3, -⟩ := isRect_of_mem_places X m' hm'
      simp only [Block.comp, Block.app_fst, Block.lin_fst, Block.lHalf, Block.rect, h1, h2, h3]
      norm_num
    · obtain ⟨h1, h2⟩ := ihY m' hm'
      obtain ⟨h3, -⟩ := isRect_of_mem_places Y m' hm'
      simp only [Block.comp, Block.app_fst, Block.lin_fst, Block.rHalf, Block.rect, h1, h2, h3]
      norm_num

variable (X : FreeMonoidalCategory (C × Bool))

/-- The `j`-th entry of a row of signed colours. -/
def rowEnd (j : Fin (ends X).length) : C × Bool :=
  (ends X)[j.1]

/-- The second coordinate of the `j`-th point of the boundary of a row. -/
def rowY (j : Fin (ends X).length) : ℝ :=
  (((places X)[j.1]'(by rw [length_places]; exact j.2)).app (1 / 2, 1 / 2)).2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The centre of a place of a row, and the framing of its point. -/
theorem app_lin_of_mem_places {m : Block} (hm : m ∈ places X) :
    m.app (1 / 2, 1 / 2) = (1 / 2, m.1.2 + m.2.2.2 / 2) ∧ m.lin (1, 0) = (1, 0) := by
  obtain ⟨h1, h2⟩ := fst_of_mem_places X m hm
  obtain ⟨h3, h4, -⟩ := isRect_of_mem_places X m hm
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · rw [Block.app_fst, h1, h2, h4]
    norm_num
  · rw [Block.app_snd, h3]
    ring
  · rw [Block.lin_fst, h2]
    norm_num
  · rw [Block.lin_snd, h3]
    norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rowY_eq (j : Fin (ends X).length) :
    rowY X j = ((places X)[j.1]'(by rw [length_places]; exact j.2)).1.2 +
      ((places X)[j.1]'(by rw [length_places]; exact j.2)).2.2.2 / 2 := by
  unfold rowY
  rw [(app_lin_of_mem_places X (List.getElem_mem _)).1]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the boundary of a row lie over the open interval. -/
theorem rowY_mem (j : Fin (ends X).length) : rowY X j ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, -, -, h4, -, -, h7, h8⟩ := isRect_of_mem_places X
    ((places X)[j.1]'(by rw [length_places]; exact j.2)) (List.getElem_mem _)
  rw [rowY_eq]
  constructor <;> linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the boundary of a row follow each other in the second coordinate. -/
theorem strictMono_rowY : StrictMono (rowY X) := by
  intro i j hij
  have hi : i.1 < (places X).length := by rw [length_places]; exact i.2
  have hj : j.1 < (places X).length := by rw [length_places]; exact j.2
  have h := List.pairwise_iff_getElem.1 (pairwise_places X) i.1 j.1 hi hj hij
  obtain ⟨-, -, -, h4, -⟩ := isRect_of_mem_places X _ (List.getElem_mem hi)
  obtain ⟨-, -, -, h4', -⟩ := isRect_of_mem_places X _ (List.getElem_mem hj)
  rw [rowY_eq, rowY_eq]
  unfold Block.YBelow at h
  linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The point of an entry of a row, moved to its place. -/
theorem movePt_of_mem_places {m : Block} (hm : m ∈ places X) (a : C × Bool) :
    Boundary.movePt m ((1 / 2, 1 / 2), (1, 0), a.1, a.2) =
      ((1 / 2, (m.app (1 / 2, 1 / 2)).2), (1, 0), a.1, a.2) := by
  obtain ⟨h1, h2⟩ := app_lin_of_mem_places X hm
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext h2 rfl)
  show (m.app (1 / 2, 1 / 2)).1 = 1 / 2
  rw [h1]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the boundary of a row: the `j`-th one lies at `(1 / 2, rowY X j)`, is framed
by the first coordinate direction, and has the colour and the sign of the `j`-th entry. -/
theorem mem_boundary_pts_iff {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (boundary X).pts ↔
      ∃ j, a = ((1 / 2, rowY X j), (1, 0), (rowEnd X j).1, (rowEnd X j).2) := by
  rw [boundary_pts_eq]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨z, hz, b, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hb' : b = ((1 / 2, 1 / 2), (1, 0), _, _) := hb
    subst hb'
    have hi' : i < (ends X).length := by
      rw [List.length_zip, length_places, min_self] at hi
      exact hi
    have hp : i < (places X).length := by rw [length_places]; exact hi'
    refine ⟨⟨i, hi'⟩, ?_⟩
    simp only [List.getElem_zip]
    exact movePt_of_mem_places X (List.getElem_mem hp) _
  · rintro ⟨j, rfl⟩
    have hj : j.1 < (places X).length := by rw [length_places]; exact j.2
    have hz : j.1 < ((places X).zip (ends X)).length := by
      rw [List.length_zip, length_places, min_self]
      exact j.2
    refine ⟨((places X).zip (ends X))[j.1], List.getElem_mem hz,
      ((1 / 2, 1 / 2), (1, 0), _, _), rfl, ?_⟩
    simp only [List.getElem_zip]
    exact movePt_of_mem_places X (List.getElem_mem hj) _

/-! ### Local facts about the legs and the square -/

/-- The square of a coupon is a flat rectangle. -/
theorem square_eq_flatPlaque : square = flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 3) := by
  funext q
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show 1 / 4 + q.1 / 2 = 1 / 4 + 1 / 2 * q.1
    ring
  · show 1 / 3 + q.2 / 3 = 1 / 3 + 1 / 3 * q.2
    ring

/-- The velocity of a leg of a coupon and the first coordinate direction are independent. -/
theorem linearIndependent_leg (top : Bool) (y s : ℝ) :
    LinearIndependent ℝ ![deriv (leg top y) s, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  rw [deriv_leg, LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero, mul_one,
    Prod.mk_eq_zero] at hab
  obtain ⟨h1, -, h3⟩ := hab
  exact ⟨by linarith, h1⟩

/-- A leg of a coupon is attached to the base of the square on its side, at the point over
which it ends. -/
theorem isLegAt_leg (top : Bool) (y : ℝ) :
    IsLegAt (leg top y) (fun _ => (1, 0, 0)) square (!top) top y := by
  rw [square_eq_flatPlaque]
  refine ⟨?_, ⟨0, 1, one_pos, ?_⟩, ?_⟩
  · cases top
    · show leg false y (level true) = flatPlaque _ _ _ (y, level false)
      rw [leg_apply, legStep_of_attached false (by simp [level]; norm_num)]
      simp only [level, if_true, Bool.false_eq_true, if_false, flatPlaque]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show y + 1 * (1 / 4 - y / 2) = 1 / 4 + 1 / 2 * y
        ring
      · show (0 : ℝ) + 1 / 3 = 1 / 3 + 1 / 3 * 0
        ring
    · show leg true y (level false) = flatPlaque _ _ _ (y, level true)
      rw [leg_apply, legStep_of_attached true (by simp [level])]
      simp only [level, if_true, Bool.false_eq_true, if_false, flatPlaque]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show y + 1 * (1 / 4 - y / 2) = 1 / 4 + 1 / 2 * y
        ring
      · show (2 / 3 : ℝ) + 0 / 3 = 1 / 3 + 1 / 3 * 1
        ring
  · rw [fderiv_flatPlaque, fderiv_flatPlaque, deriv_leg]
    cases top
    · rw [deriv_legStep_of_not_mem false (Or.inr (by simp [level]; norm_num))]
      simp only [outward, Bool.not_false, if_true, Bool.false_eq_true, if_false,
        Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    · rw [deriv_legStep_of_not_mem true (Or.inl (by simp [level]))]
      simp only [outward, Bool.not_true, if_true, Bool.false_eq_true, if_false,
        Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  · rw [det3_fderiv_flatPlaque]
    norm_num

/-- The free end of a leg of a coupon is vertical over the point at which it ends, and framed
by the first coordinate direction. -/
theorem isVerticalEnd_leg (top : Bool) (y : ℝ) :
    IsVerticalEnd (leg top y) (fun _ => (1, 0, 0)) top top (1 / 2, y) (1, 0) := by
  refine ⟨?_, rfl, ?_⟩
  · rw [leg_apply, legStep_of_free top (by cases top <;> norm_num [level])]
    cases top
    · simp [level]
    · simp only [level, if_true, zero_mul, add_zero, Prod.mk.injEq, true_and]
      norm_num
  · have hmem : {s : ℝ | if top then 2 / 3 < s else s < 1 / 3} ∈ 𝓝[Icc (0 : ℝ) 1] (level top) := by
      apply mem_nhdsWithin_of_mem_nhds
      cases top
      · show Iio (1 / 3 : ℝ) ∈ 𝓝 (level false)
        exact Iio_mem_nhds (by simp [level])
      · show Ioi (2 / 3 : ℝ) ∈ 𝓝 (level true)
        exact Ioi_mem_nhds (by simp [level]; norm_num)
    filter_upwards [hmem] with s hs
    refine ⟨rfl, ?_, rfl⟩
    rw [leg_apply, legStep_of_free top (by cases top <;> simp at hs ⊢ <;> exact hs.le)]
    simp

/-! ### The assembly of the legs and the square -/

/-- The objects attached to the entries of a row are those of its signed colours. -/
theorem endObjs_eq_map : endObjs X = (ends X).map signedObj := by
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp only [endObjs, ends, List.map_append, ihX, ihY]

variable (Y : FreeMonoidalCategory (C × Bool))

/-- The legs of a coupon from the row `X` to the row `Y`: one below the coupon for every entry
of `X` and one above it for every entry of `Y`. -/
abbrev Leg : Type :=
  Fin (ends X).length ⊕ Fin (ends Y).length

variable {X Y}

/-- The curve of a leg. -/
def legCurve : Leg X Y → ℝ → ℝ × ℝ × ℝ
  | Sum.inl j => leg false (rowY X j)
  | Sum.inr j => leg true (rowY Y j)

/-- The direction of a leg: upwards for the sign `+`. -/
def legDir : Leg X Y → Bool
  | Sum.inl j => (rowEnd X j).2
  | Sum.inr j => (rowEnd Y j).2

/-- The colour of a leg. -/
def legCol : Leg X Y → C
  | Sum.inl j => (rowEnd X j).1
  | Sum.inr j => (rowEnd Y j).1

variable (X Y) in
/-- The bases of the legs attached to a base of the coupon, in order: the top bases of the legs
below it, or the bottom bases of the legs above it. -/
def legList (top : Bool) : List (Leg X Y × Bool) :=
  if top then List.ofFn fun j => (Sum.inr j, false) else List.ofFn fun j => (Sum.inl j, true)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_legList_iff {z : Leg X Y × Bool} {top : Bool} :
    z ∈ legList X Y top ↔
      (top = false ∧ ∃ j, z = (Sum.inl j, true)) ∨ (top = true ∧ ∃ j, z = (Sum.inr j, false)) := by
  cases top <;> simp [legList, List.mem_ofFn, eq_comm]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The free base of a leg is attached to no base of the coupon. -/
theorem free_notMem_legList (p : Leg X Y) (top : Bool) :
    (p, !p.isLeft) ∉ legList X Y top := by
  rw [mem_legList_iff]
  rcases p with j | j <;> simp

/-- The object carried by the bottom base of the coupon is that of the row `X`. -/
theorem tensorList_legList_false :
    tensorList ((legList X Y false).map (pieceColour (legDir (X := X) (Y := Y)) legCol true)) =
      tensorList (endObjs X) := by
  simp only [legList, Bool.false_eq_true, if_false, List.map_ofFn]
  rw [endObjs_eq_map, ← List.ofFn_getElem_eq_map]
  congr 2
  funext j
  show (if ((true == (rowEnd X j).2) == true) = true then (rowEnd X j).1 else (rowEnd X j).1ᘁ) =
    signedObj (rowEnd X j)
  generalize rowEnd X j = a
  rcases a with ⟨V, _ | _⟩ <;> rfl

/-- The object carried by the top base of the coupon is that of the row `Y`. -/
theorem tensorList_legList_true :
    tensorList ((legList X Y true).map (pieceColour (legDir (X := X) (Y := Y)) legCol false)) =
      tensorList (endObjs Y) := by
  simp only [legList, if_true, List.map_ofFn]
  rw [endObjs_eq_map, ← List.ofFn_getElem_eq_map]
  congr 2
  funext j
  show (if ((false == (rowEnd Y j).2) == false) = true then (rowEnd Y j).1
    else (rowEnd Y j).1ᘁ) = signedObj (rowEnd Y j)
  generalize rowEnd Y j = a
  rcases a with ⟨V, _ | _⟩ <;> rfl

/-- Two lists given by functions on the same indices are related entry by entry when the
functions are. -/
theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
  simpa using h ⟨i, by simpa using h₁⟩

variable (X Y) in
/-- The legs and the square of a coupon from the row `X` to the row `Y`, as pieces of ribbons
and a coupon in the cube: no two legs are joined, every leg is attached to the square by one
base, and its other base lies on the bottom or on the top face. -/
def couponAssembly (f : obj X ⟶ obj Y) :
    Assembly (boundary X) (boundary Y) (Leg X Y) Unit where
  M := ⟨fun z => z, fun _ => rfl⟩
  dir := legDir
  col := legCol
  legs := fun _ top => legList X Y top
  arrow := fun _ => Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)
  curve := legCurve
  frame := fun _ _ => (1, 0, 0)
  plaque := fun _ => square
  legs_nodup := by
    intro _ top
    cases top
    · exact List.nodup_ofFn.2 fun i j h => by simpa using h
    · exact List.nodup_ofFn.2 fun i j h => by simpa using h
  legs_disjoint := by
    rintro ⟨⟩ top ⟨⟩ top' hne z hz hz'
    rw [mem_legList_iff] at hz hz'
    have hne' : top ≠ top' := fun h => hne (by rw [h])
    rcases hz with ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩ <;>
      rcases hz' with ⟨rfl, j', h⟩ | ⟨rfl, j', h⟩ <;> simp_all
  legs_unmatched := fun _ _ _ _ => rfl
  mate_col := fun _ => rfl
  mate_dir := fun _ h => absurd rfl h
  arrow_left := fun _ => tensorList_legList_false.symm
  arrow_right := fun _ => tensorList_legList_true.symm
  curve_contDiff := by
    rintro (j | j) <;> exact contDiff_leg _ _
  frame_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => by
    rw [square_eq_flatPlaque]
    exact contDiff_flatPlaque _ _ _
  fits_curve := fun _ h => absurd rfl h
  fits_frame := fun _ h => absurd rfl h
  independent := by
    rintro (j | j) s - <;> exact linearIndependent_leg _ _ _
  curve_injective := by
    rintro (j | j) (j' | j') s s' hs hs' h
    · obtain ⟨hy, hss⟩ := leg_injective h
      exact Or.inl ⟨by rw [(strictMono_rowY X).injective hy], hss⟩
    · exfalso
      have h3 : (0 : ℝ) + s / 3 = 2 / 3 + s' / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      linarith [hs.2, hs'.1]
    · exfalso
      have h3 : (2 / 3 : ℝ) + s / 3 = 0 + s' / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      linarith [hs.1, hs'.2]
    · obtain ⟨hy, hss⟩ := leg_injective h
      exact Or.inl ⟨by rw [(strictMono_rowY Y).injective hy], hss⟩
  plaque_upward := fun _ q _ => by
    rw [square_eq_flatPlaque, fderiv_flatPlaque]
    norm_num
  plaque_immersion := fun _ q _ => by
    rw [square_eq_flatPlaque]
    exact fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  plaque_injective := fun _ _ q q' _ _ h => by
    rw [square_eq_flatPlaque] at h
    exact ⟨rfl, flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  plaque_mem_openCube := fun _ q hq => by
    rw [square_eq_flatPlaque]
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      norm_num
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      norm_num
  curve_plaque := by
    rintro (j | j) ⟨⟩ s q hs hq h
    · have h3 : (0 : ℝ) + s / 3 = 1 / 3 + q.2 / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      refine ⟨true, false, mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩), ?_, ?_⟩
      · simp only [level, if_true]
        linarith [hs.2, hq.2.1]
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.2, hq.2.1]
    · have h3 : (2 / 3 : ℝ) + s / 3 = 1 / 3 + q.2 / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      refine ⟨false, true, mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩), ?_, ?_⟩
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.1, hq.2.2]
      · simp only [level, if_true]
        linarith [hs.1, hq.2.2]
  legs_attached := by
    rintro ⟨⟩ top
    cases top
    · refine ⟨List.ofFn (rowY X), ?_, ?_, forall₂_ofFn fun j => isLegAt_leg false (rowY X j)⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        exact fun i j hij => strictMono_rowY X hij
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        exact rowY_mem X j
    · refine ⟨List.ofFn (rowY Y), ?_, ?_, forall₂_ofFn fun j => isLegAt_leg true (rowY Y j)⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        exact fun i j hij => strictMono_rowY Y hij
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        exact rowY_mem Y j
  curve_mem_openCube := by
    rintro (j | j) s hs h
    · have h0 : s ≠ 0 := by
        simpa [level] using h false rfl fun _ top => free_notMem_legList (Sum.inl j) top
      have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      refine ⟨⟨?_, leg_snd_mem (rowY_mem X j) false s⟩, ?_, ?_⟩
      · show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
        constructor <;> norm_num
      · show 0 < (0 : ℝ) + s / 3
        linarith
      · show (0 : ℝ) + s / 3 < 1
        linarith [hs.2]
    · have h1 : s ≠ 1 := by
        simpa [level] using h true rfl fun _ top => free_notMem_legList (Sum.inr j) top
      have hlt : s < 1 := lt_of_le_of_ne hs.2 h1
      refine ⟨⟨?_, leg_snd_mem (rowY_mem Y j) true s⟩, ?_, ?_⟩
      · show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
        constructor <;> norm_num
      · show 0 < (2 / 3 : ℝ) + s / 3
        linarith [hs.1]
      · show (2 / 3 : ℝ) + s / 3 < 1
        linarith
  outer_end := by
    rintro ⟨j | j, e⟩ - hz
    · cases e
      · refine ⟨false, _, (mem_boundary_pts_iff X).2 ⟨j, rfl⟩, rfl, ?_,
          isVerticalEnd_leg false (rowY X j)⟩
        show (rowEnd X j).2 = ((false == (rowEnd X j).2) == false)
        cases (rowEnd X j).2 <;> rfl
      · exact absurd (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩)) (hz () false)
    · cases e
      · exact absurd (mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩)) (hz () true)
      · refine ⟨true, _, (mem_boundary_pts_iff Y).2 ⟨j, rfl⟩, rfl, ?_,
          isVerticalEnd_leg true (rowY Y j)⟩
        show (rowEnd Y j).2 = ((true == (rowEnd Y j).2) == true)
        cases (rowEnd Y j).2 <;> rfl
  boundary_covered := by
    intro top a ha
    cases top
    · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
      exact ⟨(Sum.inl j, false), rfl, fun _ top => free_notMem_legList (Sum.inl j) top,
        (isVerticalEnd_leg false (rowY X j)).1⟩
    · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff Y).1 ha
      exact ⟨(Sum.inr j, true), rfl, fun _ top => free_notMem_legList (Sum.inr j) top,
        (isVerticalEnd_leg true (rowY Y j)).1⟩

/-! ### Coupons are drawn -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of a coupon on one side, listed by the entries of the row. -/
theorem iSup_legFigure_eq (top : Bool) (X : FreeMonoidalCategory (C × Bool)) :
    (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2) =
      ⨆ j : Fin (ends X).length,
        legFigure top ((places X)[j.1]'(by rw [length_places]; exact j.2)) (rowEnd X j) := by
  refine (iSup_mem_list_eq_iSup_fin ((places X).zip (ends X))
    (by rw [List.length_zip, length_places, min_self])
    (fun z => legFigure top z.1 z.2)).trans ?_
  simp only [List.getElem_zip]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the legs of a coupon on one side. -/
theorem mem_iSup_legFigure_iff (top : Bool) (X : FreeMonoidalCategory (C × Bool))
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    w ∈ (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2).1 ↔
      ∃ j : Fin (ends X).length, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (leg top (rowY X j) s, (a * outward (rowEnd X j).2) • deriv (leg top (rowY X j)) s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (leg top (rowY X j)) s, (rowEnd X j).1) := by
  rw [iSup_legFigure_eq, Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of a coupon have no square. -/
theorem iSup_legFigure_snd (top : Bool) (X : FreeMonoidalCategory (C × Bool)) :
    (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2).2 = ∅ := by
  rw [iSup_legFigure_eq, Prod.snd_iSup, Set.iSup_eq_iUnion]
  exact iUnion_eq_empty.2 fun _ => rfl

/-- **Coupons are drawn.**  The figure of a coupon between two rows, with a leg for every entry
of the rows, is the figure of a ribbon diagram over the square between the boundaries of the
rows: the diagram with one coupon whose ribbons are the legs. -/
theorem isDrawn_coupon (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    IsDrawn (RibbonDiagramB.coupon X Y f) := by
  refine ⟨(couponAssembly X Y f).diagram, ?_⟩
  rw [Assembly.figure_diagram]
  refine Prod.ext ?_ ?_
  · ext w
    show (∃ p : Leg X Y, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (legCurve p s, (a * outward (legDir p)) • deriv (legCurve p) s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (legCurve p) s, legCol p)) ↔
      w ∈ ((⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2).1 ∪
        (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2).1) ∪ ∅
    rw [union_empty, mem_union, mem_iSup_legFigure_iff, mem_iSup_legFigure_iff, Sum.exists]
    rfl
  · show (range fun _ : Unit => (unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))) =
      ((⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2).2 ∪
        (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2).2) ∪
        {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))}
    rw [iSup_legFigure_snd, iSup_legFigure_snd, union_empty, empty_union, range_const]

/-- **Every expression is drawn.**  The figure drawn by an expression in elementary graphs is
the figure of a ribbon diagram over the square, from the boundary of its source row to the
boundary of its target row. -/
theorem isDrawn {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    IsDrawn T := by
  induction T with
  | id X => exact isDrawn_id X
  | comp f g ihf ihg => exact ihf.comp ihg
  | tensor f g ihf ihg => exact ihf.tensor ihg
  | struct s => exact isDrawn_struct s
  | crossing X Y => exact isDrawn_crossing X Y
  | crossingInv X Y => exact isDrawn_crossingInv X Y
  | twist X => exact isDrawn_twist X
  | twistInv X => exact isDrawn_twistInv X
  | cup V => exact isDrawn_cup V
  | cap V => exact isDrawn_cap V
  | coupon X Y f => exact isDrawn_coupon X Y f

end RibbonDiagramB
