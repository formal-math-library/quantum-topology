/-
Two ribbon diagrams with one figure: the correspondence of their coupons, ribbons and bases.
-/
import Canon.Lemmas.RibbonGraph.CouponCount
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.Examples

/-!
# Diagrams with the same figure

The figure of a ribbon diagram forgets how the ribbons and coupons are numbered, how the ribbons
are parametrised and which way they are run. Two diagrams `W` and `X` with one figure therefore
have the same coupons and ribbons up to such changes, and this file makes the correspondence
explicit.

## Main definitions and results

* `RibbonGraphB.Diagram.couponEquiv`: the coupon of `X` with the same square and colour as a
  coupon of `W`; `plaque_couponEquiv`, `arrow_couponEquiv`, `fderiv_plaque_couponEquiv`.
* `RibbonGraphB.Diagram.ribbonEquiv`: the ribbon of `X` with the same points as a ribbon of `W`;
  `image_strand_ribbonEquiv`, `ribbon_ribbonEquiv`, `annular_ribbonEquiv`,
  `exists_strand_ribbonEquiv` (the velocities and framing vectors at a common point).
* `RibbonGraphB.Diagram.baseMap`: the base of a ribbon of `X` at the same point as a base of a
  ribbon of `W`; `strand_baseMap`, `isFree_baseMap`, `upward_baseMap`.
* `RibbonGraphB.Diagram.legs_couponEquiv`: the bases attached to corresponding coupons
  correspond, in the same order; `baseColour_couponEquiv`: the bases of corresponding coupons
  carry the same objects; `forall₂_isLegAt_unique`: the positions of attachment agree.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {W X : Diagram A B}

/-! ### Coupons -/

/-- The correspondence of the coupons of two diagrams with one figure: a coupon of the first
diagram goes to the coupon of the second with the same square and the same colour. -/
def couponEquiv (h : W.figure = X.figure) : Fin W.graph.coupons ≃ Fin X.graph.coupons :=
  (Equiv.ofInjective _ W.couponFigure_injective).trans
    ((Equiv.setCongr (show W.couponFigure = X.couponFigure from congrArg Prod.snd h)).trans
      (Equiv.ofInjective _ X.couponFigure_injective).symm)

/-- Corresponding coupons have the same square and the same colour. -/
theorem couponEquiv_spec (h : W.figure = X.figure) (c : Fin W.graph.coupons) :
    (unitSquare.domRestrict (X.plaque (couponEquiv h c)),
        Arrow.mk (X.colouring.coupon (couponEquiv h c))) =
      (unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c)) := by
  have h1 := Equiv.apply_ofInjective_symm X.couponFigure_injective
    ((Equiv.setCongr (show W.couponFigure = X.couponFigure from congrArg Prod.snd h))
      (Equiv.ofInjective _ W.couponFigure_injective c))
  exact h1

/-- Corresponding coupons have the same square. -/
theorem plaque_couponEquiv (h : W.figure = X.figure) (c : Fin W.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : X.plaque (couponEquiv h c) q = W.plaque c q :=
  congrFun (congrArg Prod.fst (couponEquiv_spec h c)) ⟨q, hq⟩

/-- Corresponding coupons have the same colour. -/
theorem arrow_couponEquiv (h : W.figure = X.figure) (c : Fin W.graph.coupons) :
    Arrow.mk (X.colouring.coupon (couponEquiv h c)) = Arrow.mk (W.colouring.coupon c) :=
  congrArg Prod.snd (couponEquiv_spec h c)

/-- The coupon of the second diagram with the square of a coupon of the first is the
corresponding one. -/
theorem eq_couponEquiv (h : W.figure = X.figure) {c : Fin W.graph.coupons}
    {c' : Fin X.graph.coupons} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (hc : X.plaque c' q' = W.plaque c q) : c' = couponEquiv h c ∧ q' = q := by
  rw [← plaque_couponEquiv h c hq] at hc
  exact X.plaque_injective _ _ _ _ hq' hq hc

/-- The correspondence of coupons in the other direction is the inverse. -/
theorem couponEquiv_symm (h : W.figure = X.figure) :
    (couponEquiv h).symm = couponEquiv h.symm := by
  ext c
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have h1 := (eq_couponEquiv h.symm (c := c) (c' := (couponEquiv h).symm c) h0 h0 (by
    rw [← plaque_couponEquiv h _ h0, Equiv.apply_symm_apply])).1
  rw [h1]

/-- Corresponding coupons have the same derivative at every point of the unit square. -/
theorem fderiv_plaque_couponEquiv (h : W.figure = X.figure) (c : Fin W.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ (X.plaque (couponEquiv h c)) q = fderiv ℝ (W.plaque c) q := by
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have h1 : fderivWithin ℝ (X.plaque (couponEquiv h c)) unitSquare q =
      fderivWithin ℝ (W.plaque c) unitSquare q :=
    fderivWithin_congr (fun y hy => plaque_couponEquiv h c hy) (plaque_couponEquiv h c hq)
  rwa [(((X.plaque_contDiff _).differentiable (by simp)).differentiableAt).fderivWithin hU,
    (((W.plaque_contDiff c).differentiable (by simp)).differentiableAt).fderivWithin hU] at h1

/-! ### Ribbons -/

/-- The points of the ribbons of a diagram are the points of its figure. -/
theorem image_fst_strandFigure (D : Diagram A B) :
    Prod.fst '' D.strandFigure = ⋃ r, D.strand r '' Icc (0 : ℝ) 1 := by
  ext p
  simp only [mem_image, mem_iUnion]
  constructor
  · rintro ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, rfl⟩
  · rintro ⟨r, s, hs, rfl⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- Diagrams with one figure have the same points of ribbons. -/
theorem iUnion_image_strand_eq (h : W.figure = X.figure) :
    (⋃ r, W.strand r '' Icc (0 : ℝ) 1) = ⋃ r, X.strand r '' Icc (0 : ℝ) 1 := by
  rw [← image_fst_strandFigure, ← image_fst_strandFigure]
  exact congrArg (Prod.fst '' ·) (show W.strandFigure = X.strandFigure from congrArg Prod.fst h)

/-- Two ribbons of a diagram with a common point are equal. -/
theorem eq_of_mem_image_strand (D : Diagram A B) {r r' : Fin D.graph.ribbons} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.strand r '' Icc (0 : ℝ) 1) (hp' : p ∈ D.strand r' '' Icc (0 : ℝ) 1) : r = r' := by
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨s', hs', h⟩ := hp'
  exact (D.strand_injective r' r s' s hs' hs h).1.symm

/-- Every ribbon of a diagram lies in one ribbon of a diagram with the same figure: a ribbon is
connected, and the ribbons of the second diagram are finitely many disjoint closed sets. -/
theorem exists_image_strand_subset (h : W.figure = X.figure) (r : Fin W.graph.ribbons) :
    ∃ r', W.strand r '' Icc (0 : ℝ) 1 ⊆ X.strand r' '' Icc (0 : ℝ) 1 := by
  have hsub : W.strand r '' Icc (0 : ℝ) 1 ⊆ ⋃ r', X.strand r' '' Icc (0 : ℝ) 1 := by
    rw [← iUnion_image_strand_eq h]
    exact subset_iUnion (fun r => W.strand r '' Icc (0 : ℝ) 1) r
  have h0 : W.strand r 0 ∈ W.strand r '' Icc (0 : ℝ) 1 :=
    mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  obtain ⟨r', hr'⟩ := mem_iUnion.1 (hsub h0)
  refine ⟨r', ?_⟩
  have hconn : IsPreconnected (W.strand r '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (W.strand_contDiff r).continuous.continuousOn
  have hcl : ∀ r'', IsClosed (X.strand r'' '' Icc (0 : ℝ) 1) := fun r'' =>
    (isCompact_Icc.image (X.strand_contDiff r'').continuous).isClosed
  have hv : IsClosed (⋃ r'' : {r'' // r'' ≠ r'}, X.strand r'' '' Icc (0 : ℝ) 1) :=
    isClosed_iUnion_of_finite fun r'' => hcl r''
  have hcover : W.strand r '' Icc (0 : ℝ) 1 ⊆ X.strand r' '' Icc (0 : ℝ) 1 ∪
      ⋃ r'' : {r'' // r'' ≠ r'}, X.strand r'' '' Icc (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨r'', hr''⟩ := mem_iUnion.1 (hsub hp)
    by_cases hne : r'' = r'
    · exact Or.inl (hne ▸ hr'')
    · exact Or.inr (mem_iUnion.2 ⟨⟨r'', hne⟩, hr''⟩)
  have hdisj : W.strand r '' Icc (0 : ℝ) 1 ∩ (X.strand r' '' Icc (0 : ℝ) 1 ∩
      ⋃ r'' : {r'' // r'' ≠ r'}, X.strand r'' '' Icc (0 : ℝ) 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨-, hp1, hp2⟩
    obtain ⟨⟨r'', hne⟩, hr''⟩ := mem_iUnion.1 hp2
    exact hne (X.eq_of_mem_image_strand hr'' hp1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hcl r') hv hcover hdisj
    with h1 | h1
  · exact h1
  · obtain ⟨⟨r'', hne⟩, hr''⟩ := mem_iUnion.1 (h1 h0)
    exact absurd (X.eq_of_mem_image_strand hr'' hr') hne

/-- The correspondence of the ribbons of two diagrams with one figure: a ribbon of the first
diagram goes to the ribbon of the second with the same points. -/
def ribbonEquiv (h : W.figure = X.figure) : Fin W.graph.ribbons ≃ Fin X.graph.ribbons where
  toFun r := Classical.choose (exists_image_strand_subset h r)
  invFun r' := Classical.choose (exists_image_strand_subset h.symm r')
  left_inv r := by
    have h1 := Classical.choose_spec (exists_image_strand_subset h r)
    have h2 := Classical.choose_spec (exists_image_strand_subset h.symm
      (Classical.choose (exists_image_strand_subset h r)))
    have h0 : W.strand r 0 ∈ W.strand r '' Icc (0 : ℝ) 1 :=
      mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
    exact W.eq_of_mem_image_strand (h2 (h1 h0)) h0
  right_inv r' := by
    have h1 := Classical.choose_spec (exists_image_strand_subset h.symm r')
    have h2 := Classical.choose_spec (exists_image_strand_subset h
      (Classical.choose (exists_image_strand_subset h.symm r')))
    have h0 : X.strand r' 0 ∈ X.strand r' '' Icc (0 : ℝ) 1 :=
      mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
    exact X.eq_of_mem_image_strand (h2 (h1 h0)) h0

/-- Corresponding ribbons have the same points. -/
theorem image_strand_ribbonEquiv (h : W.figure = X.figure) (r : Fin W.graph.ribbons) :
    X.strand (ribbonEquiv h r) '' Icc (0 : ℝ) 1 = W.strand r '' Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · have h1 := Classical.choose_spec (exists_image_strand_subset h.symm (ribbonEquiv h r))
    have h2 : Classical.choose (exists_image_strand_subset h.symm (ribbonEquiv h r)) = r :=
      (ribbonEquiv h).left_inv r
    rwa [h2] at h1
  · exact Classical.choose_spec (exists_image_strand_subset h r)

/-- The ribbon of the second diagram through a point of a ribbon of the first is the
corresponding one. -/
theorem eq_ribbonEquiv (h : W.figure = X.figure) {r : Fin W.graph.ribbons}
    {r' : Fin X.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hp : X.strand r' s' = W.strand r s) : r' = ribbonEquiv h r := by
  apply X.eq_of_mem_image_strand (mem_image_of_mem _ hs')
  rw [image_strand_ribbonEquiv h r, hp]
  exact mem_image_of_mem _ hs

/-- The correspondence of ribbons in the other direction is the inverse. -/
theorem ribbonEquiv_symm (h : W.figure = X.figure) :
    (ribbonEquiv h).symm = ribbonEquiv h.symm := by
  ext r'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : X.strand r' 0 ∈ X.strand (ribbonEquiv h ((ribbonEquiv h).symm r')) '' Icc (0 : ℝ) 1 := by
    rw [Equiv.apply_symm_apply]
    exact mem_image_of_mem _ h0
  rw [image_strand_ribbonEquiv h] at h1
  obtain ⟨s, hs, hp⟩ := h1
  rw [eq_ribbonEquiv h.symm h0 hs hp]

/-- Over a point of a ribbon of the first diagram, the corresponding ribbon of the second has
the same colour, its directed velocity is a positive multiple of the directed velocity of the
first, and its framing vector is a positive multiple of the framing vector of the first up to
a multiple of the velocity. -/
theorem exists_strand_ribbonEquiv (h : W.figure = X.figure) (r : Fin W.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ s' ∈ Icc (0 : ℝ) 1, X.strand (ribbonEquiv h r) s' = W.strand r s ∧
      X.colouring.ribbon (ribbonEquiv h r) = W.colouring.ribbon r ∧
      (∃ a > (0 : ℝ), (a * outward (X.graph.dir (ribbonEquiv h r))) •
          deriv (X.strand (ribbonEquiv h r)) s' =
        outward (W.graph.dir r) • deriv (W.strand r) s) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, b • X.framing (ribbonEquiv h r) s' +
        c • deriv (X.strand (ribbonEquiv h r)) s' = W.framing r s := by
  have hz : (W.strand r s, (1 * outward (W.graph.dir r)) • deriv (W.strand r) s,
      (1 : ℝ) • W.framing r s + (0 : ℝ) • deriv (W.strand r) s, W.colouring.ribbon r) ∈
      W.strandFigure := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [show W.strandFigure = X.strandFigure from congrArg Prod.fst h] at hz
  obtain ⟨r', s', hs', a, ha, b, hb, c, heq⟩ := hz
  have hp : X.strand r' s' = W.strand r s := (congrArg Prod.fst heq).symm
  obtain rfl := eq_ribbonEquiv h hs hs' hp
  refine ⟨s', hs', hp, (congrArg (fun z => z.2.2.2) heq).symm, ⟨a, ha, ?_⟩, b, hb, c, ?_⟩
  · have h1 := congrArg (fun z => z.2.1) heq
    simp only [one_mul] at h1
    exact h1.symm
  · have h1 := congrArg (fun z => z.2.2.1) heq
    simp only [one_smul, zero_smul, add_zero] at h1
    exact h1.symm

/-- Corresponding ribbons have the same colour. -/
theorem ribbon_ribbonEquiv (h : W.figure = X.figure) (r : Fin W.graph.ribbons) :
    X.colouring.ribbon (ribbonEquiv h r) = W.colouring.ribbon r := by
  obtain ⟨s', -, -, hc, -⟩ := exists_strand_ribbonEquiv h r (s := 0) ⟨le_rfl, zero_le_one⟩
  exact hc

/-! ### Bases of ribbons -/

/-- A point of the second diagram over an end of a ribbon of the first that is not an annulus
is an end of the corresponding ribbon, which is not an annulus either; the two ends are both
free, or attached to the same base of corresponding coupons. An end is recognised by its
position: a free end lies on a face of the cube and an attached end on a coupon. -/
theorem exists_level_of_strand_eq (h : W.figure = X.figure) {r : Fin W.graph.ribbons}
    (hr : W.graph.annular r = false) (e : Bool) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hp : X.strand (ribbonEquiv h r) s' = W.strand r (level e)) :
    ∃ e', s' = level e' ∧ X.graph.annular (ribbonEquiv h r) = false ∧
      ((W.graph.IsFree (r, e) ∧ X.graph.IsFree (ribbonEquiv h r, e')) ∨
        ∃ c top, (r, e) ∈ W.graph.legs c top ∧
          (ribbonEquiv h r, e') ∈ X.graph.legs (couponEquiv h c) top) := by
  rcases W.graph.isFree_or_annular_or_mem_legs (r, e) with hf | ha | ⟨c, top, hl⟩
  · obtain ⟨top, a, -, -, -, hv, -⟩ := W.free_end (r, e) hf
    have hnot : X.strand (ribbonEquiv h r) s' ∉ openCube := by
      rw [hp, hv]
      intro hc
      have := hc.2
      cases top <;> simp [level] at this
    have h1 : ¬ ∀ e', X.graph.IsFree (ribbonEquiv h r, e') → s' ≠ level e' := fun hall =>
      hnot (X.strand_mem_openCube _ s' hs' hall)
    push Not at h1
    obtain ⟨e', hfree, rfl⟩ := h1
    exact ⟨e', rfl, hfree.1, Or.inl ⟨hf, hfree⟩⟩
  · rw [show W.graph.annular (r, e).1 = W.graph.annular r from rfl, hr] at ha
    exact absurd ha (by simp)
  · obtain ⟨x, hx, hleg⟩ := W.exists_isLegAt hl
    have hq := mem_unitSquare_level hx top
    have h3 : X.strand (ribbonEquiv h r) s' = X.plaque (couponEquiv h c) (x, level top) := by
      rw [hp, hleg.1, plaque_couponEquiv h c hq]
    obtain ⟨e', top', hb', rfl, htop⟩ := X.strand_plaque _ _ s' _ hs' hq h3
    obtain rfl : top' = top := (level_inj htop).symm
    refine ⟨e', rfl, ?_, Or.inr ⟨c, top', hl, hb'⟩⟩
    by_contra hann
    exact X.graph.annular_not_leg _ _ _ _ (by simpa using hann) hb'

/-- Corresponding ribbons are both annuli or both not. -/
theorem annular_ribbonEquiv (h : W.figure = X.figure) (r : Fin W.graph.ribbons) :
    X.graph.annular (ribbonEquiv h r) = W.graph.annular r := by
  have key : ∀ {W X : Diagram A B} (h : W.figure = X.figure) (r : Fin W.graph.ribbons),
      W.graph.annular r = false → X.graph.annular (ribbonEquiv h r) = false := by
    intro W X h r hr
    have h0 : W.strand r (level false) ∈ W.strand r '' Icc (0 : ℝ) 1 :=
      mem_image_of_mem _ (level_mem false)
    rw [← image_strand_ribbonEquiv h r] at h0
    obtain ⟨s', hs', hp⟩ := h0
    obtain ⟨e', -, ha, -⟩ := exists_level_of_strand_eq h hr false hs' hp
    exact ha
  cases hW : W.graph.annular r with
  | false => exact key h r hW
  | true =>
    by_contra hX
    have h1 := key h.symm (ribbonEquiv h r) (by simpa using hX)
    rw [← ribbonEquiv_symm h, Equiv.symm_apply_apply, hW] at h1
    exact absurd h1 (by simp)

/-- Whether a ribbon of the second diagram is run the other way than the corresponding ribbon
of the first: its top base lies at the bottom base of the first. -/
def flipped (h : W.figure = X.figure) (r : Fin W.graph.ribbons) : Bool :=
  open Classical in decide (X.strand (ribbonEquiv h r) 1 = W.strand r 0)

/-- The correspondence of the bases of the ribbons of two diagrams with one figure: a base of a
ribbon of the first diagram goes to the base of the corresponding ribbon at the same point. -/
def baseMap (h : W.figure = X.figure) (b : Fin W.graph.ribbons × Bool) :
    Fin X.graph.ribbons × Bool :=
  (ribbonEquiv h b.1, xor b.2 (flipped h b.1))

/-- The ribbon of the corresponding base is the corresponding ribbon. -/
@[simp]
theorem baseMap_fst (h : W.figure = X.figure) (b : Fin W.graph.ribbons × Bool) :
    (baseMap h b).1 = ribbonEquiv h b.1 :=
  rfl

/-- The two ends of a ribbon that is not an annulus are distinct points. -/
theorem strand_zero_ne_one (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) : D.strand r 0 ≠ D.strand r 1 := by
  intro h
  rcases (D.strand_injective r r 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h).2 with h1 | h1
  · exact zero_ne_one h1
  · rw [hr] at h1
    exact absurd h1.1 (by simp)

/-- Corresponding bases of ribbons that are not annuli lie at the same point. -/
theorem strand_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    (hb : W.graph.annular b.1 = false) :
    X.strand (baseMap h b).1 (level (baseMap h b).2) = W.strand b.1 (level b.2) := by
  obtain ⟨r, e⟩ := b
  have hX : X.graph.annular (ribbonEquiv h r) = false := (annular_ribbonEquiv h r).trans hb
  have hex : ∀ e, ∃ e', X.strand (ribbonEquiv h r) (level e') = W.strand r (level e) := by
    intro e
    have h0 : W.strand r (level e) ∈ W.strand r '' Icc (0 : ℝ) 1 :=
      mem_image_of_mem _ (level_mem e)
    rw [← image_strand_ribbonEquiv h r] at h0
    obtain ⟨s', hs', hp⟩ := h0
    obtain ⟨e', rfl, -⟩ := exists_level_of_strand_eq h hb e hs' hp
    exact ⟨e', hp⟩
  obtain ⟨e0, h0⟩ := hex false
  obtain ⟨e1, h1⟩ := hex true
  have hW01 := W.strand_zero_ne_one hb
  have hX01 := X.strand_zero_ne_one hX
  simp only [level, Bool.false_eq_true, if_false, if_true] at h0 h1
  have hfl : flipped h r = e0 := by
    unfold flipped
    cases e0 with
    | false =>
      simp only [Bool.false_eq_true, if_false] at h0
      rw [decide_eq_false_iff_not, ← h0]
      exact fun hc => hX01 hc.symm
    | true =>
      simp only [if_true] at h0
      rw [decide_eq_true_iff]
      exact h0
  have he1 : e1 = !e0 := by
    cases e0 <;> cases e1 <;> simp_all
  simp only [baseMap, hfl]
  cases e <;> cases e0 <;> simp_all [level]

/-- Two bases of ribbons at one point are equal, if the ribbon is not an annulus. -/
theorem eq_of_strand_level_eq (D : Diagram A B) {b b' : Fin D.graph.ribbons × Bool}
    (hb : D.graph.annular b.1 = false)
    (h : D.strand b.1 (level b.2) = D.strand b'.1 (level b'.2)) : b = b' := by
  obtain ⟨h1, h2⟩ := D.strand_injective b.1 b'.1 _ _ (level_mem b.2) (level_mem b'.2) h
  rcases h2 with h2 | h2
  · exact Prod.ext h1 (level_inj h2)
  · rw [hb] at h2
    exact absurd h2.1 (by simp)

/-- Going to the second diagram and back returns a base of a ribbon that is not an annulus. -/
theorem baseMap_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    (hb : W.graph.annular b.1 = false) : baseMap h.symm (baseMap h b) = b := by
  have hX : X.graph.annular (baseMap h b).1 = false := (annular_ribbonEquiv h b.1).trans hb
  have h1 := strand_baseMap h.symm hX
  rw [strand_baseMap h hb] at h1
  have hW : W.graph.annular (baseMap h.symm (baseMap h b)).1 = false :=
    (annular_ribbonEquiv h.symm _).trans hX
  exact W.eq_of_strand_level_eq hW h1

/-- Corresponding bases of ribbons that are not annuli are both free, or attached to the same
base of corresponding coupons. -/
theorem isFree_or_mem_legs_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    (hb : W.graph.annular b.1 = false) :
    (W.graph.IsFree b ∧ X.graph.IsFree (baseMap h b)) ∨
      ∃ c top, b ∈ W.graph.legs c top ∧ baseMap h b ∈ X.graph.legs (couponEquiv h c) top := by
  obtain ⟨e', he', -, hcase⟩ :=
    exists_level_of_strand_eq h hb b.2 (level_mem _) (strand_baseMap h hb)
  obtain rfl := level_inj he'
  exact hcase

/-- Corresponding bases of ribbons are both free or both not. -/
theorem isFree_baseMap (h : W.figure = X.figure) (b : Fin W.graph.ribbons × Bool) :
    X.graph.IsFree (baseMap h b) ↔ W.graph.IsFree b := by
  cases hb : W.graph.annular b.1 with
  | true =>
    have hX : X.graph.annular (baseMap h b).1 = true := (annular_ribbonEquiv h b.1).trans hb
    constructor
    · intro hf
      rw [hf.1] at hX
      exact absurd hX (by simp)
    · intro hf
      rw [hf.1] at hb
      exact absurd hb (by simp)
  | false =>
    rcases isFree_or_mem_legs_baseMap h hb with ⟨h1, h2⟩ | ⟨c, top, h1, h2⟩
    · exact ⟨fun _ => h1, fun _ => h2⟩
    · exact ⟨fun hf => absurd h2 (hf.2 _ _), fun hf => absurd h1 (hf.2 _ _)⟩

/-- A base attached to a coupon belongs to a ribbon that is not an annulus. -/
theorem annular_eq_false_of_mem_legs (D : Diagram A B) {b : Fin D.graph.ribbons × Bool}
    {c : Fin D.graph.coupons} {top : Bool} (hb : b ∈ D.graph.legs c top) :
    D.graph.annular b.1 = false := by
  by_contra hann
  exact D.graph.annular_not_leg b.1 b.2 c top (by simpa using hann) hb

/-- A base attached to a base of a coupon corresponds to a base attached to the same base of
the corresponding coupon. -/
theorem mem_legs_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    {c : Fin W.graph.coupons} {top : Bool} (hb : b ∈ W.graph.legs c top) :
    baseMap h b ∈ X.graph.legs (couponEquiv h c) top := by
  rcases isFree_or_mem_legs_baseMap h (W.annular_eq_false_of_mem_legs hb) with
    ⟨h1, -⟩ | ⟨c', top', h1, h2⟩
  · exact absurd hb (h1.2 c top)
  · obtain ⟨rfl, rfl⟩ := W.graph.eq_of_mem_legs hb h1
    exact h2

/-! ### Legs -/

/-- Two lists related elementwise: every member of the second is related to a member of the
first. -/
theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {R : α → β → Prop} {l : List α}
    {xs : List β} (h : List.Forall₂ R l xs) {x : β} (hx : x ∈ xs) : ∃ a ∈ l, R a x := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hx
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

/-- Two lists related elementwise are related elementwise by every relation that follows from
the first for members of the lists. -/
theorem forall₂_imp_of_mem {α β : Type*} {R S : α → β → Prop} {l : List α} {xs : List β}
    (h : List.Forall₂ R l xs) (himp : ∀ a ∈ l, ∀ x ∈ xs, R a x → S a x) :
    List.Forall₂ S l xs := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (himp _ List.mem_cons_self _ List.mem_cons_self hab)
      (ih fun a ha x hx => himp a (List.mem_cons_of_mem _ ha) x (List.mem_cons_of_mem _ hx))

/-- The base `b` of a ribbon that is not an annulus lies at the point `x` of the base `top` of
the coupon `c`. -/
def IsBaseAt (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    (b : Fin D.graph.ribbons × Bool) (x : ℝ) : Prop :=
  D.graph.annular b.1 = false ∧ x ∈ Ioo (0 : ℝ) 1 ∧
    D.strand b.1 (level b.2) = D.plaque c (x, level top)

/-- At most one base lies at a point of a base of a coupon. -/
theorem leftUnique_isBaseAt (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    Relator.LeftUnique (D.IsBaseAt c top) := by
  rintro b b' x ⟨hb, -, h1⟩ ⟨-, -, h2⟩
  exact D.eq_of_strand_level_eq hb (h1.trans h2.symm)

/-- A base lies at one point of a base of a coupon at most. -/
theorem rightUnique_isBaseAt (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    Relator.RightUnique (D.IsBaseAt c top) := by
  rintro b x y ⟨-, hx, h1⟩ ⟨-, hy, h2⟩
  exact congrArg Prod.fst (D.plaque_injective c c _ _ (mem_unitSquare_level hx top)
    (mem_unitSquare_level hy top) (h1.symm.trans h2)).2

/-- The bases attached to a base of a coupon lie at the positions of attachment. -/
theorem forall₂_isBaseAt (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    {xs : List ℝ} (hxs : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1)
    (h : List.Forall₂ (fun b x => IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
      (D.graph.legs c top) xs) :
    List.Forall₂ (D.IsBaseAt c top) (D.graph.legs c top) xs :=
  forall₂_imp_of_mem h fun _ hb x hx hleg =>
    ⟨D.annular_eq_false_of_mem_legs hb, hxs x hx, hleg.1⟩

/-- The bases of the second diagram that correspond to the bases attached to a base of a coupon
of the first lie at the same positions of the corresponding coupon. -/
theorem forall₂_isBaseAt_map (h : W.figure = X.figure) (c : Fin W.graph.coupons) (top : Bool)
    {xs : List ℝ} (hxs : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1)
    (hx : List.Forall₂ (fun b x => IsLegAt (W.strand b.1) (W.framing b.1) (W.plaque c) b.2 top x)
      (W.graph.legs c top) xs) :
    List.Forall₂ (X.IsBaseAt (couponEquiv h c) top) ((W.graph.legs c top).map (baseMap h)) xs := by
  rw [List.forall₂_map_left_iff]
  refine forall₂_imp_of_mem hx fun b hb x hx hleg => ?_
  have hann := W.annular_eq_false_of_mem_legs hb
  refine ⟨(annular_ribbonEquiv h b.1).trans hann, hxs x hx, ?_⟩
  rw [strand_baseMap h hann, hleg.1, plaque_couponEquiv h c (mem_unitSquare_level (hxs x hx) top)]

/-- The bases attached to corresponding coupons correspond, in the same order. -/
theorem legs_couponEquiv (h : W.figure = X.figure) (c : Fin W.graph.coupons) (top : Bool) :
    X.graph.legs (couponEquiv h c) top = (W.graph.legs c top).map (baseMap h) := by
  obtain ⟨ys, hys, hysI, hy⟩ := X.legs_attached (couponEquiv h c) top
  obtain ⟨xs, hxs, hxsI, hx⟩ := W.legs_attached c top
  have hy' := X.forall₂_isBaseAt (couponEquiv h c) top hysI hy
  have hx' := forall₂_isBaseAt_map h c top hxsI hx
  have hmem : ∀ b', b' ∈ X.graph.legs (couponEquiv h c) top ↔
      b' ∈ (W.graph.legs c top).map (baseMap h) := by
    intro b'
    constructor
    · intro hb'
      have h1 := mem_legs_baseMap h.symm hb'
      rw [← couponEquiv_symm h, Equiv.symm_apply_apply] at h1
      exact List.mem_map.2 ⟨_, h1, baseMap_baseMap h.symm (X.annular_eq_false_of_mem_legs hb')⟩
    · intro hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      exact mem_legs_baseMap h hb
  have hxy : xs = ys := by
    refine hxs.eq_of_mem_iff hys fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨b, hb, hR⟩ := exists_mem_of_forall₂_of_mem_right hx' hx
      exact (List.rel_mem ⟨X.leftUnique_isBaseAt _ top, X.rightUnique_isBaseAt _ top⟩ hR hy').1
        ((hmem b).2 hb)
    · obtain ⟨b, hb, hR⟩ := exists_mem_of_forall₂_of_mem_right hy' hx
      exact (List.rel_mem ⟨X.leftUnique_isBaseAt _ top, X.rightUnique_isBaseAt _ top⟩ hR hx').1
        ((hmem b).1 hb)
  subst hxy
  exact List.left_unique_forall₂' (X.leftUnique_isBaseAt _ top) hy' hx'

/-- The positions of attachment along corresponding bases of corresponding coupons agree. -/
theorem forall₂_isLegAt_unique (h : W.figure = X.figure) (c : Fin W.graph.coupons) (top : Bool)
    {xs ys : List ℝ} (hxs : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) (hys : ∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1)
    (hx : List.Forall₂ (fun b x => IsLegAt (W.strand b.1) (W.framing b.1) (W.plaque c) b.2 top x)
      (W.graph.legs c top) xs)
    (hy : List.Forall₂ (fun b x => IsLegAt (X.strand b.1) (X.framing b.1)
      (X.plaque (couponEquiv h c)) b.2 top x) (X.graph.legs (couponEquiv h c) top) ys) :
    xs = ys := by
  have hy' := X.forall₂_isBaseAt (couponEquiv h c) top hys hy
  have hx' := forall₂_isBaseAt_map h c top hxs hx
  rw [← legs_couponEquiv h c top] at hx'
  exact List.right_unique_forall₂' (X.rightUnique_isBaseAt _ top) hx' hy'

/-! ### Directions and colours -/

/-- Corresponding ribbons have the same direction with respect to corresponding bases. -/
theorem beq_dir_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    (hb : W.graph.annular b.1 = false) :
    ((baseMap h b).2 == X.graph.dir (baseMap h b).1) = (b.2 == W.graph.dir b.1) := by
  have hX : X.graph.annular (baseMap h b).1 = false := (annular_ribbonEquiv h b.1).trans hb
  rcases isFree_or_mem_legs_baseMap h hb with ⟨h1, h2⟩ | ⟨c, top, h1, h2⟩
  · -- two free bases at one point of a boundary, which has one direction
    obtain ⟨top, a, ha, -, hdir, hv, -⟩ := W.free_end b h1
    obtain ⟨top', a', ha', -, hdir', hv', -⟩ := X.free_end (baseMap h b) h2
    have hpt : (a.1.1, a.1.2, level top) = (a'.1.1, a'.1.2, level top') := by
      rw [← hv, ← hv', strand_baseMap h hb]
    obtain rfl : top = top' := level_inj (congrArg (fun p => p.2.2) hpt)
    have ha1 : a.1 = a'.1 :=
      Prod.ext (congrArg (fun p => p.1) hpt) (congrArg (fun p => p.2.1) hpt)
    obtain rfl : a = a' := (if top then B else A).position_injective a ha a' ha' ha1
    have h3 : W.graph.upward b top = X.graph.upward (baseMap h b) top := hdir.symm.trans hdir'
    unfold upward at h3
    generalize (b.2 == W.graph.dir b.1) = u at h3 ⊢
    generalize ((baseMap h b).2 == X.graph.dir (baseMap h b).1) = u' at h3 ⊢
    cases u <;> cases u' <;> cases top <;> simp_all
  · -- two bases attached at one point of a coupon, with velocities in one direction
    obtain ⟨x, hx, hleg⟩ := W.exists_isLegAt h1
    obtain ⟨x', hx', hleg'⟩ := X.exists_isLegAt h2
    have hxx : x' = x := by
      have h4 : X.plaque (couponEquiv h c) (x', level top) =
          X.plaque (couponEquiv h c) (x, level top) := by
        rw [← hleg'.1, strand_baseMap h hb, hleg.1,
          plaque_couponEquiv h c (mem_unitSquare_level hx top)]
      exact congrArg Prod.fst (X.plaque_injective _ _ _ _ (mem_unitSquare_level hx' top)
        (mem_unitSquare_level hx top) h4).2
    subst hxx
    obtain ⟨s', hs', hp, -, ⟨a, ha, hvel⟩, -⟩ := exists_strand_ribbonEquiv h b.1 (level_mem b.2)
    have hs'eq : s' = level (baseMap h b).2 := by
      have h5 : X.strand (baseMap h b).1 (level (baseMap h b).2) =
          X.strand (baseMap h b).1 s' := by
        rw [strand_baseMap h hb]
        exact hp.symm
      rcases (X.strand_injective _ _ _ _ (level_mem _) hs' h5).2 with h6 | h6
      · exact h6.symm
      · rw [hX] at h6
        exact absurd h6.1 (by simp)
    subst hs'eq
    refine (beq_dir_eq_of_isLegAt (h := id) differentiable_id (c := c)
      (c' := couponEquiv h c) (fun q hq => plaque_couponEquiv h c hq) hx hleg hleg'
      one_pos ha ?_).symm
    rw [fderiv_id, ContinuousLinearMap.id_apply, one_mul]
    exact hvel.symm

/-- A ribbon is directed upwards at a base exactly if the corresponding ribbon is directed
upwards at the corresponding base. -/
theorem upward_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    (hb : W.graph.annular b.1 = false) (below : Bool) :
    X.graph.upward (baseMap h b) below = W.graph.upward b below := by
  unfold upward
  rw [beq_dir_baseMap h hb]

/-- The direction of the ribbon of the second diagram that corresponds to a ribbon of the
first, not an annulus: the same direction, or the opposite one if it is run the other way. -/
theorem dir_ribbonEquiv (h : W.figure = X.figure) {r : Fin W.graph.ribbons}
    (hr : W.graph.annular r = false) :
    X.graph.dir (ribbonEquiv h r) = xor (W.graph.dir r) (flipped h r) := by
  have h1 := beq_dir_baseMap h (b := (r, false)) hr
  simp only [baseMap] at h1
  generalize X.graph.dir (ribbonEquiv h r) = d' at h1 ⊢
  generalize W.graph.dir r = d at h1 ⊢
  generalize flipped h r = f at h1 ⊢
  cases d <;> cases d' <;> cases f <;> simp_all

/-- Corresponding bases contribute the same object to corresponding coupons. -/
theorem legColour_baseMap (h : W.figure = X.figure) {b : Fin W.graph.ribbons × Bool}
    (hb : W.graph.annular b.1 = false) (below : Bool) :
    X.graph.legColour X.colouring.ribbon below (baseMap h b) =
      W.graph.legColour W.colouring.ribbon below b := by
  unfold legColour
  rw [upward_baseMap h hb, baseMap_fst, ribbon_ribbonEquiv]

/-- The bases of corresponding coupons carry the same objects. -/
theorem baseColour_couponEquiv (h : W.figure = X.figure) (c : Fin W.graph.coupons)
    (top : Bool) :
    X.graph.baseColour X.colouring.ribbon (couponEquiv h c) top =
      W.graph.baseColour W.colouring.ribbon c top := by
  unfold baseColour
  rw [legs_couponEquiv h c top, List.map_map]
  congr 1
  exact List.map_congr_left fun b hb =>
    legColour_baseMap h (W.annular_eq_false_of_mem_legs hb) _

end Diagram

end RibbonGraphB
