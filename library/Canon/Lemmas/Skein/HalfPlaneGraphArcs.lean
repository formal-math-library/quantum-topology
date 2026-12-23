/-
Two arcs of the half-plane that end at one marked point, as ribbons over graphs.
-/
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.VerticalArcLift

/-!
# Ribbons over graphs in the half-plane, and two arcs ending at one marked point

A ribbon over the graph of a positive function, cut off so as to end on the boundary line, is a
boundary tangle with one rectangle; its isotopy class depends neither on the function nor on the
heights.

In the closed half-plane take the two arcs that are the graphs `x₀ = exp (-smoothAbs x₁)` over
`-8 ≤ x₁ ≤ 9` and `x₀ = exp (smoothAbs x₁)` over `-10 ≤ x₁ ≤ 9`, cut off so as to end on the
boundary line.  The first, the near arc, joins the boundary points `(0, -8)` and `(0, 9)`; the
second, the far arc, joins `(0, -10)` and `(0, 9)` and passes outside the first.  They meet only
in their common end point `(0, 9)`.  Stacking the near arc above the far arc gives the
`0`-smoothing of the crossing of `Skein.HalfPlaneCrossing.crossingTangle`.

## Main definitions and statements

* `Skein.HalfPlaneCrossing.isTangleParam_graphRibbon`: a ribbon over a graph is a boundary tangle
  with one rectangle.
* `Skein.HalfPlaneCrossing.isotopic_arcTangle_graphRibbon`: the ribbons over two graphs with the
  same end points and the same heights are isotopic.
* `Skein.HalfPlaneCrossing.class_arcTangle_graphRibbon_eq`: the isotopy class of the ribbon over
  a graph does not depend on the heights.
* `Skein.HalfPlaneCrossing.nearArc`, `Skein.HalfPlaneCrossing.farArc`: the two arcs, as tangles.
* `Skein.HalfPlaneCrossing.stack_nearArc_farArc_isotopic`: the near arc stacked above the far arc
  is the `0`-smoothing of the crossing.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneCrossing

open HalfPlaneBand

variable {Z : Set (EuclideanHalfSpace 2)} {L : Type*}

/-! ### Ribbons over graphs -/

/-- A ribbon over the graph `x₀ = X x₁ * cut p q x₁`, `p ≤ x₁ ≤ q`, with `X > 0`, whose two ends
have heights that differ by more than `1/2`, is a boundary tangle with one rectangle, for every
end locus containing its two end points `(0, p)` and `(0, q)`. -/
theorem isTangleParam_graphRibbon {X H : ℝ → ℝ} {p q : ℝ} (hX : ContDiff ℝ ∞ X)
    (hX0 : ∀ w, 0 < X w) (hH : ContDiff ℝ ∞ H) (hpq : p < q) (hend : 1 / 2 < |H p - H q|)
    (hZ : pt 0 p ∈ Z ∧ pt 0 q ∈ Z) :
    IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand X (fun w => w) H p q) := by
  refine isTangleParam_ribbonBand (m := 1) (X := fun _ => X) (Y := fun _ w => w)
    (H := fun _ => H) (p := fun _ => p) (q := fun _ => q) (fun _ => hX) (fun _ => hX0)
    (fun _ => contDiff_id) (fun _ => hH) (fun _ => hpq)
    (fun _ w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero)) ?_ ?_ (fun _ => hZ) _
  · intro j j' w _ w' _ _ e
    exact Or.inl ⟨Subsingleton.elim _ _, e⟩
  · intro j j' w hw w' hw'
    by_cases hww : w = w'
    · exact Or.inl ⟨Subsingleton.elim _ _, hww⟩
    · right
      rcases hw with hw | hw <;> rcases hw' with hw' | hw'
      · exact absurd (hw.trans hw'.symm) hww
      · rw [hw, hw']
        exact hend
      · rw [hw, hw', abs_sub_comm]
        exact hend
      · exact absurd (hw.trans hw'.symm) hww

/-- The curve of a graph is injective on `[0, 1]`. -/
theorem injOn_curve_graph {X : ℝ → ℝ} {p q : ℝ} (hpq : p < q) :
    InjOn (curve X (fun w => w) p q) (Icc 0 1) := by
  intro t _ t' _ e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [curve_val_one] at e1
  exact param_injective hpq e1

/-- The curve starts at the boundary point `(0, Y p)`. -/
theorem curve_zero (X Y : ℝ → ℝ) (p q : ℝ) : curve X Y p q 0 = pt 0 (Y p) := by
  rw [curve, param_zero, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero]

/-- The curve ends at the boundary point `(0, Y q)`. -/
theorem curve_one (X Y : ℝ → ℝ) (p q : ℝ) : curve X Y p q 1 = pt 0 (Y q) := by
  rw [curve, param_one, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero]

/-- Two boundary points of the half-plane in one connected component of a set whose points have
countably many second coordinates have the same second coordinate. -/
theorem eq_of_connectedComponentIn_pt_eq
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable) {y y' : ℝ}
    (hy' : pt 0 y' ∈ Z)
    (h : connectedComponentIn Z (pt 0 y) = connectedComponentIn Z (pt 0 y')) : y = y' := by
  have hmem : pt 0 y' ∈ connectedComponentIn Z (pt 0 y) := by
    rw [h]
    exact mem_connectedComponentIn hy'
  have := val_one_eq_of_mem_connectedComponentIn hZc hmem
  rw [pt_val_one, pt_val_one] at this
  exact this.symm

/-- **The ribbons over two graphs with the same ends are isotopic.**  The ribbons over the
graphs of two positive functions `X₀` and `X₁`, cut off at the same end points `(0, p)` and
`(0, q)`, with the same height function, are isotopic tangles: the graph moves along the
straight line from `X₀` to `X₁`. -/
theorem isotopic_arcTangle_graphRibbon {X₀ X₁ H : ℝ → ℝ} {p q : ℝ} (hX₀ : ContDiff ℝ ∞ X₀)
    (hX₀' : ∀ w, 0 < X₀ w) (hX₁ : ContDiff ℝ ∞ X₁) (hX₁' : ∀ w, 0 < X₁ w)
    (hH : ContDiff ℝ ∞ H) (hpq : p < q) (hend : 1 / 2 < |H p - H q|)
    (hZ : pt 0 p ∈ Z ∧ pt 0 q ∈ Z) (ε₁ ε₂ : L) :
    (arcTangle (isTangleParam_graphRibbon hX₀ hX₀' hH hpq hend hZ) ε₁ ε₂).IsotopicB
      (arcTangle (isTangleParam_graphRibbon hX₁ hX₁' hH hpq hend hZ) ε₁ ε₂) := by
  have hpos : ∀ u w, 0 < Height.mix X₀ X₁ u w := by
    intro u w
    have := Height.lt_mix (hX₀' w) (hX₁' w) u
    simpa using this
  refine ⟨0, 1, fun _ i => i.elim0,
    fun u _ => ribbonBand (Height.mix X₀ X₁ u) (fun w => w) H p q,
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩,
    fun u _ => isTangleParam_graphRibbon (Height.contDiff_mix_apply hX₀ hX₁ u) (hpos u) hH hpq
      hend hZ, ?_, ?_⟩
  · have hpar : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ => param p q P.2.1) :=
      (contDiff_param p q).comp (contDiff_fst.comp contDiff_snd)
    have hx : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ =>
        Height.mix X₀ X₁ P.1 (param p q P.2.1) * cut p q (param p q P.2.1)) :=
      ((Height.contDiff_mix hX₀ hX₁).comp (contDiff_fst.prodMk hpar)).mul
        ((contDiff_cut p q).comp hpar)
    have hh : ContDiff ℝ ∞ (fun P : ℝ × ℝ × ℝ => H (param p q P.2.1) + 1 / 4 * P.2.2) :=
      (hH.comp hpar).add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
    have h1 := contMDiffOn_pt (E' := ℝ × ℝ × ℝ) (n := ∞) (T := univ ×ˢ bandRect)
      (x := fun P => Height.mix X₀ X₁ P.1 (param p q P.2.1) * cut p q (param p q P.2.1))
      (y := fun P => param p q P.2.1) hx.contDiffOn hpar.contDiffOn
      (fun P _ => mul_nonneg (hpos _ _).le (cut_nonneg _ _ _))
    exact h1.prodMk hh.contMDiff.contMDiffOn
  · have e : Height.mix X₀ X₁ 0 = X₀ := funext (Height.mix_zero _ _)
    beta_reduce
    rw [e]
    rfl
  · have e : Height.mix X₀ X₁ 1 = X₁ := funext (Height.mix_one _ _)
    beta_reduce
    rw [e]
    rfl

/-- **The class of a ribbon over a graph does not depend on its heights.**  Two ribbons over the
same graph, with end points `(0, p)` and `(0, q)`, `p < q`, which are boundary tangles, have the
same isotopy class, when the second coordinates of the points of the end locus take countably
many values, so that the two end points lie in different connected components of it. -/
theorem class_arcTangle_graphRibbon_eq
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable) {X H H' : ℝ → ℝ}
    {p q : ℝ} (hpq : p < q)
    (h : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand X (fun w => w) H p q))
    (h' : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand X (fun w => w) H' p q)) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle h ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) Z L) =
      Quot.mk _ (arcTangle h' ε₁ ε₂) := by
  refine class_arcTangle_verticalBand_eq (γ := curve X (fun w => w) p q)
    (η := fun t => H (param p q t)) (η' := fun t => H' (param p q t)) (r := 1 / 4)
    (r' := 1 / 4) (by norm_num) (by norm_num) h h' (injOn_curve_graph hpq) ?_ ε₁ ε₂
  have hq : curve X (fun w => w) p q 1 ∈ Z := (VerticalArcTangle.curve_mem h).2
  rw [curve_zero, curve_one] at *
  intro e
  exact hpq.ne (eq_of_connectedComponentIn_pt_eq hZc hq e)

/-! ### The tangle of two ribbons as a union -/

/-- The tangle of two ribbons has the bands and the ends of the tangles of its two ribbons. -/
theorem pairTangle_eq_union {X Y H : Fin 2 → ℝ → ℝ} {p q : Fin 2 → ℝ} (σ : Fin 2 → Bool → L)
    (h : IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)))
    (h₀ : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand (X 0) (Y 0) (H 0) (p 0) (q 0)))
    (h₁ : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand (X 1) (Y 1) (H 1) (p 1) (q 1))) :
    (pairTangle σ h).1 =
      ((arcTangle h₀ (σ 0 false) (σ 0 true)).1.1 ∪ (arcTangle h₁ (σ 1 false) (σ 1 true)).1.1,
        fun l => (arcTangle h₀ (σ 0 false) (σ 0 true)).1.2 l ∪
          (arcTangle h₁ (σ 1 false) (σ 1 true)).1.2 l) := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · change bandSystemSet _ _ = bandSystemSet _ _ ∪ bandSystemSet _ _
    rw [bandSystemSet_fin_zero_one, bandSystemSet_fin_zero_one, bandSystemSet, bandSet_fin_zero,
      empty_union, arcBandSet]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  · ext x
    change x ∈ bandEnds _ σ l ↔ _
    rw [mem_union, mem_arcTangle_ends, mem_arcTangle_ends]
    simp only [bandEnds, mem_ofPred_eq, Fin.exists_fin_two]

/-- A point of the half-plane is the point `pt` of its two coordinates. -/
theorem eq_pt (x : EuclideanHalfSpace 2) : x = pt (x.val 0) (x.val 1) := by
  apply EuclideanHalfSpace.ext
  ext i
  fin_cases i
  · change x.val 0 = (pt (x.val 0) (x.val 1)).val 0
    rw [pt_val_zero, max_eq_left x.2]
  · change x.val 1 = (pt (x.val 0) (x.val 1)).val 1
    rw [pt_val_one]

/-- A boundary point of the thickened half-plane on a ribbon over a curve
`w ↦ (X w * cut p q w, Y w)` with `X > 0` stands over one of the two end points of the curve. -/
theorem eq_pt_of_mem_boundary {X Y : ℝ → ℝ} {p q : ℝ} (hX0 : ∀ w, 0 < X w)
    {x : EuclideanHalfSpace 2 × ℝ} {w : ℝ} (hw : w ∈ Icc p q)
    (h0 : x.1.val 0 = X w * cut p q w) (h1 : x.1.val 1 = Y w)
    (hb : x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) :
    (w = p ∨ w = q) ∧ x.1 = pt 0 (Y w) := by
  have hb1 : x.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    TangleStack.mem_boundary_prod_real_iff.1 hb
  rw [eq_pt x.1, pt_mem_boundary_iff, h0] at hb1
  have hc : cut p q w = 0 := by
    have h1 := cut_nonneg p q w
    have h2 := hX0 w
    nlinarith
  refine ⟨?_, ?_⟩
  · rcases cut_eq_zero_iff.1 hc with h | h
    · exact Or.inl (le_antisymm h hw.1)
    · exact Or.inr (le_antisymm hw.2 h)
  · rw [eq_pt x.1, h0, hc, mul_zero, h1]

/-! ### The two arcs -/

section Arcs

/-- The heights of the two ends of the near arc differ by more than `1/2`. -/
theorem half_lt_abs_near : (1 : ℝ) / 2 < |smoothAbs (-8) - smoothAbs 9| := by
  rw [smoothAbs_of_le_neg (by norm_num), smoothAbs_of_ge (by norm_num)]
  norm_num

/-- The heights of the two ends of the far arc differ by more than `1/2`. -/
theorem half_lt_abs_far : (1 : ℝ) / 2 < |-smoothAbs (-10) - -smoothAbs 9| := by
  rw [smoothAbs_of_le_neg (by norm_num), smoothAbs_of_ge (by norm_num)]
  norm_num

variable (hZ : pt 0 (-8) ∈ Z ∧ pt 0 9 ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)

/-- The near arc: the tangle of the ribbon over the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁`, `-8 ≤ x₁ ≤ 9`, at the heights `smoothAbs x₁`.  It
joins the boundary points `(0, -8)` and `(0, 9)`. -/
def nearArc : StatedTangle (𝓡∂ 2) Z Unit :=
  arcTangle (isTangleParam_graphRibbon (X := fun w => Real.exp (-smoothAbs w))
    (H := fun w => smoothAbs w) (p := -8) (q := 9)
    (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => Real.exp_pos _)
    contDiff_smoothAbs (by norm_num) half_lt_abs_near ⟨hZ.1, hZ.2.1⟩) () ()

/-- The far arc: the tangle of the ribbon over the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) 9 x₁`, `-10 ≤ x₁ ≤ 9`, at the heights `-smoothAbs x₁`.  It
joins the boundary points `(0, -10)` and `(0, 9)`, and passes outside the near arc. -/
def farArc : StatedTangle (𝓡∂ 2) Z Unit :=
  arcTangle (isTangleParam_graphRibbon (X := fun w => Real.exp (smoothAbs w))
    (H := fun w => -smoothAbs w) (p := -10) (q := 9)
    (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => Real.exp_pos _)
    contDiff_smoothAbs.neg (by norm_num) half_lt_abs_far ⟨hZ.2.2.1, hZ.2.2.2⟩) () ()

/-- The set of points of the near arc. -/
theorem nearArc_fst : (nearArc hZ).1.1 = zeroLow := by
  rw [nearArc, arcTangle_bands, zeroLow,
    image_ribbonBand (fun w => (Real.exp_pos _).le) (by norm_num)]

/-- The set of points of the far arc. -/
theorem farArc_fst : (farArc hZ).1.1 = zeroHigh 9 := by
  rw [farArc, arcTangle_bands, zeroHigh,
    image_ribbonBand (fun w => (Real.exp_pos _).le) (by norm_num)]

/-- The near arc stacked above the far arc is isotopic to the `0`-smoothing of the crossing. -/
theorem stack_nearArc_farArc_isotopic :
    ((nearArc hZ).stack (farArc hZ)).IsotopicB
      (zeroTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ()) := by
  have key : ∀ p ∈ (nearArc hZ).1.1, ∀ q ∈ (farArc hZ).1.1, q.2 < p.2 := by
    intro p hp q hq
    rw [nearArc_fst] at hp
    rw [farArc_fst] at hq
    obtain ⟨w, -, -, -, h2⟩ := mem_zeroLow.1 hp
    obtain ⟨w', -, -, -, h2'⟩ := mem_zeroHigh.1 hq
    have h3 := one_le_smoothAbs w
    have h3' := one_le_smoothAbs w'
    have h4 := abs_le.1 h2
    have h4' := abs_le.1 h2'
    linarith
  refine StatedTangle.stack_isotopic_union (fun p hp q hq _ => key p hp q hq)
    (fun p hp q hq _ _ _ => key p hp q hq) ?_
  exact pairTangle_eq_union
    (X := ![fun w => Real.exp (-smoothAbs w), fun w => Real.exp (smoothAbs w)])
    (Y := ![fun w => w, fun w => w]) (H := ![fun w => smoothAbs w, fun w => -smoothAbs w])
    (p := ![-8, -10]) (q := ![9, 9]) _ _ _ _

end Arcs

end Skein.HalfPlaneCrossing
