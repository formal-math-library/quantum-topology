/-
A diameter inserted into the upper disc of the multiplication 1-tangle.
-/
import Canon.Lemmas.Planar.MultiplicationExchange

/-!
# A diameter inserted into a disc of the multiplication tangle

The multiplication `1`-tangle has the discs `D₁` above `D₂` on the imaginary axis and three
strings on that axis.  When a tangle without internal discs whose one string is the vertical
diameter is inserted into `D₁`, the upper and the middle string are joined through the diameter.
The result is a tangle with the one internal disc `D₂` and two strings, from `i` down to the
marked point `-i / 4` of the disc and from its marked point `-3 i / 4` down to `-i`; it is black
on the right of the imaginary axis and its two stars are on the left.

* `PlanarAlgebra.MulPicture.lowTangle`: the tangle with the lower disc alone.
* `PlanarAlgebra.MulPicture.isComposite_mulTangle`: it is a composite, at the first internal
  disc, of the multiplication tangle with a tangle of the vertical diameter that is black on the
  right and has its star on the left.
* `PlanarAlgebra.MulPicture.eq_refl_of_isRenumbering_mulTangle`: a diffeomorphism of the
  multiplication tangle onto itself keeps each of its two internal discs.
-/

open Set Complex Metric PlanarCurve
open scoped ContDiff

noncomputable section

namespace PlanarAlgebra.MulPicture

/-! ### Arcs on the imaginary axis -/

/-- The segment of the imaginary axis from the height `p` to the height `q`. -/
def axisArc (p q t : ℝ) : ℂ := axisPt (p + (q - p) * t)

theorem hasDerivAt_axisArc (p q t : ℝ) : HasDerivAt (axisArc p q) (axisPt (q - p)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (q - p) * t) (q - p) t := by
    simpa using (hasDerivAt_id t).const_mul (q - p)
  have h : HasDerivAt (fun t : ℝ => p + (q - p) * t) (q - p) t := h1.const_add p
  exact (h.ofReal_comp).mul_const I

theorem mem_image_axisArc {p q : ℝ} (h : q < p) (z : ℂ) :
    z ∈ axisArc p q '' Icc 0 1 ↔ z.re = 0 ∧ z.im ∈ Icc q p := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨axisPt_re _, ?_⟩
    rw [axisArc, axisPt_im]
    constructor <;> nlinarith [ht.1, ht.2]
  · rintro ⟨hre, him⟩
    refine ⟨(p - z.im) / (p - q), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [him.2]) (by linarith)
    · rw [div_le_one (by linarith)]; linarith [him.1]
    · conv_rhs => rw [eq_axisPt hre]
      rw [axisArc]
      congr 1
      have hne : p - q ≠ 0 := by linarith
      field_simp
      ring

/-- The heights at which the two arcs of the tangle with the lower disc alone start. -/
def lowTop : Fin 2 → ℝ := ![1, -3 / 4]

/-- The heights at which the two arcs of the tangle with the lower disc alone end. -/
def lowBot : Fin 2 → ℝ := ![-1 / 4, -1]

theorem lowBot_lt_lowTop (a : Fin 2) : lowBot a < lowTop a := by
  fin_cases a <;> norm_num [lowTop, lowBot]

/-- The two arcs of the tangle with the lower disc alone, on the imaginary axis: from `i` to
`-i / 4` and from `-3 i / 4` to `-i`. -/
def lowCurves : CurveSystem where
  m := 2
  l := 0
  curve := Sum.elim (fun a => axisArc (lowTop a) (lowBot a)) fun c => c.elim0
  smooth := by
    rintro (a | c)
    · exact (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_const
    · exact c.elim0
  regular := by
    rintro (a | c) t
    · show deriv (axisArc (lowTop a) (lowBot a)) t ≠ 0
      rw [(hasDerivAt_axisArc _ _ t).deriv]
      intro h
      have := congrArg Complex.im h
      rw [axisPt_im] at this
      simp at this
      linarith [lowBot_lt_lowTop a]
    · exact c.elim0
  injOn_arc := fun a s _ t _ h => by
    have h' := congrArg Complex.im
      (show axisArc (lowTop a) (lowBot a) s = axisArc (lowTop a) (lowBot a) t from h)
    rw [axisArc, axisArc, axisPt_im, axisPt_im] at h'
    have := lowBot_lt_lowTop a
    nlinarith
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | c') hab
    · rw [Set.disjoint_left]
      intro z hz hz'
      have h1 := ((mem_image_axisArc (lowBot_lt_lowTop a) z).1 hz).2
      have h2 := ((mem_image_axisArc (lowBot_lt_lowTop b) z).1 hz').2
      have hne : a ≠ b := fun h => hab (by rw [h])
      fin_cases a <;> fin_cases b <;> simp [lowTop, lowBot] at h1 h2 hne <;>
        linarith [h1.1, h1.2, h2.1, h2.2]
    · exact c'.elim0
    · exact c.elim0
    · exact c.elim0

theorem mem_lowCurves_support (z : ℂ) :
    z ∈ lowCurves.support ↔ z.re = 0 ∧ ∃ a, z.im ∈ Icc (lowBot a) (lowTop a) := by
  simp only [CurveSystem.support, mem_iUnion]
  constructor
  · rintro ⟨a | c, h⟩
    · exact ⟨((mem_image_axisArc (lowBot_lt_lowTop a) z).1 h).1, a,
        ((mem_image_axisArc (lowBot_lt_lowTop a) z).1 h).2⟩
    · exact c.elim0
  · rintro ⟨hre, a, ha⟩
    exact ⟨.inl a, (mem_image_axisArc (lowBot_lt_lowTop a) z).2 ⟨hre, ha⟩⟩

/-- The height of the end `(a, b)` of the arcs of the tangle with the lower disc alone. -/
def lowEnd (x : Fin 2 × Bool) : ℝ := bif x.2 then lowBot x.1 else lowTop x.1

theorem lowCurves_endpoint (x : Fin lowCurves.m × Bool) :
    lowCurves.endpoint x = axisPt (lowEnd x) := by
  obtain ⟨a, b⟩ := x
  cases b
  · show axisArc (lowTop a) (lowBot a) 0 = axisPt (lowTop a)
    simp [axisArc]
  · show axisArc (lowTop a) (lowBot a) 1 = axisPt (lowBot a)
    simp [axisArc]

/-- The discs of the multiplication tangle that are kept: the outer disc and the disc `D₂`. -/
def lowIdx : Fin 2 → Fin 3 := ![0, 2]

/-- The disc that carries the end `(a, b)`: the first arc runs from the outer disc to the
internal disc and the second arc from the internal disc to the outer disc. -/
def lowDisc (x : Fin 2 × Bool) : Fin 2 := bif x.2 then x.1 + 1 else x.1

theorem lowEnd_injective : Function.Injective lowEnd := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  fin_cases a <;> fin_cases a' <;> cases b <;> cases b' <;>
    simp [lowEnd, lowTop, lowBot] at h ⊢ <;> norm_num at h

theorem lowEnd_mem (x : Fin 2 × Bool) : axisPt (lowEnd x) ∈ mulMarks (lowIdx (lowDisc x)) := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> cases b <;> simp [lowEnd, lowDisc, lowIdx, mulMarks, lowTop, lowBot]

theorem exists_lowEnd_of_mem {i : Fin 2} {p : ℂ} (hp : p ∈ mulMarks (lowIdx i)) :
    ∃ x, lowDisc x = i ∧ axisPt (lowEnd x) = p := by
  fin_cases i <;> simp only [lowIdx, mulMarks, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_insert,
    Finset.mem_singleton] at hp
  · rcases hp with rfl | rfl
    · exact ⟨(0, false), rfl, by simp [lowEnd, lowTop]⟩
    · exact ⟨(1, true), rfl, by simp [lowEnd, lowBot]⟩
  · rcases hp with rfl | rfl
    · exact ⟨(0, true), rfl, by simp [lowEnd, lowBot]⟩
    · exact ⟨(1, false), rfl, by simp [lowEnd, lowTop]⟩

theorem lowEnd_ne_mulCentre (x : Fin 2 × Bool) (i : Fin 2) :
    lowEnd x - mulCentre (lowIdx i) ≠ 0 := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> cases b <;> fin_cases i <;>
    simp [lowEnd, mulCentre, lowIdx, lowTop, lowBot] <;> norm_num

theorem deriv_lowCurves (a : Fin lowCurves.m) (t : ℝ) :
    deriv (lowCurves.curve (.inl a)) t = axisPt (lowBot a - lowTop a) :=
  (hasDerivAt_axisArc _ _ t).deriv

/-! ### The diagram with the lower disc alone -/

/-- The diagram of the tangle with the lower disc alone: the disc `D₂` of radius `1 / 4` about
`-i / 2`, of colour `1` as the outer disc, with the marked points of the multiplication tangle
on the two circles, and the two arcs of the imaginary axis between them. -/
def lowDiagram : PlanarDiagram where
  n := 1
  chart := fun i => mulChart (lowIdx i)
  chart_diffeo := fun i => mulDiagram.chart_diffeo (lowIdx i)
  chart_zero := rfl
  inside := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact mulDiagram.inside (1 : Fin 2)
  disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  colour := fun _ => 1
  marks := fun i => mulMarks (lowIdx i)
  card_marks := fun i => mulDiagram.card_marks (lowIdx i)
  marks_sub := fun i => mulDiagram.marks_sub (lowIdx i)
  curves := lowCurves
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨hre, a, ha⟩ := (mem_lowCurves_support z).1 hz
    have hz' := eq_axisPt hre
    have h1 : z.im ≠ lowTop a := fun h => hne ⟨(a, false), by
      rw [lowCurves_endpoint, hz', h]; rfl⟩
    have h2 : z.im ≠ lowBot a := fun h => hne ⟨(a, true), by
      rw [lowCurves_endpoint, hz', h]; rfl⟩
    have h3 : lowBot a < z.im := lt_of_le_of_ne ha.1 (Ne.symm h2)
    have h4 : z.im < lowTop a := lt_of_le_of_ne ha.2 h1
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hz', norm_axisPt, abs_lt]
      fin_cases a <;> simp [lowTop, lowBot] at h3 h4 <;> constructor <;> linarith
    · simp only [mem_iUnion, not_exists]
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show z ∉ mulChart (Fin.succ (1 : Fin 2)) '' closedBall 0 1
      rw [mulChart_image_closedBall_succ, hz', mem_closedBall, dist_axisPt, not_le]
      fin_cases a <;> simp [lowTop, lowBot] at h3 h4 ⊢ <;>
        rw [lt_abs] <;> first | (left; linarith) | (right; linarith)
  transversal := fun x i _ => by
    show (starRingEnd ℂ ((mulChart (lowIdx i)).symm (lowCurves.endpoint x)) *
      fderiv ℝ (⇑(mulChart (lowIdx i)).symm) (lowCurves.endpoint x)
        (deriv (lowCurves.curve (.inl x.1)) (bif x.2 then 1 else 0))).re ≠ 0
    rw [lowCurves_endpoint, mulChart_symm_axisPt, deriv_lowCurves, fderiv_mulChart_symm,
      conj_axisPt_mul_re]
    have hs : mulScale (lowIdx i) ≠ 0 := by fin_cases i <;> simp [mulScale, lowIdx]
    exact mul_ne_zero (mul_ne_zero hs (lowEnd_ne_mulCentre x i))
      (mul_ne_zero hs (by linarith [lowBot_lt_lowTop x.1]))
  ends := by
    refine ⟨fun x _ => ⟨lowDisc x, ?_⟩, fun x _ y _ h => ?_, fun p ⟨i, hi⟩ => ?_⟩
    · rw [lowCurves_endpoint]
      exact lowEnd_mem x
    · rw [lowCurves_endpoint, lowCurves_endpoint] at h
      exact lowEnd_injective (axisPt_injective h)
    · obtain ⟨x, -, rfl⟩ := exists_lowEnd_of_mem hi
      exact ⟨x, trivial, lowCurves_endpoint x⟩

theorem lowDiagram_disc_one : lowDiagram.disc 1 = closedBall (axisPt (-1 / 2)) (1 / 4) :=
  quarterAt_image_closedBall _

/-- The complement of the diagram: the points of the open unit disc off the imaginary axis and
outside the internal disc. -/
theorem mem_lowDiagram_complement (z : ℂ) :
    z ∈ lowDiagram.complement ↔ z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re ≠ 0 ∧
      1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2 := by
  have hd : z ∈ ⋃ i : Fin lowDiagram.n, lowDiagram.disc i.succ ↔
      dist z (axisPt (-1 / 2)) ≤ 1 / 4 := by
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have h0 : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst h0
      have hi' : z ∈ lowDiagram.disc 1 := hi
      rwa [lowDiagram_disc_one, mem_closedBall] at hi'
    · intro h
      exact ⟨(0 : Fin 1), lowDiagram_disc_one.symm ▸ mem_closedBall.2 h⟩
  rw [PlanarDiagram.complement, mem_sdiff, mem_ball_zero_iff, mem_union, hd, norm_lt_one_iff,
    ← lt_dist_axisPt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    refine ⟨h1, fun hre => ?_, h2.2⟩
    have hns : ∀ a, z.im ∉ Icc (lowBot a) (lowTop a) := fun a ha =>
      h2.1 ((mem_lowCurves_support z).2 ⟨hre, a, ha⟩)
    have h4 := (lt_dist_axisPt_iff z (-1 / 2)).1 h2.2
    rw [hre] at h1 h4
    have ha0 : ¬((-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1) := hns 0
    have ha1 : ¬((-1 : ℝ) ≤ z.im ∧ z.im ≤ -3 / 4) := hns 1
    by_cases hA : -1 / 4 ≤ z.im
    · exact ha0 ⟨hA, by nlinarith⟩
    · by_cases hC : z.im ≤ -3 / 4
      · exact ha1 ⟨by nlinarith, hC⟩
      · nlinarith
  · rintro ⟨h1, hre, h4⟩
    refine ⟨h1, fun h => ?_⟩
    rcases h with hs | h
    · exact hre ((mem_lowCurves_support z).1 hs).1
    · exact absurd h4 (not_lt.2 h)

/-- The part of the open unit disc outside the closed disc of radius `1 / 4` about `-i / 2`, on
the side `0 < ε re z` of the imaginary axis. -/
def lowSide (ε : ℝ) : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < ε * z.re ∧ 1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2}

theorem mulSide_subset_lowSide (ε : ℝ) : mulSide ε ⊆ lowSide ε :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩

theorem notMem_lowSide_one {x : ℂ} (hx : x ∈ lowSide (-1)) : x ∉ lowSide 1 := fun h => by
  have h1 := h.2.1
  have h2 := hx.2.1
  linarith

theorem lowDiagram_complement_eq : lowDiagram.complement = lowSide 1 ∪ lowSide (-1) := by
  ext z
  rw [mem_lowDiagram_complement]
  simp only [lowSide, mem_union, mem_ofPred_eq, one_mul, neg_one_mul, neg_pos]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases lt_or_gt_of_ne h2 with h | h
    · exact Or.inr ⟨h1, h, h3⟩
    · exact Or.inl ⟨h1, h, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2.ne', h3⟩
    · exact ⟨h1, h2.ne, h3⟩

theorem lowDiagram_complement_inter_pos :
    lowDiagram.complement ∩ {z | 0 < z.re} = lowSide 1 := by
  ext z
  simp only [lowDiagram_complement_eq, lowSide, mem_inter_iff, mem_union, mem_ofPred_eq, one_mul,
    neg_one_mul, neg_pos]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact h
    · exact absurd hp (not_lt.2 h.2.1.le)
  · exact fun h => ⟨Or.inl h, h.2.1⟩

theorem lowDiagram_complement_inter_neg :
    lowDiagram.complement ∩ {z | z.re < 0} = lowSide (-1) := by
  ext z
  simp only [lowDiagram_complement_eq, lowSide, mem_inter_iff, mem_union, mem_ofPred_eq, one_mul,
    neg_one_mul, neg_pos]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact absurd hp (not_lt.2 h.2.1.le)
    · exact h
  · exact fun h => ⟨Or.inr h, h.2.1⟩

theorem lowDiagram_complement_subset :
    lowDiagram.complement ⊆ {z : ℂ | 0 < z.re} ∪ {z | z.re < 0} := fun z hz => by
  rcases lt_or_gt_of_ne ((mem_lowDiagram_complement z).1 hz).2.1 with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem mem_ball_axisPt_iff (z : ℂ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    z ∈ ball (axisPt c) r ↔ z.re ^ 2 + (z.im - c) ^ 2 < r ^ 2 := by
  rw [mem_ball, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' hr]
  simp [axisPt]

/-- The part of the open disc of radius `3 / 8` about `i / 2` on the side `0 < ε re z` of the
imaginary axis: it covers the place of the upper disc of the multiplication tangle. -/
def upperPart (ε : ℝ) : Set ℂ := ball (axisPt (1 / 2)) (3 / 8) ∩ {z | 0 < ε * z.re}

theorem convex_upperPart (ε : ℝ) : Convex ℝ (upperPart ε) := by
  refine (convex_ball _ _).inter ?_
  have h : {z : ℂ | 0 < ε * z.re} = (ε • Complex.reLm) ⁻¹' Ioi 0 := by
    ext z
    simp
  rw [h]
  exact (convex_Ioi 0).linear_preimage _

theorem lowSide_eq (ε : ℝ) : lowSide ε = mulSide ε ∪ upperPart ε := by
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : 1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2
    · exact Or.inl ⟨h1, h2, h, h3⟩
    · exact Or.inr ⟨(mem_ball_axisPt_iff z _ (by norm_num)).2 (by nlinarith [not_lt.1 h]), h2⟩
  · rintro (h | ⟨hb, h2⟩)
    · exact mulSide_subset_lowSide ε h
    · have hb' := (mem_ball_axisPt_iff z _ (by norm_num)).1 hb
      have h5 : z.im < 7 / 8 := by nlinarith [sq_nonneg z.re]
      have h6 : 1 / 8 < z.im := by nlinarith [sq_nonneg z.re]
      exact ⟨by nlinarith, h2, by nlinarith [sq_nonneg z.re]⟩

/-- Each side of the imaginary axis outside the lower disc is connected: it is the side outside
both discs of the multiplication tangle together with the place of the upper disc. -/
theorem isPreconnected_lowSide {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : IsPreconnected (lowSide ε) := by
  rw [lowSide_eq]
  have hm : IsPreconnected (mulSide ε) := by
    rcases hε with rfl | rfl
    exacts [isPreconnected_mulSide_one, isPreconnected_mulSide_neg_one]
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine IsPreconnected.union (xy (ε * (5 / 16)) (1 / 2)) ?_ ?_ hm
    (convex_upperPart ε).isPreconnected
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [xy_re, xy_im] <;> nlinarith
  · refine ⟨(mem_ball_axisPt_iff _ _ (by norm_num)).2 ?_, ?_⟩
    · simp only [xy_re, xy_im]
      nlinarith
    · show 0 < ε * (xy (ε * (5 / 16)) (1 / 2)).re
      rw [xy_re]
      nlinarith

/-- The right region is the connected component of each of its points. -/
theorem component_lowSide_one {x : ℂ} (hx : x ∈ lowSide 1) :
    connectedComponentIn lowDiagram.complement x = lowSide 1 := by
  rw [← lowDiagram_complement_inter_pos] at hx ⊢
  exact connectedComponentIn_eq_inter_of_isPreconnected lowDiagram_complement_subset
    (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_lt Complex.continuous_re continuous_const) disjoint_pos_neg
    (lowDiagram_complement_inter_pos ▸ isPreconnected_lowSide (Or.inl rfl)) hx

/-- The left region is the connected component of each of its points. -/
theorem component_lowSide_neg_one {x : ℂ} (hx : x ∈ lowSide (-1)) :
    connectedComponentIn lowDiagram.complement x = lowSide (-1) := by
  rw [← lowDiagram_complement_inter_neg] at hx ⊢
  exact connectedComponentIn_eq_inter_of_isPreconnected
    (fun z hz => (lowDiagram_complement_subset hz).symm)
    (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) disjoint_pos_neg.symm
    (lowDiagram_complement_inter_neg ▸ isPreconnected_lowSide (Or.inr rfl)) hx

theorem xy_mem_lowSide_neg_one : xy (-(1 / 2)) 0 ∈ lowSide (-1) :=
  mulSide_subset_lowSide _ xy_mem_mulSide_neg_one

/-- The tangle with the lower disc alone: the disc `D₂` of the multiplication tangle, a string
from `i` down to its marked point `-i / 4` and a string from its marked point `-3 i / 4` down to
`-i`; the region to the right of the imaginary axis is black, the region to the left is white,
and the star of each of the two discs is the left half of its circle. -/
def lowTangle : PlanarTangle where
  diagram := lowDiagram
  black := lowSide 1
  black_sub := fun z hz => by rw [lowDiagram_complement_eq]; exact Or.inl hz
  black_union := fun x hx => (component_lowSide_one hx).le
  alternate := by
    intro x hx y hy hne _
    rw [lowDiagram_complement_eq] at hx hy
    rcases hx with hx' | hx' <;> rcases hy with hy' | hy'
    · exact absurd ((component_lowSide_one hx').trans (component_lowSide_one hy').symm) hne
    · exact iff_of_true hx' (notMem_lowSide_one hy')
    · exact iff_of_false (notMem_lowSide_one hx') (not_not.2 hy')
    · exact absurd ((component_lowSide_neg_one hx').trans
        (component_lowSide_neg_one hy').symm) hne
  star := fun i => mulStar (lowIdx i)
  star_zero := fun i hi => absurd hi one_ne_zero
  star_spec := fun i _ => ⟨⟨leftPt (lowIdx i), leftPt_mem (lowIdx i), rfl⟩, xy (-(1 / 2)) 0,
    ⟨lowDiagram_complement_eq ▸ Or.inr xy_mem_lowSide_neg_one,
      notMem_lowSide_one xy_mem_lowSide_neg_one⟩,
    (component_lowSide_neg_one xy_mem_lowSide_neg_one).symm ▸
      (mulStar_subset_closure (lowIdx i)).trans (closure_mono (mulSide_subset_lowSide _))⟩

/-! ### The insertion -/

theorem quarterAt_axisPt (c y : ℝ) : quarterAt (axisPt c) (axisPt y) = axisPt (y / 4 + c) := by
  rw [quarterAt_apply]
  simp only [axisPt]
  push_cast
  ring

theorem quarterAt_axisPt_re (c : ℝ) (z : ℂ) : (quarterAt (axisPt c) z).re = z.re / 4 := by
  rw [quarterAt_apply]
  simp [axisPt]
  ring

theorem quarterAt_axisPt_im (c : ℝ) (z : ℂ) : (quarterAt (axisPt c) z).im = z.im / 4 + c := by
  rw [quarterAt_apply]
  simp [axisPt]
  ring

/-- The vertical diameter in coordinates. -/
theorem mem_segment_neg_I_I (z : ℂ) :
    z ∈ segment ℝ (-I) I ↔ z.re = 0 ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨by simp, ?_⟩
    have him : ((1 - θ) • -I + θ • I : ℂ).im = 2 * θ - 1 := by
      simp
      ring
    rw [him]
    constructor <;> linarith [hθ.1, hθ.2]
  · rintro ⟨hre, him⟩
    refine ⟨(z.im + 1) / 2, ⟨by linarith [him.1], by linarith [him.2]⟩, ?_⟩
    apply Complex.ext
    · simp [hre]
    · simp
      ring

/-- A composite with strings.  Let `S` be a tangle without internal discs whose string is the
vertical diameter, with the marked points `i` and `-i`, black on the right and with its star on
the left half of the unit circle.  Inserted into the upper disc `D₁` of the multiplication
tangle by `z ↦ z / 4 + i / 2`, it gives the tangle with the lower disc alone: the disc `D₂`
becomes the first disc, and the upper string, the diameter and the middle string make up one
string. -/
theorem isComposite_mulTangle {S : PlanarTangle} (hn : S.diagram.n = 0)
    (hm : (↑(S.diagram.marks 0) : Set ℂ) = {I, -I})
    (hstar : S.star 0 = sphere 0 1 ∩ {z | z.re < 0})
    (hs : S.diagram.curves.support = segment ℝ (-I) I)
    (hb : S.black = ball 0 1 ∩ {z | 0 < z.re}) :
    mulTangle.IsComposite 1 S lowTangle := by
  have hrefl : ∀ T : PlanarTangle, T.Equiv T := fun T =>
    ⟨Homeomorph.refl ℂ, mulDiagram.chart_diffeo 0, image_id _, rfl, fun i j hij => by
      obtain rfl : i = j := Fin.ext hij
      exact ⟨image_id _, rfl, image_id _, image_id _⟩, image_id _, image_id _⟩
  have hre := quarterAt_axisPt_re (1 / 2)
  have him := quarterAt_axisPt_im (1 / 2)
  refine ⟨mulTangle, S, quarterAt (axisPt (1 / 2)), 1, hrefl _, hrefl _,
    isOrientedDiffeo_quarterAt _, rfl, by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : quarterAt (axisPt (1 / 2)) I = axisPt (3 / 4) := by
      rw [← axisPt_one, quarterAt_axisPt]
      norm_num
    have e2 : quarterAt (axisPt (1 / 2)) (-I) = axisPt (1 / 4) := by
      rw [← axisPt_neg_one, quarterAt_axisPt]
      norm_num
    rw [hm, image_pair, e1, e2]
    show _ = (↑(mulMarks 1) : Set ℂ)
    simp [mulMarks]
  · rw [hstar]
    show quarterAt (axisPt (1 / 2)) '' (sphere 0 1 ∩ {z | z.re < 0}) = mulStar 1
    rw [mulStar_eq]
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have hz0 : z.re < 0 := hz'
      exact ⟨⟨z, hz, rfl⟩, by rw [hre]; linarith⟩
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      have hw' : (quarterAt (axisPt (1 / 2)) z).re < 0 := hw
      rw [hre] at hw'
      exact ⟨z, ⟨hz, show z.re < 0 by linarith⟩, rfl⟩
  · rw [hn]
    rfl
  · intro j r hj hr
    have hj3 : (j : ℕ) < 3 := j.isLt
    have hj1 : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
    have hr2 : (r : ℕ) < 2 := r.isLt
    rw [hn] at hr
    obtain h0 | h2 : (j : ℕ) = 0 ∨ (j : ℕ) = 2 := by omega
    · obtain rfl : j = 0 := Fin.ext h0
      obtain rfl : r = 0 := Fin.ext (by simpa using hr)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain rfl : j = 2 := Fin.ext h2
      obtain rfl : r = 1 := Fin.ext (hr.trans rfl)
      exact ⟨rfl, rfl, rfl, rfl⟩
  · intro j r hj
    have hj1 : (j : ℕ) < S.diagram.n + 1 := j.isLt
    exact absurd (Fin.ext (by simp only [Fin.val_zero]; omega)) hj
  · rw [hs]
    ext z
    show z ∈ lowCurves.support ↔
      z ∈ mulCurves.support ∪ quarterAt (axisPt (1 / 2)) '' segment ℝ (-I) I
    have himg : z ∈ quarterAt (axisPt (1 / 2)) '' segment ℝ (-I) I ↔
        z.re = 0 ∧ z.im ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨h1, h2⟩ := (mem_segment_neg_I_I w).1 hw
        rw [hre, him, h1]
        exact ⟨by norm_num, by constructor <;> linarith [h2.1, h2.2]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨(quarterAt (axisPt (1 / 2))).symm z, (mem_segment_neg_I_I _).2 ?_,
          (quarterAt (axisPt (1 / 2))).apply_symm_apply z⟩
        have e1 := hre ((quarterAt (axisPt (1 / 2))).symm z)
        have e2 := him ((quarterAt (axisPt (1 / 2))).symm z)
        rw [Homeomorph.apply_symm_apply] at e1 e2
        exact ⟨by linarith, by constructor <;> linarith [h2.1, h2.2]⟩
    rw [mem_lowCurves_support, mem_union, mem_mulCurves_support, himg]
    constructor
    · rintro ⟨h0, a, ha⟩
      fin_cases a
      · obtain ⟨ha1, ha2⟩ : (-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1 := ha
        by_cases hA : 3 / 4 ≤ z.im
        · exact Or.inl ⟨h0, 0, (⟨hA, ha2⟩ : (3 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1)⟩
        · by_cases hB : 1 / 4 ≤ z.im
          · exact Or.inr ⟨h0, hB, (not_le.1 hA).le⟩
          · exact Or.inl ⟨h0, 1, (⟨ha1, (not_le.1 hB).le⟩ :
              (-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 4)⟩
      · obtain ⟨ha1, ha2⟩ : (-1 : ℝ) ≤ z.im ∧ z.im ≤ -3 / 4 := ha
        exact Or.inl ⟨h0, 2, (⟨ha1, ha2⟩ : (-1 : ℝ) ≤ z.im ∧ z.im ≤ -3 / 4)⟩
    · rintro (⟨h0, a, ha⟩ | ⟨h0, ha⟩)
      · refine ⟨h0, ?_⟩
        fin_cases a
        · obtain ⟨ha1, ha2⟩ : (3 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1 := ha
          exact ⟨0, (⟨by linarith, ha2⟩ : (-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1)⟩
        · obtain ⟨ha1, ha2⟩ : (-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 4 := ha
          exact ⟨0, (⟨ha1, by linarith⟩ : (-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1)⟩
        · obtain ⟨ha1, ha2⟩ : (-1 : ℝ) ≤ z.im ∧ z.im ≤ -3 / 4 := ha
          exact ⟨1, (⟨ha1, ha2⟩ : (-1 : ℝ) ≤ z.im ∧ z.im ≤ -3 / 4)⟩
      · exact ⟨h0, 0, (⟨by linarith [ha.1], by linarith [ha.2]⟩ :
          (-1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 1)⟩
  · rw [hb]
    rintro w (hw | ⟨z, ⟨hz, hz'⟩, rfl⟩)
    · exact mulSide_subset_lowSide 1 hw
    · have hz1 : z.re ^ 2 + z.im ^ 2 < 1 := (norm_lt_one_iff z).1 (mem_ball_zero_iff.1 hz)
      have hz2 : 0 < z.re := hz'
      have him1 : z.im < 1 := by nlinarith [sq_nonneg z.re]
      have him2 : -1 < z.im := by nlinarith [sq_nonneg z.re]
      refine ⟨?_, ?_, ?_⟩
      · rw [hre, him]
        nlinarith
      · rw [hre]
        linarith
      · rw [hre, him]
        nlinarith [sq_nonneg (z.re / 4), mul_pos (show 0 < z.im / 4 + 1 / 4 by linarith)
          (show 0 < z.im / 4 + 7 / 4 by linarith)]
  · rw [hb]
    rintro w ⟨h1, h2, h3⟩
    by_cases h : 1 / 16 < w.re ^ 2 + (w.im - 1 / 2) ^ 2
    · exact Or.inl ⟨h1, h2, h, h3⟩
    · refine Or.inr ⟨(quarterAt (axisPt (1 / 2))).symm w, ?_,
        (quarterAt (axisPt (1 / 2))).apply_symm_apply w⟩
      have e1 := hre ((quarterAt (axisPt (1 / 2))).symm w)
      have e2 := him ((quarterAt (axisPt (1 / 2))).symm w)
      rw [Homeomorph.apply_symm_apply] at e1 e2
      generalize (quarterAt (axisPt (1 / 2))).symm w = z at e1 e2 ⊢
      have hz : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have := not_lt.1 h
        rw [e1, e2] at this
        nlinarith
      have hzre : 0 < z.re := by
        rw [one_mul, e1] at h2
        linarith
      rcases hz.lt_or_eq with hlt | heq
      · exact Or.inl ⟨mem_ball_zero_iff.2 ((norm_lt_one_iff z).2 hlt), hzre⟩
      · exact Or.inr (mem_sphere_zero_iff_norm.2 (by
          rw [Complex.norm_eq_sqrt_sq_add_sq, heq, Real.sqrt_one]))

/-! ### The strings of the tangle with the lower disc alone -/

theorem image_axisArc (p q : ℝ) :
    axisArc p q '' Icc 0 1 = segment ℝ (axisPt p) (axisPt q) := by
  rw [segment_eq_image]
  refine image_congr fun t _ => ?_
  simp only [axisArc, axisPt, Complex.real_smul]
  push_cast
  ring

/-- The strings of the tangle with the lower disc alone: the segment from `i` to `-i / 4` and
the segment from `-3 i / 4` to `-i`. -/
theorem lowCurves_support_eq :
    lowCurves.support = segment ℝ (axisPt 1) (axisPt (-1 / 4)) ∪
      segment ℝ (axisPt (-3 / 4)) (axisPt (-1)) := by
  rw [← image_axisArc, ← image_axisArc]
  ext z
  simp only [CurveSystem.support, mem_iUnion, mem_union]
  constructor
  · rintro ⟨a | c, h⟩
    · fin_cases a
      · exact Or.inl h
      · exact Or.inr h
    · exact c.elim0
  · rintro (h | h)
    · exact ⟨.inl (0 : Fin 2), h⟩
    · exact ⟨.inl (1 : Fin 2), h⟩

/-! ### Renumberings of the multiplication tangle -/

/-- An orientation-preserving diffeomorphism that carries the multiplication tangle onto itself
does not exchange its two internal discs: the multiplication tangle is a renumbering of itself
by the identity only. -/
theorem eq_refl_of_isRenumbering_mulTangle {σ : Equiv.Perm (Fin 2)}
    (h : mulTangle.IsRenumbering mulTangle σ) : σ = Equiv.refl _ := by
  obtain ⟨φ, hφ, -, hd, hs, hb⟩ := h
  have key : ∀ τ : Equiv.Perm (Fin 2), τ = Equiv.refl _ ∨ (τ 0 = 1 ∧ τ 1 = 0) := by decide
  rcases key σ with h | ⟨h01, h10⟩
  · exact h
  · exfalso
    have h1 := (hd 1 2 (Or.inr ⟨(0 : Fin 2), rfl, (congrArg Fin.succ h01).symm⟩)).1
    have h2 := (hd 2 1 (Or.inr ⟨(1 : Fin 2), rfl, (congrArg Fin.succ h10).symm⟩)).1
    have e1 : mulTangle.diagram.disc 1 = closedBall (axisPt (1 / 2)) (1 / 4) :=
      mulChart_image_closedBall_succ 0
    have e2 : mulTangle.diagram.disc 2 = closedBall (axisPt (-1 / 2)) (1 / 4) :=
      mulChart_image_closedBall_succ 1
    rw [e1, e2] at h1
    rw [e1, e2] at h2
    exact not_exchange hφ hs.subset hb.subset h1.subset h2.subset

end PlanarAlgebra.MulPicture
