/-
A multiplication tangle of colour 2, and the same picture with one star moved.
-/
import Canon.Lemmas.Planar.Anticlockwise
import Canon.Lemmas.Planar.MultiplicationTangle
import Mathlib.Tactic

/-!
# A multiplication tangle of colour `2`

The picture of the multiplication `1`-tangle, with the discs `D₁` and `D₂` of radius `1 / 4`
about `i / 2` and `-i / 2` and three strings on the imaginary axis, gets three more strings, on
the vertical line `re z = 3 / 20`.  That line meets the circles of the two discs at the heights
`7 / 10`, `3 / 10`, `-3 / 10` and `-7 / 10`, and the unit circle at the heights `± rim`.

* `PlanarAlgebra.MulTwo.twoDiagram`: the discs, their four marked points each and the six
  strings.  Its complement has five regions (`twoRegion`): the part of the picture to the left
  of the imaginary axis, the part to the right of the second line, and three regions between
  the two lines, above `D₁`, between the discs and below `D₂`; each is the connected component
  of its points (`region_spec`).
* `PlanarAlgebra.MulTwo.twoTangle r`: black between the two lines.  The stars of the outer
  disc and of `D₂` are the parts of their circles to the left of the axis; the star of `D₁`
  is the left part of its circle for `r = false` and the part to the right of the second line
  for `r = true`.
* `isMultiplication_twoTangle`: `twoTangle false` is a multiplication tangle of colour `2`.
* `not_isMultiplication_twoTangle`, `not_equiv_twoTangle`: `twoTangle true` is not a
  multiplication tangle and is not diffeomorphic to `twoTangle false`.
* `TouchesStars`, `touchesStars_iff_of_isRenumbering`: that some white region touches the stars
  of all the discs is respected by diffeomorphisms and renumberings of the internal discs; it
  holds for `twoTangle false` and fails for `twoTangle true`.
-/

open Set Complex Metric PlanarCurve
open scoped ContDiff Real

namespace PlanarAlgebra.MulTwo

open MulPicture

/-- The height at which the vertical line `re z = 3 / 20` leaves the unit disc. -/
noncomputable def rim : ℝ := Real.sqrt (391 / 400)

theorem rim_sq : rim ^ 2 = 391 / 400 := Real.sq_sqrt (by norm_num)

theorem rim_pos : 0 < rim := Real.sqrt_pos.2 (by norm_num)

theorem rim_gt : 19 / 20 < rim := by nlinarith [rim_sq, rim_pos]

theorem rim_lt : rim < 1 := by nlinarith [rim_sq, rim_pos]

/-- The abscissas of the six arcs: three on the imaginary axis, three on the line
`re z = 3 / 20`. -/
noncomputable def arcX : Fin 6 → ℝ := ![0, 0, 0, 3 / 20, 3 / 20, 3 / 20]

/-- The heights at which the six arcs start. -/
noncomputable def arcTop : Fin 6 → ℝ := ![1, 1 / 4, -3 / 4, rim, 3 / 10, -7 / 10]

/-- The heights at which the six arcs end. -/
noncomputable def arcBot : Fin 6 → ℝ := ![3 / 4, -1 / 4, -1, 7 / 10, -3 / 10, -rim]

theorem arcX_eq (a : Fin 6) : arcX a = 0 ∨ arcX a = 3 / 20 := by
  fin_cases a <;> simp [arcX]

theorem arcBot_lt_arcTop (a : Fin 6) : arcBot a < arcTop a := by
  have h1 := rim_gt
  fin_cases a <;> simp [arcTop, arcBot] <;> linarith

/-- The arc `a`: the vertical segment from the height `arcTop a` down to the height
`arcBot a`. -/
noncomputable def arc (a : Fin 6) (t : ℝ) : ℂ :=
  xy (arcX a) (arcTop a + (arcBot a - arcTop a) * t)

theorem hasDerivAt_arc (a : Fin 6) (t : ℝ) :
    HasDerivAt (arc a) (axisPt (arcBot a - arcTop a)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (arcBot a - arcTop a) * t) (arcBot a - arcTop a) t := by
    simpa using (hasDerivAt_id t).const_mul (arcBot a - arcTop a)
  have h : HasDerivAt (fun t : ℝ => arcTop a + (arcBot a - arcTop a) * t)
      (arcBot a - arcTop a) t := h1.const_add (arcTop a)
  exact ((h.ofReal_comp).mul_const I).const_add _

theorem mem_image_arc (a : Fin 6) (z : ℂ) :
    z ∈ arc a '' Icc 0 1 ↔ z.re = arcX a ∧ z.im ∈ Icc (arcBot a) (arcTop a) := by
  have hlt := arcBot_lt_arcTop a
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [arc, xy_re, xy_im]
    exact ⟨rfl, by constructor <;> nlinarith [ht.1, ht.2]⟩
  · rintro ⟨hre, him⟩
    refine ⟨(arcTop a - z.im) / (arcTop a - arcBot a), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [him.2]) (by linarith)
    · rw [div_le_one (by linarith)]; linarith [him.1]
    · have hne : arcTop a - arcBot a ≠ 0 := by linarith
      apply Complex.ext
      · rw [arc, xy_re, hre]
      · rw [arc, xy_im]
        field_simp
        ring

/-- The six arcs of the multiplication `2`-tangle. -/
noncomputable def twoCurves : CurveSystem where
  m := 6
  l := 0
  curve := Sum.elim arc fun c => c.elim0
  smooth := by
    rintro (a | c)
    · exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_const)
    · exact c.elim0
  regular := by
    rintro (a | c) t
    · show deriv (arc a) t ≠ 0
      rw [(hasDerivAt_arc a t).deriv]
      intro h
      have := congrArg Complex.im h
      rw [axisPt_im] at this
      simp at this
      linarith [arcBot_lt_arcTop a]
    · exact c.elim0
  injOn_arc := fun a s _ t _ h => by
    have h' := congrArg Complex.im (show arc a s = arc a t from h)
    rw [arc, arc, xy_im, xy_im] at h'
    have := arcBot_lt_arcTop a
    nlinarith
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | c') hab
    · rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨hr1, h1⟩ := (mem_image_arc a z).1 hz
      obtain ⟨hr2, h2⟩ := (mem_image_arc b z).1 hz'
      have hne : a ≠ b := fun h => hab (by rw [h])
      have e1 := rim_gt
      have e2 := rim_lt
      fin_cases a <;> fin_cases b <;> simp [arcX, arcTop, arcBot] at hr1 hr2 h1 h2 hne <;>
        linarith [h1.1, h1.2, h2.1, h2.2]
    · exact c'.elim0
    · exact c.elim0
    · exact c.elim0

theorem mem_twoCurves_support (z : ℂ) :
    z ∈ twoCurves.support ↔ ∃ a, z.re = arcX a ∧ z.im ∈ Icc (arcBot a) (arcTop a) := by
  simp only [CurveSystem.support, mem_iUnion]
  constructor
  · rintro ⟨a | c, h⟩
    · exact ⟨a, (mem_image_arc a z).1 h⟩
    · exact c.elim0
  · rintro ⟨a, ha⟩
    exact ⟨.inl a, (mem_image_arc a z).2 ha⟩

/-- The height of the end `(a, b)` of the arcs. -/
noncomputable def endH (x : Fin 6 × Bool) : ℝ := bif x.2 then arcBot x.1 else arcTop x.1

/-- The end `(a, b)` of the arcs: the arc `a` starts at `(a, false)` and ends at `(a, true)`. -/
noncomputable def endPt (x : Fin 6 × Bool) : ℂ := xy (arcX x.1) (endH x)

/-- The disc that carries the end `(a, b)`: on each of the two lines the arcs run from the
outer disc to `D₁`, from `D₁` to `D₂` and from `D₂` to the outer disc. -/
def endDisc (x : Fin 6 × Bool) : Fin 3 :=
  bif x.2 then ![1, 2, 0, 1, 2, 0] x.1 else ![0, 1, 2, 0, 1, 2] x.1

theorem twoCurves_endpoint (x : Fin twoCurves.m × Bool) : twoCurves.endpoint x = endPt x := by
  obtain ⟨a, b⟩ := x
  cases b
  · show arc a 0 = xy (arcX a) (arcTop a)
    simp [arc]
  · show arc a 1 = xy (arcX a) (arcBot a)
    simp [arc]

theorem endPt_injective : Function.Injective endPt := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [endPt, xy_re, xy_im] at h1 h2
  have e1 := rim_gt
  have e2 := rim_lt
  fin_cases a <;> fin_cases a' <;> cases b <;> cases b' <;>
    simp [endH, arcX, arcTop, arcBot] at h1 h2 ⊢ <;> linarith

open Classical in
/-- The marked points of the three discs: the ends of the arcs on each of them. -/
noncomputable def twoMarks (i : Fin 3) : Finset ℂ :=
  (Finset.univ.filter fun x => endDisc x = i).image endPt

theorem mem_twoMarks {i : Fin 3} {p : ℂ} : p ∈ twoMarks i ↔ ∃ x, endDisc x = i ∧ endPt x = p := by
  simp [twoMarks]

theorem endDisc_eq_of_mem {x : Fin 6 × Bool} {i : Fin 3} (h : endPt x ∈ twoMarks i) :
    endDisc x = i := by
  obtain ⟨x', hx', he⟩ := mem_twoMarks.1 h
  rw [← hx', endPt_injective he]

theorem card_twoMarks (i : Fin 3) : (twoMarks i).card = 4 := by
  rw [twoMarks, Finset.card_image_of_injective _ endPt_injective]
  revert i
  decide

theorem twoMarks_subset_sphere (i : Fin 3) : ↑(twoMarks i) ⊆ mulChart i '' sphere 0 1 := by
  intro p hp
  obtain ⟨x, rfl, rfl⟩ := mem_twoMarks.1 (Finset.mem_coe.1 hp)
  rw [mem_mulChart_sphere_iff, endPt, xy_re, xy_im]
  obtain ⟨a, b⟩ := x
  have e := rim_sq
  fin_cases a <;> cases b <;>
    simp [endH, endDisc, arcX, arcTop, arcBot, mulCentre, mulScale] <;> nlinarith

theorem mulChart_symm_apply (i : Fin 3) (w : ℂ) :
    (mulChart i).symm w = (mulScale i : ℂ) * (w - axisPt (mulCentre i)) := by
  fin_cases i
  · simp [mulChart, mulScale, mulCentre, axisPt]
  · show (quarterAt (axisPt (1 / 2))).symm w = _
    rw [quarterAt_symm_apply]
    simp [mulScale, mulCentre]
  · show (quarterAt (axisPt (-1 / 2))).symm w = _
    rw [quarterAt_symm_apply]
    simp [mulScale, mulCentre]

theorem endH_ne_mulCentre (x : Fin 6 × Bool) (i : Fin 3) : endH x - mulCentre i ≠ 0 := by
  obtain ⟨a, b⟩ := x
  have e1 := rim_gt
  intro h
  fin_cases a <;> cases b <;> fin_cases i <;>
    simp [endH, mulCentre, arcTop, arcBot] at h <;> linarith

theorem deriv_twoCurves (a : Fin twoCurves.m) (t : ℝ) :
    deriv (twoCurves.curve (.inl a)) t = axisPt (arcBot a - arcTop a) :=
  (hasDerivAt_arc a t).deriv

theorem transversal_aux (s X D v : ℝ) :
    (starRingEnd ℂ ((s : ℂ) * xy X D) * axisPt (s * v)).re = s * D * (s * v) := by
  simp [xy, axisPt]

/-- The diagram of the multiplication `2`-tangle: the discs `D₁` and `D₂` of radius `1 / 4`
about `i / 2` and `-i / 2`, every disc of colour `2`, marked points where the imaginary axis
and the line `re z = 3 / 20` meet the three circles, and the six arcs of these two lines
between the discs. -/
noncomputable def twoDiagram : PlanarDiagram where
  n := 2
  chart := mulChart
  chart_diffeo := mulDiagram.chart_diffeo
  chart_zero := rfl
  inside := mulDiagram.inside
  disjoint := mulDiagram.disjoint
  colour := fun _ => 2
  marks := twoMarks
  card_marks := card_twoMarks
  marks_sub := twoMarks_subset_sphere
  curves := twoCurves
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨a, hre, ha⟩ := (mem_twoCurves_support z).1 hz
    have h1 : z.im ≠ arcTop a := fun h => hne ⟨(a, false), by
      rw [twoCurves_endpoint]
      exact Complex.ext (by simp [endPt, xy_re, hre]) (by simp [endPt, endH, xy_im, h])⟩
    have h2 : z.im ≠ arcBot a := fun h => hne ⟨(a, true), by
      rw [twoCurves_endpoint]
      exact Complex.ext (by simp [endPt, xy_re, hre]) (by simp [endPt, endH, xy_im, h])⟩
    have h3 : arcBot a < z.im := lt_of_le_of_ne ha.1 (Ne.symm h2)
    have h4 : z.im < arcTop a := lt_of_le_of_ne ha.2 h1
    have e1 := rim_sq
    have e2 := rim_pos
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_lt_one_iff]
      fin_cases a <;> simp [arcX, arcTop, arcBot] at h3 h4 hre <;> rw [hre] <;> nlinarith
    · simp only [mem_iUnion, not_exists]
      intro i
      rw [mulChart_image_closedBall_succ, mem_closedBall, not_le, lt_dist_axisPt_iff]
      have hc : ![(1 : ℝ) / 2, -1 / 2] i = 1 / 2 ∨ ![(1 : ℝ) / 2, -1 / 2] i = -1 / 2 := by
        fin_cases i <;> simp
      generalize ![(1 : ℝ) / 2, -1 / 2] i = c at hc ⊢
      rcases hc with rfl | rfl <;> fin_cases a <;>
        simp [arcX, arcTop, arcBot] at h3 h4 hre <;> rw [hre] <;> nlinarith
  transversal := fun x i _ => by
    rw [twoCurves_endpoint, mulChart_symm_apply, deriv_twoCurves, fderiv_mulChart_symm]
    have hw : endPt x - axisPt (mulCentre i) = xy (arcX x.1) (endH x - mulCentre i) := by
      apply Complex.ext <;> simp [endPt, xy, axisPt]
    rw [hw, transversal_aux]
    have hs : mulScale i ≠ 0 := by fin_cases i <;> simp [mulScale]
    exact mul_ne_zero (mul_ne_zero hs (endH_ne_mulCentre x i))
      (mul_ne_zero hs (by linarith [arcBot_lt_arcTop x.1]))
  ends := by
    refine ⟨fun x _ => ⟨endDisc x, ?_⟩, fun x _ y _ h => ?_, fun p ⟨i, hi⟩ => ?_⟩
    · rw [twoCurves_endpoint]
      exact mem_twoMarks.2 ⟨x, rfl, rfl⟩
    · rw [twoCurves_endpoint, twoCurves_endpoint] at h
      exact endPt_injective h
    · obtain ⟨x, -, rfl⟩ := mem_twoMarks.1 hi
      exact ⟨x, trivial, twoCurves_endpoint x⟩

theorem twoDiagram_disc_succ (i : Fin twoDiagram.n) :
    twoDiagram.disc i.succ = closedBall (axisPt (![1 / 2, -1 / 2] i)) (1 / 4) :=
  mulChart_image_closedBall_succ i

/-- The complement of the diagram: the points of the open unit disc off the two lines and
outside the two internal discs. -/
theorem mem_twoDiagram_complement (z : ℂ) :
    z ∈ twoDiagram.complement ↔ z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re ≠ 0 ∧ z.re ≠ 3 / 20 ∧
      1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2 := by
  have hd : z ∈ ⋃ i : Fin twoDiagram.n, twoDiagram.disc i.succ ↔
      dist z (axisPt (1 / 2)) ≤ 1 / 4 ∨ dist z (axisPt (-1 / 2)) ≤ 1 / 4 := by
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [twoDiagram_disc_succ, mem_closedBall] at hi
      have hi2 : (i : ℕ) < 2 := i.isLt
      obtain ⟨_ | _ | k, hk⟩ := i
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd hi2 (by simp)
    · rintro (h | h)
      · exact ⟨(0 : Fin 2), (twoDiagram_disc_succ (0 : Fin 2)).symm ▸ mem_closedBall.2 h⟩
      · exact ⟨(1 : Fin 2), (twoDiagram_disc_succ (1 : Fin 2)).symm ▸ mem_closedBall.2 h⟩
  rw [PlanarDiagram.complement, mem_sdiff, mem_ball_zero_iff, mem_union, hd, norm_lt_one_iff,
    ← lt_dist_axisPt_iff, ← lt_dist_axisPt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    have hns : ∀ a, z.re = arcX a → z.im ∉ Icc (arcBot a) (arcTop a) := fun a hre ha =>
      h2.1 ((mem_twoCurves_support z).2 ⟨a, hre, ha⟩)
    have h3 := (lt_dist_axisPt_iff z (1 / 2)).1 h2.2.1
    have h4 := (lt_dist_axisPt_iff z (-1 / 2)).1 h2.2.2
    have e1 := rim_sq
    have e2 := rim_pos
    refine ⟨h1, fun hre => ?_, fun hre => ?_, h2.2.1, h2.2.2⟩
    · have ha0 := hns 0 (by simp [arcX, hre])
      have ha1 := hns 1 (by simp [arcX, hre])
      have ha2 := hns 2 (by simp [arcX, hre])
      rw [hre] at h1 h3 h4
      simp only [arcTop, arcBot, mem_Icc, not_and, not_le, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at ha0 ha1 ha2
      by_cases hA : 3 / 4 ≤ z.im
      · nlinarith [ha0 hA]
      · by_cases hB : -1 / 4 ≤ z.im
        · by_cases hC : z.im ≤ 1 / 4
          · linarith [ha1 hB]
          · nlinarith
        · by_cases hC : z.im ≤ -3 / 4
          · nlinarith [ha2 (by nlinarith)]
          · nlinarith
    · have ha3 := hns 3 (by simp [arcX, hre])
      have ha4 := hns 4 (by simp [arcX, hre])
      have ha5 := hns 5 (by simp [arcX, hre])
      rw [hre] at h1 h3 h4
      simp only [arcTop, arcBot, mem_Icc, not_and, not_le, Matrix.cons_val] at ha3 ha4 ha5
      by_cases hA : 7 / 10 ≤ z.im
      · nlinarith [ha3 hA]
      · by_cases hB : -3 / 10 ≤ z.im
        · by_cases hC : z.im ≤ 3 / 10
          · linarith [ha4 hB]
          · nlinarith
        · by_cases hC : z.im ≤ -7 / 10
          · nlinarith [ha5 (by nlinarith)]
          · nlinarith
  · rintro ⟨h1, hre0, hreb, h3, h4⟩
    refine ⟨h1, fun h => ?_⟩
    rcases h with hs | h | h
    · obtain ⟨a, ha, -⟩ := (mem_twoCurves_support z).1 hs
      fin_cases a <;> simp [arcX] at ha <;> first | exact hre0 ha | exact hreb ha
    · exact absurd h3 (not_lt.2 h)
    · exact absurd h4 (not_lt.2 h)

theorem isOpen_re_lt (c : ℝ) : IsOpen {z : ℂ | z.re < c} :=
  isOpen_lt Complex.continuous_re continuous_const

theorem isOpen_lt_re (c : ℝ) : IsOpen {z : ℂ | c < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isOpen_im_lt (c : ℝ) : IsOpen {z : ℂ | z.im < c} :=
  isOpen_lt Complex.continuous_im continuous_const

theorem isOpen_lt_im (c : ℝ) : IsOpen {z : ℂ | c < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The trace on the complement of one of two disjoint open sets that cover it is the connected
component of each of its points, as soon as it is connected. -/
theorem component_eq_of_inter {U V P : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hC : twoDiagram.complement ⊆ U ∪ V)
    (hP : twoDiagram.complement ∩ U = P) (hp : IsPreconnected P) {x : ℂ} (hx : x ∈ P) :
    connectedComponentIn twoDiagram.complement x = P := by
  subst hP
  exact connectedComponentIn_eq_inter_of_isPreconnected hC hU hV hUV hp hx

/-- Where a point of the complement lies: to the left of the axis, to the right of the line
`re z = 3 / 20`, or between the two lines, and then above `D₁`, between the two discs or below
`D₂`. -/
theorem complement_cases {z : ℂ} (hz : z ∈ twoDiagram.complement) :
    z.re < 0 ∨ 3 / 20 < z.re ∨ (0 < z.re ∧ z.re < 3 / 20 ∧
      (1 / 2 < z.im ∨ (-1 / 2 < z.im ∧ z.im < 1 / 2) ∨ z.im < -1 / 2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_twoDiagram_complement z).1 hz
  rcases lt_or_gt_of_ne h2 with h | h
  · exact Or.inl h
  · rcases lt_or_gt_of_ne h3 with h' | h'
    · refine Or.inr (Or.inr ⟨h, h', ?_⟩)
      rcases lt_trichotomy z.im (1 / 2) with hi | hi | hi
      · rcases lt_trichotomy z.im (-1 / 2) with hj | hj | hj
        · exact Or.inr (Or.inr hj)
        · exfalso
          rw [hj] at h5
          nlinarith
        · exact Or.inr (Or.inl ⟨hj, hi⟩)
      · exfalso
        rw [hi] at h4
        nlinarith
      · exact Or.inl hi
    · exact Or.inr (Or.inl h')

/-! ### The five regions -/

theorem twoDiagram_complement_inter_neg :
    twoDiagram.complement ∩ {z | z.re < 0} = mulSide (-1) := by
  ext z
  simp only [mem_inter_iff, mem_twoDiagram_complement, mulSide, mem_ofPred_eq, neg_one_mul,
    neg_pos]
  constructor
  · rintro ⟨⟨h1, -, -, h3, h4⟩, hn⟩
    exact ⟨h1, hn, h3, h4⟩
  · rintro ⟨h1, hn, h3, h4⟩
    exact ⟨⟨h1, hn.ne, fun h => by linarith, h3, h4⟩, hn⟩

/-- The left region is the connected component of each of its points. -/
theorem component_left {x : ℂ} (hx : x ∈ mulSide (-1)) :
    connectedComponentIn twoDiagram.complement x = mulSide (-1) :=
  component_eq_of_inter (isOpen_re_lt 0) (isOpen_lt_re 0)
    (Set.disjoint_left.2 fun z (h1 : z.re < 0) (h2 : 0 < z.re) => lt_asymm h1 h2)
    (fun z hz => (lt_or_gt_of_ne ((mem_twoDiagram_complement z).1 hz).2.1).imp id id)
    twoDiagram_complement_inter_neg isPreconnected_mulSide_neg_one hx

/-- The part of the picture to the right of the line `re z = 3 / 20`. -/
def rightSide : Set ℂ := {z | z ∈ mulSide 1 ∧ 3 / 20 < z.re}

theorem twoDiagram_complement_inter_right :
    twoDiagram.complement ∩ {z | 3 / 20 < z.re} = rightSide := by
  ext z
  simp only [mem_inter_iff, mem_twoDiagram_complement, rightSide, mulSide, mem_ofPred_eq,
    one_mul]
  constructor
  · rintro ⟨⟨h1, -, -, h3, h4⟩, hn⟩
    exact ⟨⟨h1, by linarith, h3, h4⟩, hn⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hn⟩
    exact ⟨⟨h1, h2.ne', hn.ne', h3, h4⟩, hn⟩

/-- The right region is connected: a point of it is joined to the real axis by a horizontal
segment followed by an arc of a circle about the origin. -/
theorem isPreconnected_rightSide : IsPreconnected rightSide := by
  refine isPreconnected_of_forall (xy (1 / 2) 0) fun z hz => ?_
  obtain ⟨hz1, hzb⟩ := hz
  obtain ⟨ρ, hρ34, hρ1, hzρ, himρ⟩ := exists_radius hz1.1
  have h2 : 0 < z.re := by linarith
  have hle : z.re ≤ Real.sqrt (ρ ^ 2 - z.im ^ 2) := (Real.le_sqrt' h2).2 (by linarith)
  have hsegc : IsPreconnected ((fun x => xy x z.im) '' Icc z.re (Real.sqrt (ρ ^ 2 - z.im ^ 2))) :=
    isPreconnected_Icc.image _ (continuous_xy continuous_id continuous_const).continuousOn
  have harcc : IsPreconnected ((fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' uIcc 0 z.im) :=
    isPreconnected_uIcc.image _ (continuous_xy (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2))) continuous_id).continuousOn
  have hrayc : IsPreconnected ((fun x => xy x 0) '' Ioo (3 / 20 : ℝ) 1) :=
    isPreconnected_Ioo.image _ (continuous_xy continuous_id continuous_const).continuousOn
  have hseg : (fun x => xy x z.im) '' Icc z.re (Real.sqrt (ρ ^ 2 - z.im ^ 2)) ⊆ rightSide := by
    rintro w ⟨x, hx, rfl⟩
    exact ⟨seg_subset_mulSide hz1 hρ1 himρ ⟨x, hx, rfl⟩, by rw [xy_re]; linarith [hx.1]⟩
  have harc : (fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' uIcc 0 z.im ⊆ rightSide := by
    rintro w ⟨y, hy, rfl⟩
    have hy2 : y ^ 2 ≤ z.im ^ 2 := by
      rcases mem_uIcc.1 hy with h | h <;> nlinarith [h.1, h.2]
    have hyρ : y ∈ Ioo (-ρ) ρ := by
      rcases mem_uIcc.1 hy with h | h
      · exact ⟨by linarith [h.1], by linarith [h.2, himρ.2]⟩
      · exact ⟨by linarith [h.1, himρ.1], by linarith [h.2]⟩
    refine ⟨arc_subset_mulSide hρ34 hρ1 ⟨y, hyρ, rfl⟩, ?_⟩
    have hs : Real.sqrt (ρ ^ 2 - z.im ^ 2) ≤ Real.sqrt (ρ ^ 2 - y ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    show 3 / 20 < (xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y).re
    rw [xy_re]
    linarith
  have hray : (fun x => xy x 0) '' Ioo (3 / 20 : ℝ) 1 ⊆ rightSide := by
    rintro w ⟨x, hx, rfl⟩
    exact ⟨ray_subset_mulSide ⟨x, ⟨by linarith [hx.1], hx.2⟩, rfl⟩, by rw [xy_re]; exact hx.1⟩
  have hz' : z ∈ (fun x => xy x z.im) '' Icc z.re (Real.sqrt (ρ ^ 2 - z.im ^ 2)) :=
    ⟨z.re, ⟨le_rfl, hle⟩, xy_re_im z⟩
  have hmid : xy (Real.sqrt (ρ ^ 2 - z.im ^ 2)) z.im ∈
      (fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' uIcc 0 z.im := ⟨z.im, right_mem_uIcc, rfl⟩
  have hρ : xy ρ 0 ∈ (fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' uIcc 0 z.im := by
    refine ⟨0, left_mem_uIcc, ?_⟩
    show xy (Real.sqrt (ρ ^ 2 - 0 ^ 2)) 0 = xy ρ 0
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by linarith)]
  exact ⟨_, union_subset (union_subset hseg harc) hray,
    Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, Or.inl (Or.inl hz'),
    IsPreconnected.union (xy ρ 0) (Or.inr hρ) ⟨ρ, ⟨by linarith, hρ1⟩, rfl⟩
      (IsPreconnected.union _ ⟨_, ⟨hle, le_rfl⟩, rfl⟩ hmid hsegc harcc) hrayc⟩

/-- The right region is the connected component of each of its points. -/
theorem component_right {x : ℂ} (hx : x ∈ rightSide) :
    connectedComponentIn twoDiagram.complement x = rightSide :=
  component_eq_of_inter (isOpen_lt_re (3 / 20)) (isOpen_re_lt (3 / 20))
    (Set.disjoint_left.2 fun z (h1 : 3 / 20 < z.re) (h2 : z.re < 3 / 20) => lt_asymm h1 h2)
    (fun z hz => (lt_or_gt_of_ne ((mem_twoDiagram_complement z).1 hz).2.2.1).symm.imp id id)
    twoDiagram_complement_inter_right isPreconnected_rightSide hx

/-- A set of points between two vertical lines is connected when it contains the part of a
horizontal line between the two lines and, with each of its points, the vertical segment from
that point to the horizontal line. -/
theorem isPreconnected_of_vertical {S : Set ℂ} {x₀ x₁ h : ℝ} (hx : x₀ < x₁)
    (hS : ∀ z ∈ S, x₀ < z.re ∧ z.re < x₁) (hh : ∀ x ∈ Ioo x₀ x₁, xy x h ∈ S)
    (hv : ∀ z ∈ S, ∀ y ∈ uIcc z.im h, xy z.re y ∈ S) : IsPreconnected S := by
  refine isPreconnected_of_forall (xy ((x₀ + x₁) / 2) h) fun z hz => ?_
  refine ⟨(fun y => xy z.re y) '' uIcc z.im h ∪ (fun x => xy x h) '' Ioo x₀ x₁,
    union_subset ?_ ?_, Or.inr ⟨(x₀ + x₁) / 2, ⟨by linarith, by linarith⟩, rfl⟩,
    Or.inl ⟨z.im, left_mem_uIcc, xy_re_im z⟩, ?_⟩
  · rintro w ⟨y, hy, rfl⟩
    exact hv z hz y hy
  · rintro w ⟨x, hx', rfl⟩
    exact hh x hx'
  · exact IsPreconnected.union (xy z.re h) ⟨h, right_mem_uIcc, rfl⟩ ⟨z.re, hS z hz, rfl⟩
      (isPreconnected_uIcc.image _ (continuous_xy continuous_const continuous_id).continuousOn)
      (isPreconnected_Ioo.image _ (continuous_xy continuous_id continuous_const).continuousOn)

/-- The part of the picture between the two lines and above the disc `D₁`. -/
def stripTop : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < z.re ∧ z.re < 3 / 20 ∧ 1 / 2 < z.im ∧
    1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2}

/-- The part of the picture between the two lines and between the two discs. -/
def stripMid : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 3 / 20 ∧ -1 / 2 < z.im ∧ z.im < 1 / 2 ∧
    1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2}

/-- The part of the picture between the two lines and below the disc `D₂`. -/
def stripBot : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < z.re ∧ z.re < 3 / 20 ∧ z.im < -1 / 2 ∧
    1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2}

theorem isPreconnected_stripTop : IsPreconnected stripTop := by
  refine isPreconnected_of_vertical (x₀ := 0) (x₁ := 3 / 20) (h := 9 / 10) (by norm_num)
    (fun z hz => ⟨hz.2.1, hz.2.2.1⟩) (fun x hx => ?_) fun z hz y hy => ?_
  · simp only [stripTop, mem_ofPred_eq, xy_re, xy_im]
    exact ⟨by nlinarith [hx.1, hx.2], hx.1, hx.2, by norm_num, by nlinarith [hx.1]⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    simp only [stripTop, mem_ofPred_eq, xy_re, xy_im]
    rcases mem_uIcc.1 hy with h | h
    · exact ⟨by nlinarith [h.1, h.2], h2, h3, by linarith [h.1], by nlinarith [h.1, h.2]⟩
    · exact ⟨by nlinarith [h.1, h.2], h2, h3, by linarith [h.1], by nlinarith [h.1, h.2]⟩

theorem isPreconnected_stripMid : IsPreconnected stripMid := by
  refine isPreconnected_of_vertical (x₀ := 0) (x₁ := 3 / 20) (h := 0) (by norm_num)
    (fun z hz => ⟨hz.1, hz.2.1⟩) (fun x hx => ?_) fun z hz y hy => ?_
  · simp only [stripMid, mem_ofPred_eq, xy_re, xy_im]
    exact ⟨hx.1, hx.2, by norm_num, by norm_num, by nlinarith [hx.1], by nlinarith [hx.1]⟩
  · obtain ⟨h2, h3, h4, h4', h5, h6⟩ := hz
    simp only [stripMid, mem_ofPred_eq, xy_re, xy_im]
    rcases mem_uIcc.1 hy with h | h
    · exact ⟨h2, h3, by linarith [h.1], by linarith [h.2], by nlinarith [h.1, h.2],
        by nlinarith [h.1, h.2]⟩
    · exact ⟨h2, h3, by linarith [h.1], by linarith [h.2], by nlinarith [h.1, h.2],
        by nlinarith [h.1, h.2]⟩

theorem isPreconnected_stripBot : IsPreconnected stripBot := by
  refine isPreconnected_of_vertical (x₀ := 0) (x₁ := 3 / 20) (h := -(9 / 10)) (by norm_num)
    (fun z hz => ⟨hz.2.1, hz.2.2.1⟩) (fun x hx => ?_) fun z hz y hy => ?_
  · simp only [stripBot, mem_ofPred_eq, xy_re, xy_im]
    exact ⟨by nlinarith [hx.1, hx.2], hx.1, hx.2, by norm_num, by nlinarith [hx.1]⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    simp only [stripBot, mem_ofPred_eq, xy_re, xy_im]
    rcases mem_uIcc.1 hy with h | h
    · exact ⟨by nlinarith [h.1, h.2], h2, h3, by linarith [h.2], by nlinarith [h.1, h.2]⟩
    · exact ⟨by nlinarith [h.1, h.2], h2, h3, by linarith [h.2], by nlinarith [h.1, h.2]⟩

theorem twoDiagram_complement_inter_top :
    twoDiagram.complement ∩ {z | 0 < z.re ∧ z.re < 3 / 20 ∧ 1 / 2 < z.im} = stripTop := by
  ext z
  simp only [mem_inter_iff, mem_twoDiagram_complement, stripTop, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -, -, h3, h4⟩, ha, hb, hc⟩
    exact ⟨h1, ha, hb, hc, h3⟩
  · rintro ⟨h1, ha, hb, hc, h3⟩
    exact ⟨⟨h1, ha.ne', hb.ne, h3, by nlinarith⟩, ha, hb, hc⟩

theorem twoDiagram_complement_inter_mid :
    twoDiagram.complement ∩ {z | 0 < z.re ∧ z.re < 3 / 20 ∧ -1 / 2 < z.im ∧ z.im < 1 / 2} =
      stripMid := by
  ext z
  simp only [mem_inter_iff, mem_twoDiagram_complement, stripMid, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -, -, h3, h4⟩, ha, hb, hc, hd⟩
    exact ⟨ha, hb, hc, hd, h3, h4⟩
  · rintro ⟨ha, hb, hc, hd, h3, h4⟩
    exact ⟨⟨by nlinarith, ha.ne', hb.ne, h3, h4⟩, ha, hb, hc, hd⟩

theorem twoDiagram_complement_inter_bot :
    twoDiagram.complement ∩ {z | 0 < z.re ∧ z.re < 3 / 20 ∧ z.im < -1 / 2} = stripBot := by
  ext z
  simp only [mem_inter_iff, mem_twoDiagram_complement, stripBot, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -, -, h3, h4⟩, ha, hb, hc⟩
    exact ⟨h1, ha, hb, hc, h4⟩
  · rintro ⟨h1, ha, hb, hc, h4⟩
    exact ⟨⟨h1, ha.ne', hb.ne, by nlinarith, h4⟩, ha, hb, hc⟩

/-- The region above `D₁` is the connected component of each of its points. -/
theorem component_top {x : ℂ} (hx : x ∈ stripTop) :
    connectedComponentIn twoDiagram.complement x = stripTop := by
  refine component_eq_of_inter
    (V := {z | z.re < 0} ∪ ({z | 3 / 20 < z.re} ∪ {z | z.im < 1 / 2}))
    ((isOpen_lt_re 0).and ((isOpen_re_lt (3 / 20)).and (isOpen_lt_im (1 / 2))))
    ((isOpen_re_lt 0).union ((isOpen_lt_re (3 / 20)).union (isOpen_im_lt (1 / 2)))) ?_ ?_
    twoDiagram_complement_inter_top isPreconnected_stripTop hx
  · refine Set.disjoint_left.2 ?_
    rintro z ⟨h1, h2, h3⟩ (h | h | h)
    · exact lt_asymm h1 h
    · exact lt_asymm h2 h
    · exact lt_asymm h3 h
  · intro z hz
    rcases complement_cases hz with h | h | ⟨h1, h2, h | h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr (Or.inr (Or.inr h.2))
    · exact Or.inr (Or.inr (Or.inr (by show z.im < 1 / 2; linarith)))

/-- The region between the two discs is the connected component of each of its points. -/
theorem component_mid {x : ℂ} (hx : x ∈ stripMid) :
    connectedComponentIn twoDiagram.complement x = stripMid := by
  refine component_eq_of_inter
    (V := {z | z.re < 0} ∪ ({z | 3 / 20 < z.re} ∪ ({z | 1 / 2 < z.im} ∪ {z | z.im < -1 / 2})))
    ((isOpen_lt_re 0).and ((isOpen_re_lt (3 / 20)).and
      ((isOpen_lt_im (-1 / 2)).and (isOpen_im_lt (1 / 2)))))
    ((isOpen_re_lt 0).union ((isOpen_lt_re (3 / 20)).union
      ((isOpen_lt_im (1 / 2)).union (isOpen_im_lt (-1 / 2))))) ?_ ?_
    twoDiagram_complement_inter_mid isPreconnected_stripMid hx
  · refine Set.disjoint_left.2 ?_
    rintro z ⟨h1, h2, h3, h4⟩ (h | h | h | h)
    · exact lt_asymm h1 h
    · exact lt_asymm h2 h
    · exact lt_asymm h4 h
    · exact lt_asymm h3 h
  · intro z hz
    rcases complement_cases hz with h | h | ⟨h1, h2, h | h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The region below `D₂` is the connected component of each of its points. -/
theorem component_bot {x : ℂ} (hx : x ∈ stripBot) :
    connectedComponentIn twoDiagram.complement x = stripBot := by
  refine component_eq_of_inter
    (V := {z | z.re < 0} ∪ ({z | 3 / 20 < z.re} ∪ {z | -1 / 2 < z.im}))
    ((isOpen_lt_re 0).and ((isOpen_re_lt (3 / 20)).and (isOpen_im_lt (-1 / 2))))
    ((isOpen_re_lt 0).union ((isOpen_lt_re (3 / 20)).union (isOpen_lt_im (-1 / 2)))) ?_ ?_
    twoDiagram_complement_inter_bot isPreconnected_stripBot hx
  · refine Set.disjoint_left.2 ?_
    rintro z ⟨h1, h2, h3⟩ (h | h | h)
    · exact lt_asymm h1 h
    · exact lt_asymm h2 h
    · exact lt_asymm h3 h
  · intro z hz
    rcases complement_cases hz with h | h | ⟨h1, h2, h | h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by show -1 / 2 < z.im; linarith)))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact Or.inl ⟨h1, h2, h⟩

/-! ### The shading -/

/-- The five regions of the picture: the left one, the right one, and the three regions
between the two lines. -/
def twoRegion : Fin 5 → Set ℂ := ![mulSide (-1), rightSide, stripTop, stripMid, stripBot]

/-- Closed sets that contain the five regions. -/
def twoHull : Fin 5 → Set ℂ :=
  ![{z | z.re ≤ 0}, {z | 3 / 20 ≤ z.re}, {z | 7 / 10 ≤ z.im},
    {z | -3 / 10 ≤ z.im ∧ z.im ≤ 3 / 10}, {z | z.im ≤ -7 / 10}]

/-- The black set: the part of the complement between the two lines. -/
def twoBlack : Set ℂ := {z | z ∈ twoDiagram.complement ∧ 0 < z.re ∧ z.re < 3 / 20}

/-- Every point of the complement lies in one of the five regions, which is its connected
component. -/
theorem region_spec {x : ℂ} (hx : x ∈ twoDiagram.complement) :
    ∃ j, connectedComponentIn twoDiagram.complement x = twoRegion j ∧ x ∈ twoRegion j := by
  rcases complement_cases hx with h | h | ⟨h1, h2, h | h | h⟩
  · have hm : x ∈ mulSide (-1) := by
      rw [← twoDiagram_complement_inter_neg]
      exact ⟨hx, h⟩
    exact ⟨0, component_left hm, hm⟩
  · have hm : x ∈ rightSide := by
      rw [← twoDiagram_complement_inter_right]
      exact ⟨hx, h⟩
    exact ⟨1, component_right hm, hm⟩
  · have hm : x ∈ stripTop := by
      rw [← twoDiagram_complement_inter_top]
      exact ⟨hx, h1, h2, h⟩
    exact ⟨2, component_top hm, hm⟩
  · have hm : x ∈ stripMid := by
      rw [← twoDiagram_complement_inter_mid]
      exact ⟨hx, h1, h2, h⟩
    exact ⟨3, component_mid hm, hm⟩
  · have hm : x ∈ stripBot := by
      rw [← twoDiagram_complement_inter_bot]
      exact ⟨hx, h1, h2, h⟩
    exact ⟨4, component_bot hm, hm⟩

theorem twoRegion_subset_twoHull (j : Fin 5) : twoRegion j ⊆ twoHull j := by
  fin_cases j
  · rintro z ⟨-, h, -, -⟩
    show z.re ≤ 0
    linarith
  · rintro z ⟨-, h⟩
    exact h.le
  · rintro z ⟨h1, h2, h3, h4, h5⟩
    show 7 / 10 ≤ z.im
    nlinarith
  · rintro z ⟨h2, h3, h4, h4', h5, h6⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro z ⟨h1, h2, h3, h4, h5⟩
    show z.im ≤ -7 / 10
    nlinarith

theorem closure_twoRegion_subset (j : Fin 5) : closure (twoRegion j) ⊆ twoHull j := by
  refine closure_minimal (twoRegion_subset_twoHull j) ?_
  fin_cases j
  · exact isClosed_le Complex.continuous_re continuous_const
  · exact isClosed_le continuous_const Complex.continuous_re
  · exact isClosed_le continuous_const Complex.continuous_im
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  · exact isClosed_le Complex.continuous_im continuous_const

theorem disjoint_twoHull (i j : Fin 5) (hij : i ≠ j) (hb : 2 ≤ (i : ℕ) ↔ 2 ≤ (j : ℕ)) :
    Disjoint (twoHull i) (twoHull j) := by
  refine Set.disjoint_left.2 fun z h1 h2 => ?_
  fin_cases i <;> fin_cases j <;> simp [twoHull] at hij hb h1 h2 <;>
    linarith

/-- A region is black when it lies between the two lines. -/
theorem mem_twoBlack_iff_of_mem {x : ℂ} {j : Fin 5} (hx : x ∈ twoRegion j) :
    x ∈ twoBlack ↔ 2 ≤ (j : ℕ) := by
  fin_cases j
  · obtain ⟨-, h, -, -⟩ := hx
    exact iff_of_false (fun hb => by linarith [hb.2.1]) (by simp)
  · obtain ⟨-, h⟩ := hx
    exact iff_of_false (fun hb => by linarith [hb.2.2]) (by simp)
  · have hm : x ∈ twoDiagram.complement ∩ {z | 0 < z.re ∧ z.re < 3 / 20 ∧ 1 / 2 < z.im} := by
      rw [twoDiagram_complement_inter_top]
      exact hx
    exact iff_of_true ⟨hm.1, hm.2.1, hm.2.2.1⟩ (by simp)
  · have hm : x ∈ twoDiagram.complement ∩
        {z | 0 < z.re ∧ z.re < 3 / 20 ∧ -1 / 2 < z.im ∧ z.im < 1 / 2} := by
      rw [twoDiagram_complement_inter_mid]
      exact hx
    exact iff_of_true ⟨hm.1, hm.2.1, hm.2.2.1⟩ (by simp)
  · have hm : x ∈ twoDiagram.complement ∩ {z | 0 < z.re ∧ z.re < 3 / 20 ∧ z.im < -1 / 2} := by
      rw [twoDiagram_complement_inter_bot]
      exact hx
    exact iff_of_true ⟨hm.1, hm.2.1, hm.2.2.1⟩ (by simp)

/-! ### The stars -/

/-- The rightmost point of the circle of the disc `D₁`. -/
noncomputable def rightPt : ℂ := xy (1 / 4) (1 / 2)

/-- The point through which the star of the disc `i` passes: the leftmost point of its circle,
or, for `D₁` in the second picture, the rightmost point. -/
noncomputable def starPt (r : Bool) (i : Fin 3) : ℂ :=
  if r = true ∧ i = 1 then rightPt else leftPt i

/-- The star of the disc `i`: the interval of its circle, between two consecutive marked
points, through `starPt r i`. -/
noncomputable def twoStar (r : Bool) (i : Fin 3) : Set ℂ :=
  connectedComponentIn (mulChart i '' sphere 0 1 \ ↑(twoMarks i)) (starPt r i)

theorem re_of_mem_twoMarks {i : Fin 3} {p : ℂ} (h : p ∈ twoMarks i) :
    p.re = 0 ∨ p.re = 3 / 20 := by
  obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_twoMarks.1 h
  rw [endPt, xy_re]
  fin_cases a <;> simp [arcX]

theorem starPt_mem (r : Bool) (i : Fin 3) :
    starPt r i ∈ mulChart i '' sphere 0 1 \ ↑(twoMarks i) := by
  by_cases h : r = true ∧ i = 1
  · rw [starPt, if_pos h, h.2]
    refine ⟨(mem_mulChart_sphere_iff 1 _).2 ?_, fun hm => ?_⟩
    · rw [rightPt, xy_re, xy_im]
      norm_num [mulCentre, mulScale]
    · rcases re_of_mem_twoMarks (Finset.mem_coe.1 hm) with h' | h' <;>
        rw [rightPt, xy_re] at h' <;> norm_num at h'
  · rw [starPt, if_neg h]
    refine ⟨(mem_mulChart_sphere_iff i _).2 (by rw [leftPt, xy_re, xy_im]; ring), fun hm => ?_⟩
    rcases re_of_mem_twoMarks (Finset.mem_coe.1 hm) with h' | h' <;>
      linarith [leftPt_re_neg i]

theorem twoStar_subset_circle (r : Bool) (i : Fin 3) :
    twoStar r i ⊆ mulChart i '' sphere 0 1 \ ↑(twoMarks i) :=
  connectedComponentIn_subset _ _

/-- A point of the circle of the disc `i` on the imaginary axis is one of its marked points. -/
theorem mem_twoMarks_of_re_eq_zero {i : Fin 3} {z : ℂ} (hz : z ∈ mulChart i '' sphere 0 1)
    (hre : z.re = 0) : z ∈ twoMarks i := by
  obtain ⟨⟨a, b⟩, rfl, rfl⟩ := exists_mulEnd_of_mem_mulMarks (mem_mulMarks_of_re_eq_zero hz hre)
  refine mem_twoMarks.2 ⟨(Fin.castLE (by norm_num) a, b), ?_, ?_⟩
  · fin_cases a <;> cases b <;> rfl
  · fin_cases a <;> cases b <;>
      simp [endPt, endH, arcX, arcTop, arcBot, mulEnd, mulTop, mulBot, xy, axisPt]

/-- A point of the circle of `D₁` on the line `re z = 3 / 20` is one of its marked points. -/
theorem mem_twoMarks_one_of_re_eq {z : ℂ} (hz : z ∈ mulChart 1 '' sphere 0 1)
    (hre : z.re = 3 / 20) : z ∈ twoMarks 1 := by
  rw [mem_mulChart_sphere_iff, hre] at hz
  change (3 / 20 : ℝ) ^ 2 + (z.im - 1 / 2) ^ 2 = (1 / 4) ^ 2 at hz
  have h : (z.im - 7 / 10) * (z.im - 3 / 10) = 0 := by linear_combination hz
  rcases mul_eq_zero.1 h with h | h
  · refine mem_twoMarks.2 ⟨(3, true), rfl, ?_⟩
    apply Complex.ext <;> simp [endPt, endH, arcX, arcBot, xy_re, xy_im, hre]
    linarith
  · refine mem_twoMarks.2 ⟨(4, false), rfl, ?_⟩
    apply Complex.ext <;> simp [endPt, endH, arcX, arcTop, xy_re, xy_im, hre]
    linarith

/-- The stars through the leftmost points lie to the left of the imaginary axis. -/
theorem re_neg_of_mem_twoStar {r : Bool} {i : Fin 3} (h : ¬(r = true ∧ i = 1)) {w : ℂ}
    (hw : w ∈ twoStar r i) : w.re < 0 := by
  have hsub := IsPreconnected.subset_left_of_subset_union (isOpen_re_lt 0) (isOpen_lt_re 0)
    (Set.disjoint_left.2 fun z (h1 : z.re < 0) (h2 : 0 < z.re) => lt_asymm h1 h2)
    (s := twoStar r i) (u := {z : ℂ | z.re < 0}) (v := {z : ℂ | 0 < z.re})
    (fun z hz => by
      have hz' := twoStar_subset_circle r i hz
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact Or.inl h
      · exact absurd (Finset.mem_coe.2 (mem_twoMarks_of_re_eq_zero hz'.1 h)) hz'.2
      · exact Or.inr h)
    ⟨_, mem_connectedComponentIn (starPt_mem r i), by
      show (starPt r i).re < 0
      rw [starPt, if_neg h]
      exact leftPt_re_neg i⟩
    isPreconnected_connectedComponentIn
  exact hsub hw

/-- The star of `D₁` through its rightmost point lies to the right of the line
`re z = 3 / 20`. -/
theorem lt_re_of_mem_twoStar {w : ℂ} (hw : w ∈ twoStar true 1) : 3 / 20 < w.re := by
  have hsub := IsPreconnected.subset_left_of_subset_union (isOpen_lt_re (3 / 20))
    (isOpen_re_lt (3 / 20))
    (Set.disjoint_left.2 fun z (h1 : 3 / 20 < z.re) (h2 : z.re < 3 / 20) => lt_asymm h1 h2)
    (s := twoStar true 1) (u := {z : ℂ | 3 / 20 < z.re}) (v := {z : ℂ | z.re < 3 / 20})
    (fun z hz => by
      have hz' := twoStar_subset_circle true 1 hz
      rcases lt_trichotomy z.re (3 / 20) with h | h | h
      · exact Or.inr h
      · exact absurd (Finset.mem_coe.2 (mem_twoMarks_one_of_re_eq hz'.1 h)) hz'.2
      · exact Or.inl h)
    ⟨_, mem_connectedComponentIn (starPt_mem true 1), by
      show 3 / 20 < (starPt true 1).re
      rw [starPt, if_pos ⟨rfl, rfl⟩, rightPt, xy_re]
      norm_num⟩
    isPreconnected_connectedComponentIn
  exact hsub hw

/-- The stars through the leftmost points lie in the closure of the left region. -/
theorem twoStar_subset_closure_left {r : Bool} {i : Fin 3} (h : ¬(r = true ∧ i = 1)) :
    twoStar r i ⊆ closure (mulSide (-1)) := by
  intro w hw
  have hre := re_neg_of_mem_twoStar h hw
  have hc := (mem_mulChart_sphere_iff i w).1 (twoStar_subset_circle r i hw).1
  fin_cases i
  · change w.re ^ 2 + (w.im - 0) ^ 2 = (1 / 1) ^ 2 at hc
    exact mem_closure_left_outer (by rw [← sub_zero w.im, hc]; norm_num) hre
  · change w.re ^ 2 + (w.im - 1 / 2) ^ 2 = (1 / 4) ^ 2 at hc
    exact mem_closure_left_inner (Or.inl rfl) (hc.trans (by norm_num)) hre
  · change w.re ^ 2 + (w.im - -1 / 2) ^ 2 = (1 / 4) ^ 2 at hc
    exact mem_closure_left_inner (Or.inr rfl) (hc.trans (by norm_num)) hre

/-- The part of the circle of `D₁` to the right of the line `re z = 3 / 20` lies in the
closure of the right region. -/
theorem mem_closure_rightSide {w : ℂ} (hw : w.re ^ 2 + (w.im - 1 / 2) ^ 2 = 1 / 16)
    (hre : 3 / 20 < w.re) : w ∈ closure rightSide := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδε, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 4 * ε ∧ δ ≤ 1 / 4 :=
    ⟨min ε (1 / 2) / 2, by positivity, by linarith [min_le_left ε (1 / 2)],
      by linarith [min_le_right ε (1 / 2)]⟩
  have hp : w.im - 1 / 2 ≤ 1 / 4 ∧ -(1 / 4) ≤ w.im - 1 / 2 := by
    constructor <;> nlinarith [sq_nonneg w.re]
  have hs0 : 0 ≤ 1 + δ := by linarith
  have h16 : (1 + δ) ^ 2 * (w.re ^ 2 + (w.im - 1 / 2) ^ 2) = (1 + δ) ^ 2 * (1 / 16) := by
    rw [hw]
  have hδδ : δ * δ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ8 hδ0.le
  have hm1 := mul_le_mul_of_nonneg_left hp.1 hs0
  have hm2 := mul_le_mul_of_nonneg_left hp.2 hs0
  have hre' : 0 < δ * w.re := mul_pos hδ0 (by linarith)
  refine ⟨axisPt (1 / 2) + ((1 + δ : ℝ) : ℂ) * (w - axisPt (1 / 2)), ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero, zero_add]
    nlinarith
  · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, axisPt_re, sub_zero,
      zero_add]
    nlinarith
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero, zero_add]
    nlinarith
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero, zero_add]
    nlinarith
  · show 3 / 20 < (axisPt (1 / 2) + ((1 + δ : ℝ) : ℂ) * (w - axisPt (1 / 2))).re
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, axisPt_re, sub_zero,
      zero_add]
    nlinarith
  · have hn : ‖w - axisPt (1 / 2)‖ = 1 / 4 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero]
      rw [hw, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : w - (axisPt (1 / 2) + ((1 + δ : ℝ) : ℂ) * (w - axisPt (1 / 2))) =
        -((δ : ℂ) * (w - axisPt (1 / 2))) := by
      push_cast
      ring
    rw [dist_eq_norm, this, norm_neg, norm_mul, hn, Complex.norm_of_nonneg hδ0.le]
    linarith

/-- The star of `D₁` through its rightmost point lies in the closure of the right region. -/
theorem twoStar_subset_closure_right : twoStar true 1 ⊆ closure rightSide := by
  intro w hw
  have hc := (mem_mulChart_sphere_iff 1 w).1 (twoStar_subset_circle true 1 hw).1
  change w.re ^ 2 + (w.im - 1 / 2) ^ 2 = (1 / 4) ^ 2 at hc
  exact mem_closure_rightSide (hc.trans (by norm_num)) (lt_re_of_mem_twoStar hw)

theorem xy_mem_rightSide : xy (1 / 2) 0 ∈ rightSide := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [xy_re, xy_im] <;> norm_num

/-! ### The two tangles -/

/-- The multiplication `2`-tangle (`r = false`) and the same picture with the star of `D₁`
moved to the other white interval of its circle (`r = true`): the discs `D₁` above `D₂`, joined
to each other and to the outer disc by the six arcs of the two vertical lines; the three
regions between the two lines are black, the region to the left of the axis and the region to
the right of the second line are white.  The stars of the outer disc and of `D₂` are the parts
of their circles to the left of the axis; so is the star of `D₁` for `r = false`, while for
`r = true` it is the part of the circle of `D₁` to the right of the second line. -/
noncomputable def twoTangle (r : Bool) : PlanarTangle where
  diagram := twoDiagram
  black := twoBlack
  black_sub := fun z hz => hz.1
  black_union := fun x hx => by
    obtain ⟨j, hj, hxj⟩ := region_spec hx.1
    rw [hj]
    have h2 := (mem_twoBlack_iff_of_mem hxj).1 hx
    exact fun w hw => (mem_twoBlack_iff_of_mem hw).2 h2
  alternate := by
    intro x hx y hy hne hmeet
    obtain ⟨i, hi, hxi⟩ := region_spec hx
    obtain ⟨j, hj, hyj⟩ := region_spec hy
    rw [hi, hj] at hne hmeet
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [mem_twoBlack_iff_of_mem hxi, mem_twoBlack_iff_of_mem hyj]
    by_contra hcon
    have hiff : 2 ≤ (i : ℕ) ↔ 2 ≤ (j : ℕ) := by tauto
    obtain ⟨z, hz1, hz2⟩ := hmeet
    exact Set.disjoint_left.1 (disjoint_twoHull i j hij hiff) (closure_twoRegion_subset i hz1)
      (closure_twoRegion_subset j hz2)
  star := twoStar r
  star_zero := fun i hi => absurd hi two_ne_zero
  star_spec := fun i _ => by
    refine ⟨⟨starPt r i, starPt_mem r i, rfl⟩, ?_⟩
    by_cases h : r = true ∧ i = 1
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨xy (1 / 2) 0, ⟨?_, fun hb => ?_⟩, ?_⟩
      · have := xy_mem_rightSide
        rw [← twoDiagram_complement_inter_right] at this
        exact this.1
      · have := hb.2.2
        rw [xy_re] at this
        norm_num at this
      · rw [component_right xy_mem_rightSide]
        exact twoStar_subset_closure_right
    · refine ⟨xy (-(1 / 2)) 0, ⟨?_, fun hb => ?_⟩, ?_⟩
      · have := xy_mem_mulSide_neg_one
        rw [← twoDiagram_complement_inter_neg] at this
        exact this.1
      · have := hb.2.1
        rw [xy_re] at this
        norm_num at this
      · rw [component_left xy_mem_mulSide_neg_one]
        exact twoStar_subset_closure_left h

theorem neg_one_mem_twoStar (r : Bool) : (-1 : ℂ) ∈ twoStar r 0 := by
  have h : starPt r 0 = -1 := by
    rw [starPt, if_neg (by simp)]
    apply Complex.ext <;> simp [leftPt, xy, mulScale, mulCentre]
  rw [← h]
  exact mem_connectedComponentIn (starPt_mem r 0)

theorem rightPt_mem_twoStar : rightPt ∈ twoStar true 1 := by
  have h : starPt true 1 = rightPt := by rw [starPt, if_pos ⟨rfl, rfl⟩]
  rw [← h]
  exact mem_connectedComponentIn (starPt_mem true 1)

theorem endDisc_false_ne_true : ∀ a : Fin 6, endDisc (a, false) ≠ endDisc (a, true) := by
  decide

theorem eq_of_endDisc_zero_two : ∀ x : Fin 6 × Bool, endDisc x = 0 → endDisc (x.1, !x.2) = 2 →
    x = (2, true) ∨ x = (5, true) := by
  decide

theorem eq_of_endDisc_zero_one : ∀ y : Fin 6 × Bool, endDisc y = 0 → endDisc (y.1, !y.2) = 1 →
    y = (0, false) ∨ y = (3, false) := by
  decide

/-- The ends on the outer circle of the arcs from `D₂` lie below the real axis. -/
theorem endPt_im_neg {x : Fin 6 × Bool} (h0 : endDisc x = 0) (h2 : endDisc (x.1, !x.2) = 2) :
    (endPt x).im < 0 := by
  have e := rim_pos
  rcases eq_of_endDisc_zero_two x h0 h2 with rfl | rfl <;> simp [endPt, endH, arcBot, xy_im]
  linarith

/-- The ends on the outer circle of the arcs from `D₁` lie above the real axis. -/
theorem endPt_im_pos {y : Fin 6 × Bool} (h0 : endDisc y = 0) (h1 : endDisc (y.1, !y.2) = 1) :
    0 < (endPt y).im := by
  have e := rim_pos
  rcases eq_of_endDisc_zero_one y h0 h1 with rfl | rfl <;> simp [endPt, endH, arcTop, xy_im]
  linarith

/-- The picture with all three stars on the left is a multiplication tangle of colour `2`. -/
theorem isMultiplication_twoTangle : (twoTangle false).IsMultiplication 2 := by
  have hend : ∀ x : Fin 6 × Bool, ∀ i : Fin 3,
      (twoTangle false).diagram.curves.endpoint x ∈ (twoTangle false).diagram.marks i →
      endDisc x = i := fun x i h => by
    have e : (twoTangle false).diagram.curves.endpoint x = endPt x := twoCurves_endpoint x
    rw [e] at h
    exact endDisc_eq_of_mem h
  refine ⟨rfl, fun _ => rfl, rfl, fun a i h => ?_,
    fun _ => ⟨⟨xy (-(1 / 2)) 0, ⟨?_, fun hb => ?_⟩, fun i => ?_⟩, -1, neg_one_mem_twoStar false,
      fun x y hx0 hx2 hy0 hy1 => ?_⟩⟩
  · exact endDisc_false_ne_true a ((hend (a, false) i h.1).trans (hend (a, true) i h.2).symm)
  · have := xy_mem_mulSide_neg_one
    rw [← twoDiagram_complement_inter_neg] at this
    exact this.1
  · have := hb.2.1
    rw [xy_re] at this
    norm_num at this
  · show twoStar false i ⊆ closure (connectedComponentIn twoDiagram.complement (xy (-(1 / 2)) 0))
    rw [component_left xy_mem_mulSide_neg_one]
    exact twoStar_subset_closure_left (by simp)
  · have hx := endPt_im_neg (hend x 0 hx0) (hend (x.1, !x.2) 2 hx2)
    have hy := endPt_im_pos (hend y 0 hy0) (hend (y.1, !y.2) 1 hy1)
    have ex : (twoTangle false).diagram.curves.endpoint x = endPt x := twoCurves_endpoint x
    have ey : (twoTangle false).diagram.curves.endpoint y = endPt y := twoCurves_endpoint y
    rw [ex, ey]
    have h1 : toIcoMod Real.two_pi_pos 0 (arg (endPt x / -1)) < π :=
      toIcoMod_arg_lt_pi (by rw [div_neg, div_one, Complex.neg_im]; linarith)
    have h2 : π < toIcoMod Real.two_pi_pos 0 (arg (endPt y / -1)) :=
      pi_lt_toIcoMod_arg (by rw [div_neg, div_one, Complex.neg_im]; linarith)
    exact h1.trans h2

/-- Some white region of the tangle touches the stars of all its discs. -/
def TouchesStars (T : PlanarTangle) : Prop :=
  ∃ x ∈ T.diagram.complement \ T.black,
    ∀ i, T.star i ⊆ closure (connectedComponentIn T.diagram.complement x)

/-- Diffeomorphisms and renumberings of the internal discs respect the property that some
white region touches the stars of all the discs. -/
theorem touchesStars_iff_of_isRenumbering {T S : PlanarTangle}
    {σ : Fin T.diagram.n ≃ Fin S.diagram.n} (h : T.IsRenumbering S σ) :
    TouchesStars T ↔ TouchesStars S := by
  obtain ⟨φ, -, hB, hd, hs, hb⟩ := h
  have hball : φ '' ball 0 1 = ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, φ.image_interior, hB]
  have hdisc : φ '' (⋃ i : Fin T.diagram.n, T.diagram.disc i.succ) =
      ⋃ j : Fin S.diagram.n, S.diagram.disc j.succ := by
    rw [image_iUnion, iUnion_congr fun i => (hd i.succ (σ i).succ (Or.inr ⟨i, rfl, rfl⟩)).1]
    exact σ.surjective.iUnion_comp fun j => S.diagram.disc j.succ
  have hC : φ '' T.diagram.complement = S.diagram.complement := by
    rw [PlanarDiagram.complement, image_sdiff φ.injective, hball, image_union, hs, hdisc]
    rfl
  have hcomp : ∀ x ∈ T.diagram.complement,
      closure (connectedComponentIn S.diagram.complement (φ x)) =
        φ '' closure (connectedComponentIn T.diagram.complement x) := fun x hx => by
    rw [φ.image_closure, φ.image_connectedComponentIn hx, hC]
  have key : ∀ x ∈ T.diagram.complement,
      (∀ i, T.star i ⊆ closure (connectedComponentIn T.diagram.complement x)) ↔
        ∀ j, S.star j ⊆ closure (connectedComponentIn S.diagram.complement (φ x)) := by
    intro x hx
    constructor
    · intro hstar j
      obtain ⟨i, hij⟩ : ∃ i : Fin (T.diagram.n + 1),
          i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ a).succ := by
        refine Fin.cases ?_ (fun b => ?_) j
        · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(σ.symm b).succ, Or.inr ⟨σ.symm b, rfl, by rw [σ.apply_symm_apply]⟩⟩
      rw [hcomp x hx, ← (hd i j hij).2.2.2]
      exact image_mono (hstar i)
    · intro hstar i
      obtain ⟨j, hij⟩ : ∃ j : Fin (S.diagram.n + 1),
          i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ a).succ := by
        refine Fin.cases ?_ (fun a => ?_) i
        · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(σ a).succ, Or.inr ⟨a, rfl, rfl⟩⟩
      have h := hstar j
      rw [hcomp x hx, ← (hd i j hij).2.2.2] at h
      exact (image_subset_image_iff φ.injective).1 h
  constructor
  · rintro ⟨x, ⟨hxC, hxb⟩, hstar⟩
    refine ⟨φ x, ⟨hC ▸ mem_image_of_mem φ hxC, fun hφb => hxb ?_⟩, (key x hxC).1 hstar⟩
    rw [← hb] at hφb
    obtain ⟨y, hy, hyx⟩ := hφb
    rwa [← φ.injective hyx]
  · rintro ⟨y, ⟨hyC, hyb⟩, hstar⟩
    rw [← hC] at hyC
    obtain ⟨x, hxC, rfl⟩ := hyC
    exact ⟨x, ⟨hxC, fun hxb => hyb (hb ▸ mem_image_of_mem φ hxb)⟩, (key x hxC).2 hstar⟩

/-- A white region touches the three stars of the multiplication `2`-tangle: the left one. -/
theorem touchesStars_twoTangle : TouchesStars (twoTangle false) :=
  (isMultiplication_twoTangle.2.2.2.2 two_ne_zero).1

/-- With the star of `D₁` on the right, no white region touches the stars of the outer disc
and of `D₁`. -/
theorem not_touchesStars_twoTangle : ¬TouchesStars (twoTangle true) := by
  rintro ⟨x, ⟨hxC, hxb⟩, hstar⟩
  obtain ⟨j, hj, hxj⟩ := region_spec hxC
  have hstar' : ∀ i, twoStar true i ⊆ closure (twoRegion j) := fun i => hj ▸ hstar i
  have hb : ¬2 ≤ (j : ℕ) := fun h2 => hxb ((mem_twoBlack_iff_of_mem hxj).2 h2)
  have e0 := closure_twoRegion_subset j (hstar' 0 (neg_one_mem_twoStar true))
  have e1 := closure_twoRegion_subset j (hstar' 1 rightPt_mem_twoStar)
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with h | h
  · obtain rfl : j = 0 := Fin.ext h
    have : rightPt.re ≤ 0 := e1
    rw [rightPt, xy_re] at this
    norm_num at this
  · obtain rfl : j = 1 := Fin.ext h
    have : 3 / 20 ≤ (-1 : ℂ).re := e0
    norm_num at this

/-- With the star of `D₁` on the right the picture is not a multiplication tangle: no white
region touches the stars of the outer disc and of `D₁`. -/
theorem not_isMultiplication_twoTangle (k : ℕ) : ¬(twoTangle true).IsMultiplication k := by
  rintro ⟨-, hcol, -, -, h⟩
  have hk : k = 2 := (hcol 0).symm
  exact not_touchesStars_twoTangle (h (by rw [hk]; norm_num)).1

theorem twoStar_true_eq {i : Fin 3} (h : i ≠ 1) : twoStar true i = twoStar false i := by
  rw [twoStar, twoStar, starPt, starPt, if_neg (fun h' => h h'.2), if_neg (by simp)]

/-- The two pictures are not diffeomorphic: a diffeomorphism would keep the left region, whose
closure contains the star of the outer disc, and the star of `D₁` would stay in its closure. -/
theorem not_equiv_twoTangle : ¬(twoTangle false).Equiv (twoTangle true) := by
  rintro ⟨φ, -, hB, -, hd, hs, hb⟩
  have hball : φ '' ball 0 1 = ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, φ.image_interior, hB]
  have hstar0 : φ '' twoStar false 0 = twoStar true 0 := (hd 0 0 rfl).2.2.2
  have hstar1 : φ '' twoStar false 1 = twoStar true 1 := (hd 1 1 rfl).2.2.2
  have hs' : φ '' twoDiagram.curves.support = twoDiagram.curves.support := hs
  have hb' : φ '' twoBlack = twoBlack := hb
  have hdisc : ∀ i : Fin twoDiagram.n, φ '' twoDiagram.disc i.succ = twoDiagram.disc i.succ :=
    fun i => (hd i.succ i.succ rfl).1
  have hC : φ '' twoDiagram.complement = twoDiagram.complement := by
    rw [PlanarDiagram.complement, image_sdiff φ.injective, hball, image_union, image_iUnion, hs',
      iUnion_congr hdisc]
  have hL : mulSide (-1) ⊆ twoDiagram.complement \ twoBlack := by
    rw [← twoDiagram_complement_inter_neg]
    rintro z ⟨hz, hre⟩
    exact ⟨hz, fun hzb => lt_asymm hre hzb.2.1⟩
  have hsub : φ '' mulSide (-1) ⊆ {z : ℂ | z.re < 0} ∪ {z | 3 / 20 < z.re} := by
    refine (image_mono hL).trans ?_
    rw [image_sdiff φ.injective, hC, hb']
    rintro z ⟨hz, hzb⟩
    rcases complement_cases hz with h | h | ⟨h1, h2, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨hz, h1, h2⟩ hzb
  have hcl : ∀ i, φ '' twoStar false i ⊆ closure (φ '' mulSide (-1)) := fun i => by
    rw [← φ.image_closure]
    exact image_mono (twoStar_subset_closure_left (by simp))
  have h0 : (-1 : ℂ) ∈ closure (φ '' mulSide (-1)) :=
    hcl 0 (by rw [hstar0]; exact neg_one_mem_twoStar true)
  have h1 : rightPt ∈ closure (φ '' mulSide (-1)) :=
    hcl 1 (by rw [hstar1]; exact rightPt_mem_twoStar)
  rcases (isPreconnected_mulSide_neg_one.image _ φ.continuous.continuousOn).subset_or_subset
    (isOpen_re_lt 0) (isOpen_lt_re (3 / 20))
    (Set.disjoint_left.2 fun z (h1 : z.re < 0) (h2 : 3 / 20 < z.re) => by linarith) hsub
    with h | h
  · have : rightPt ∈ {z : ℂ | z.re ≤ 0} :=
      closure_minimal (h.trans fun z (hz : z.re < 0) => hz.le)
        (isClosed_le Complex.continuous_re continuous_const) h1
    have h' : rightPt.re ≤ 0 := this
    rw [rightPt, xy_re] at h'
    norm_num at h'
  · have : (-1 : ℂ) ∈ {z : ℂ | 3 / 20 ≤ z.re} :=
      closure_minimal (h.trans fun z (hz : 3 / 20 < z.re) => hz.le)
        (isClosed_le continuous_const Complex.continuous_re) h0
    have h' : 3 / 20 ≤ (-1 : ℂ).re := this
    norm_num at h'

end PlanarAlgebra.MulTwo
