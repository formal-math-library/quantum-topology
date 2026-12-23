import Canon.Skein.Stated.MarkedSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# An annulus with two boundary edges, and the topology of its boundary

The annulus `S¹ × [0,1]` is made a marked surface by two disjoint closed arcs of its outer circle
`S¹ × {1}`: the arc over `|Re z| ≤ 3/5` in the upper half plane, and its opposite; together they
cover the points `(z, 1)` with `|Re z| ≤ 3/5` (`iUnion_range_edge_annulus`).  This file works out
the topology of the boundary of the annulus around that set, without naming any notion built on
marked surfaces:

* the boundary is the union of the two circles (`mem_boundary_iff`), and its connected components
  are these circles (`connectedComponentIn_boundary`);
* off the edges the boundary consists of the inner circle and of the two open arcs `arc true`,
  `arc false` of the outer circle (`mem_offEdges_iff`), and these three sets are the connected
  components of that set (`connectedComponentIn_offEdges_of_mem_innerCircle`,
  `connectedComponentIn_offEdges_of_mem_arc`);
* each circle is homeomorphic to the circle (`levelHomeo`) and each arc to the open unit interval
  (`arcHomeo`), and neither is homeomorphic to the other kind (`not_compactSpace_arc`,
  `not_nonempty_homeomorph_Ioo`).
-/

noncomputable section

open Set unitInterval
open scoped Manifold

namespace AnnulusPunctures

/-- The annulus `S¹ × [0,1]`. -/
abbrev Ann : Type := Circle × Icc (0 : ℝ) 1

/-- The model of the annulus: the model of the circle times the model of the interval. -/
abbrev annModel := (𝓡 1).prod (𝓡∂ 1)

/-- The point `a + b i` of the unit circle, for `a² + b² = 1`. -/
def mkPt (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨(a : ℂ) + (b : ℂ) * Complex.I, by
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_add_mul_I, h, Real.sqrt_one]⟩

/-- The real part of the point `mkPt a b h` of the circle is `a`. -/
theorem mkPt_re (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ((mkPt a b h : ℂ)).re = a := by
  simp [mkPt]

/-- The imaginary part of the point `mkPt a b h` of the circle is `b`. -/
theorem mkPt_im (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ((mkPt a b h : ℂ)).im = b := by
  simp [mkPt]

/-- The coordinates of a point of the unit circle satisfy `x² + y² = 1`. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith

/-- A point of the unit circle is determined by its two coordinates. -/
theorem circle_ext {z w : Circle} (hre : (z : ℂ).re = (w : ℂ).re)
    (him : (z : ℂ).im = (w : ℂ).im) : z = w :=
  Circle.coe_injective (Complex.ext hre him)

/-- The sign `1` of the upper edge (`true`) and `-1` of the lower edge (`false`). -/
def sgn (b : Bool) : ℝ := cond b 1 (-1)

/-- The square of the sign `sgn b` is `1`. -/
theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

/-- The abscissa `6t/5 - 3/5` of the upper edge at the time `t`; it runs through `[-3/5, 3/5]`. -/
def xc (t : I) : ℝ := 6 / 5 * (t : ℝ) - 3 / 5

/-- The abscissa `xc t` lies between `-3/5` and `3/5`. -/
theorem xc_bounds (t : I) : -(3 / 5) ≤ xc t ∧ xc t ≤ 3 / 5 := by
  have := t.2.1
  have := t.2.2
  constructor <;> simp only [xc] <;> linarith

/-- The number `√(1 - (xc t)²)` is at least `4/5`. -/
theorem four_fifths_le_sqrt (t : I) : 4 / 5 ≤ Real.sqrt (1 - xc t ^ 2) := by
  obtain ⟨h1, h2⟩ := xc_bounds t
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- The squares of `sgn b * xc t` and of `sgn b * √(1 - (xc t)²)` add up to `1`. -/
theorem edgePt_sq (b : Bool) (t : I) :
    (sgn b * xc t) ^ 2 + (sgn b * Real.sqrt (1 - xc t ^ 2)) ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := xc_bounds t
  have h0 : 0 ≤ 1 - xc t ^ 2 := by nlinarith
  have hs := Real.sq_sqrt h0
  have := sgn_sq b
  nlinarith

/-- The edge `b` at the time `t`: the point `±(x + i √(1 - x²))`, `x = 6t/5 - 3/5`, of the outer
circle, with the sign `+` for the upper edge. -/
def edgeMap (b : Bool) : C(I, Ann) where
  toFun t := (mkPt (sgn b * xc t) (sgn b * Real.sqrt (1 - xc t ^ 2)) (edgePt_sq b t), 1)
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_const
    unfold mkPt xc
    exact Continuous.subtype_mk (by fun_prop) _

/-- The real part of the first coordinate of `edgeMap b t` is `sgn b * xc t`. -/
theorem edgeMap_re (b : Bool) (t : I) : ((edgeMap b t).1 : ℂ).re = sgn b * xc t :=
  mkPt_re _ _ (edgePt_sq b t)

/-- The imaginary part of the first coordinate of `edgeMap b t` is `sgn b * √(1 - (xc t)²)`. -/
theorem edgeMap_im (b : Bool) (t : I) :
    ((edgeMap b t).1 : ℂ).im = sgn b * Real.sqrt (1 - xc t ^ 2) :=
  mkPt_im _ _ (edgePt_sq b t)

/-- The boundary of the annulus is the union of the circles `S¹ × {0}` and `S¹ × {1}`. -/
theorem mem_boundary_iff (p : Ann) : p ∈ annModel.boundary Ann ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h0 : (⊥ : Icc (0 : ℝ) 1) = 0 := rfl
  have h1 : (⊤ : Icc (0 : ℝ) 1) = 1 := rfl
  rw [boundary_product (𝓡 1), ← h0, ← h1]
  simp [Set.prod]

/-- The two edges are disjoint arcs: the sign of the imaginary part tells the edge, and the real
part the time. -/
theorem edgeMap_injective : Function.Injective fun p : Bool × I => edgeMap p.1 p.2 := by
  rintro ⟨b, t⟩ ⟨b', t'⟩ h
  have hre := congrArg (fun p : Ann => ((p.1 : ℂ)).re) h
  have him := congrArg (fun p : Ann => ((p.1 : ℂ)).im) h
  simp only [edgeMap_re, edgeMap_im] at hre him
  have ht := four_fifths_le_sqrt t
  have ht' := four_fifths_le_sqrt t'
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [sgn, cond] at him ⊢ <;> linarith
  subst hb
  have hx : xc t = xc t' := by
    cases b <;> simp only [sgn, cond] at hre <;> linarith
  have : (t : ℝ) = t' := by simp only [xc] at hx; linarith
  exact Prod.ext rfl (Subtype.ext this)

/-- The annulus `S¹ × [0,1]` with two edges on its outer circle `S¹ × {1}`: the arc of the points
with `|Re z| ≤ 3/5` and `Im z > 0` and the opposite arc. -/
def annulus : ArcMarkedSurface annModel Ann where
  Edge := Bool
  edge := edgeMap
  injective := edgeMap_injective
  edge_mem a t := (mem_boundary_iff _).2 (Or.inr rfl)
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- A point lies on an edge exactly if it is on the outer circle and `|Re z| ≤ 3/5`. -/
theorem mem_edges_iff (p : Ann) :
    p ∈ ⋃ a, range (annulus.edge a) ↔ p.2 = 1 ∧ |((p.1 : ℂ)).re| ≤ 3 / 5 := by
  constructor
  · rintro ⟨_, ⟨(b : Bool), rfl⟩, t, rfl⟩
    refine ⟨rfl, ?_⟩
    change |((edgeMap b t).1 : ℂ).re| ≤ 3 / 5
    rw [edgeMap_re, abs_le]
    obtain ⟨h1, h2⟩ := xc_bounds t
    cases b <;> simp only [sgn, cond] <;> constructor <;> linarith
  · rintro ⟨h2, hre⟩
    obtain ⟨z, c⟩ := p
    simp only at h2 hre
    subst h2
    rw [abs_le] at hre
    have hz := re_sq_add_im_sq z
    have him : (z : ℂ).im ≠ 0 := by
      intro h0
      rw [h0] at hz
      nlinarith
    rcases lt_or_gt_of_ne him with hneg | hpos
    · refine mem_iUnion.2 ⟨false, ⟨⟨(3 / 5 - (z : ℂ).re) * 5 / 6, ?_, ?_⟩, ?_⟩⟩
      · nlinarith
      · nlinarith
      · refine Prod.ext (circle_ext ?_ ?_) rfl
        · change ((edgeMap false _).1 : ℂ).re = _
          rw [edgeMap_re]
          simp only [sgn, cond, xc]
          ring
        · change ((edgeMap false _).1 : ℂ).im = _
          rw [edgeMap_im]
          simp only [sgn, cond, xc]
          have : 1 - (6 / 5 * ((3 / 5 - (z : ℂ).re) * 5 / 6) - 3 / 5) ^ 2 = (-(z : ℂ).im) ^ 2 := by
            nlinarith
          rw [this, Real.sqrt_sq (by linarith)]
          ring
    · refine mem_iUnion.2 ⟨true, ⟨⟨((z : ℂ).re + 3 / 5) * 5 / 6, ?_, ?_⟩, ?_⟩⟩
      · nlinarith
      · nlinarith
      · refine Prod.ext (circle_ext ?_ ?_) rfl
        · change ((edgeMap true _).1 : ℂ).re = _
          rw [edgeMap_re]
          simp only [sgn, cond, xc]
          ring
        · change ((edgeMap true _).1 : ℂ).im = _
          rw [edgeMap_im]
          simp only [sgn, cond, xc]
          have : 1 - (6 / 5 * (((z : ℂ).re + 3 / 5) * 5 / 6) - 3 / 5) ^ 2 = ((z : ℂ).im) ^ 2 := by
            nlinarith
          rw [this, Real.sqrt_sq (by linarith)]
          ring

/-- A preconnected set of boundary points of the annulus lies on one of the two circles. -/
theorem height_eq_of_isPreconnected {T : Set Ann} (hT : IsPreconnected T)
    (hTb : T ⊆ annModel.boundary Ann) {p q : Ann} (hp : p ∈ T) (hq : q ∈ T) : p.2 = q.2 := by
  have hI : IsPreconnected ((fun r : Ann => ((r.2 : ℝ))) '' T) :=
    hT.image _ (by fun_prop)
  have hval : ∀ r ∈ T, ((r.2 : ℝ)) = 0 ∨ ((r.2 : ℝ)) = 1 := by
    intro r hr
    rcases (mem_boundary_iff r).1 (hTb hr) with h | h <;> rw [h] <;> simp
  have key : ∀ r ∈ T, ∀ r' ∈ T, ((r.2 : ℝ)) = 0 → ((r'.2 : ℝ)) = 1 → False := by
    intro r hr r' hr' h0 h1
    have hsub := hI.Icc_subset ⟨r, hr, h0⟩ ⟨r', hr', h1⟩
    obtain ⟨u, hu, hu'⟩ := hsub (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    simp only at hu'
    rcases hval u hu with h | h <;> rw [h] at hu' <;> norm_num at hu'
  apply Subtype.ext
  rcases hval p hp with hp0 | hp1 <;> rcases hval q hq with hq0 | hq1
  · rw [hp0, hq0]
  · exact (key p hp q hq hp0 hq1).elim
  · exact (key q hq p hp hq0 hp1).elim
  · rw [hp1, hq1]

/-- The two edges cover exactly the points `(z, 1)` of the outer circle with `|Re z| ≤ 3/5`. -/
theorem iUnion_range_edge_annulus :
    ⋃ a, range (annulus.edge a) = {p : Ann | p.2 = 1 ∧ |((p.1 : ℂ)).re| ≤ 3 / 5} :=
  Set.ext mem_edges_iff

/-- The boundary of the annulus with the points `(z, 1)`, `|Re z| ≤ 3/5`, of the two edges
removed. -/
abbrev offEdges : Set Ann :=
  annModel.boundary Ann \ {p : Ann | p.2 = 1 ∧ |((p.1 : ℂ)).re| ≤ 3 / 5}

/-- The inner circle `S¹ × {0}`. -/
def innerCircle : Set Ann := {p | p.2 = 0}

/-- The outer circle `S¹ × {1}`, on which the two edges lie. -/
def outerCircle : Set Ann := {p | p.2 = 1}

/-- The point `(1, 0)` of the inner circle. -/
def innerBase : Ann := (1, 0)

/-- The point `(1, 1)` of the outer circle. -/
def outerBase : Ann := (1, 1)

/-- The point `innerBase` does not lie on the outer circle. -/
theorem innerBase_notMem_outerCircle : innerBase ∉ outerCircle := by
  intro h
  have := congrArg Subtype.val (show innerBase.2 = 1 from h)
  simp [innerBase] at this

/-- The inner circle and the outer circle are different sets. -/
theorem innerCircle_ne_outerCircle : innerCircle ≠ outerCircle := fun h =>
  innerBase_notMem_outerCircle (h ▸ (rfl : innerBase.2 = 0))

/-- Each circle `S¹ × {c}` of the annulus is preconnected. -/
theorem isPreconnected_level (c : Icc (0 : ℝ) 1) : IsPreconnected {p : Ann | p.2 = c} := by
  have : {p : Ann | p.2 = c} = range fun z : Circle => (z, c) := by
    ext ⟨z, d⟩
    simp [eq_comm]
  rw [this]
  exact isPreconnected_range (by fun_prop)

/-- Each circle `S¹ × {c}` of the annulus is homeomorphic to the circle. -/
def levelHomeo (c : Icc (0 : ℝ) 1) : {p : Ann | p.2 = c} ≃ₜ Circle where
  toFun p := p.1.1
  invFun z := ⟨(z, c), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- The connected component of a boundary point `p` in the boundary is the circle through `p`. -/
theorem connectedComponentIn_boundary {p : Ann} (hp : p ∈ annModel.boundary Ann) :
    connectedComponentIn (annModel.boundary Ann) p = {q : Ann | q.2 = p.2} := by
  apply Subset.antisymm
  · intro q hq
    exact height_eq_of_isPreconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hq (mem_connectedComponentIn hp)
  · refine (isPreconnected_level p.2).subset_connectedComponentIn rfl ?_
    intro q hq
    change q.2 = p.2 at hq
    exact (mem_boundary_iff q).2 (hq ▸ (mem_boundary_iff p).1 hp)

/-- The inner circle carries no edge point. -/
theorem innerCircle_subset : innerCircle ⊆ offEdges := by
  intro p hp
  refine ⟨(mem_boundary_iff p).2 (Or.inl hp), fun h => ?_⟩
  have h2 : p.2 = 1 := h.1
  change p.2 = 0 at hp
  rw [hp] at h2
  have := congrArg Subtype.val h2
  simp at this

/-- Off the edges, the connected component of a point of the inner circle is the inner circle. -/
theorem connectedComponentIn_offEdges_of_mem_innerCircle {p : Ann} (hp : p ∈ innerCircle) :
    connectedComponentIn offEdges p = innerCircle := by
  have hx : p ∈ offEdges := innerCircle_subset hp
  apply Subset.antisymm
  · intro q hq
    have := height_eq_of_isPreconnected (isPreconnected_connectedComponentIn)
      ((connectedComponentIn_subset _ _).trans sdiff_subset) hq (mem_connectedComponentIn hx)
    exact this.trans hp
  · exact (isPreconnected_level 0).subset_connectedComponentIn hp innerCircle_subset

/-- The open arc of the outer circle between the two edges on the side of `1` (`true`,
`Re z > 3/5`) or of `-1` (`false`, `Re z < -3/5`). -/
def arc (b : Bool) : Set Ann := {p | p.2 = 1 ∧ 3 / 5 < sgn b * ((p.1 : ℂ)).re}

/-- The point `±1` of the outer circle, the middle of `arc b`. -/
def arcBase (b : Bool) : Ann := (mkPt (sgn b) 0 (by rw [sgn_sq]; norm_num), 1)

/-- The real part of the first coordinate of `arcBase b` is `sgn b`. -/
theorem arcBase_re (b : Bool) : ((arcBase b).1 : ℂ).re = sgn b := by
  simp [arcBase, mkPt]

/-- The point `arcBase b` lies on `arc b`. -/
theorem arcBase_mem (b : Bool) : arcBase b ∈ arc b := by
  refine ⟨rfl, ?_⟩
  rw [arcBase_re]
  have := sgn_sq b
  nlinarith

/-- The arc on the side of `1` consists of the points `(z, 1)` with `Re z > 3/5`. -/
theorem arc_true : arc true = {p : Ann | p.2 = 1 ∧ 3 / 5 < ((p.1 : ℂ)).re} := by
  ext p
  simp [arc, sgn]

/-- The arc on the side of `-1` consists of the points `(z, 1)` with `Re z < -3/5`. -/
theorem arc_false : arc false = {p : Ann | p.2 = 1 ∧ ((p.1 : ℂ)).re < -(3 / 5)} := by
  ext p
  simp only [arc, sgn, cond, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The two arcs carry no edge point. -/
theorem arc_subset (b : Bool) : arc b ⊆ offEdges := by
  rintro p ⟨h2, hre⟩
  refine ⟨(mem_boundary_iff p).2 (Or.inr h2), fun h => ?_⟩
  have h' : |((p.1 : ℂ)).re| ≤ 3 / 5 := h.2
  rw [abs_le] at h'
  cases b <;> simp only [sgn, cond] at hre <;> linarith [h'.1, h'.2]

/-- Off the edges, the boundary of the annulus consists of the inner circle and the two arcs. -/
theorem mem_offEdges_iff (p : Ann) :
    p ∈ offEdges ↔ p ∈ innerCircle ∨ p ∈ arc true ∨ p ∈ arc false := by
  constructor
  · rintro ⟨hb, he⟩
    rcases (mem_boundary_iff p).1 hb with h | h
    · exact Or.inl h
    · have hre : 3 / 5 < |((p.1 : ℂ)).re| := by
        by_contra hle
        exact he ⟨h, not_lt.1 hle⟩
      rcases lt_abs.1 hre with h' | h'
      · exact Or.inr (Or.inl ⟨h, by simpa [sgn] using h'⟩)
      · exact Or.inr (Or.inr ⟨h, by simpa [sgn] using h'⟩)
  · rintro (h | h | h)
    · exact innerCircle_subset h
    · exact arc_subset true h
    · exact arc_subset false h

/-- For a point `p` of `arc b`, the square of the imaginary part of its first coordinate is less
than `16/25`. -/
theorem arc_im_sq {b : Bool} {p : Ann} (hp : p ∈ arc b) : ((p.1 : ℂ)).im ^ 2 < 16 / 25 := by
  have hz := re_sq_add_im_sq p.1
  have hs := sgn_sq b
  have h1 : 9 / 25 < (sgn b * ((p.1 : ℂ)).re) ^ 2 := by nlinarith [hp.2]
  rw [mul_pow, hs, one_mul] at h1
  linarith

/-- The ordinate `8u/5 - 4/5` of the point of an arc with the parameter `u`; it runs through
`(-4/5, 4/5)`. -/
def yc (u : Ioo (0 : ℝ) 1) : ℝ := 8 / 5 * (u : ℝ) - 4 / 5

/-- The squares of `sgn b * √(1 - (yc u)²)` and of `yc u` add up to `1`. -/
theorem arcPt_sq (b : Bool) (u : Ioo (0 : ℝ) 1) :
    (sgn b * Real.sqrt (1 - yc u ^ 2)) ^ 2 + yc u ^ 2 = 1 := by
  have h0 : 0 ≤ 1 - yc u ^ 2 := by
    have := u.2.1
    have := u.2.2
    simp only [yc]
    nlinarith
  rw [mul_pow, sgn_sq, one_mul, Real.sq_sqrt h0]
  ring

/-- Each arc is homeomorphic to the open unit interval, by its ordinate. -/
def arcHomeo (b : Bool) : arc b ≃ₜ Ioo (0 : ℝ) 1 where
  toFun p := ⟨(((p.1.1 : ℂ)).im + 4 / 5) * 5 / 8, by
    have := arc_im_sq p.2
    constructor <;> nlinarith⟩
  invFun u := ⟨(mkPt (sgn b * Real.sqrt (1 - yc u ^ 2)) (yc u) (arcPt_sq b u), 1), rfl, by
    simp only [mkPt_re]
    have := sgn_sq b
    rw [← mul_assoc, ← sq, this, one_mul, Real.lt_sqrt (by norm_num)]
    have := u.2.1
    have := u.2.2
    simp only [yc]
    nlinarith⟩
  left_inv p := by
    obtain ⟨⟨z, c⟩, hc, hre⟩ := p
    simp only at hc hre
    subst hc
    apply Subtype.ext
    refine Prod.ext (circle_ext ?_ ?_) rfl
    · simp only [mkPt_re, yc]
      have hz := re_sq_add_im_sq z
      have hs := sgn_sq b
      have : 1 - (8 / 5 * (((z : ℂ).im + 4 / 5) * 5 / 8) - 4 / 5) ^ 2
          = (sgn b * (z : ℂ).re) ^ 2 := by
        rw [mul_pow, hs]
        nlinarith
      rw [this, Real.sqrt_sq (by linarith), ← mul_assoc, ← sq, hs, one_mul]
    · simp only [mkPt_im, yc]
      ring
  right_inv u := by
    apply Subtype.ext
    simp only [mkPt_im, yc]
    ring
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_const
    unfold mkPt yc
    exact Continuous.subtype_mk (by fun_prop) _

/-- Each arc `arc b` is preconnected. -/
theorem isPreconnected_arc (b : Bool) : IsPreconnected (arc b) := by
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hr : range (fun u => (((arcHomeo b).symm u : arc b) : Ann)) = arc b := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ((arcHomeo b).symm u).2
    · intro hp
      exact ⟨arcHomeo b ⟨p, hp⟩, by simp⟩
  rw [← hr]
  exact isPreconnected_range (by fun_prop)

/-- Off the edges, the connected component of the middle `±1` of an arc is that arc. -/
theorem connectedComponentIn_arcBase (b : Bool) :
    connectedComponentIn offEdges (arcBase b) = arc b := by
  have hx : arcBase b ∈ offEdges := arc_subset b (arcBase_mem b)
  have hC : IsPreconnected (connectedComponentIn offEdges (arcBase b)) :=
    isPreconnected_connectedComponentIn
  have hCs : connectedComponentIn offEdges (arcBase b) ⊆ offEdges :=
    connectedComponentIn_subset _ _
  have hx' := mem_connectedComponentIn hx
  have top : ∀ r ∈ connectedComponentIn offEdges (arcBase b), r.2 = 1 := fun r hr =>
    height_eq_of_isPreconnected hC (hCs.trans sdiff_subset) hr hx'
  have far : ∀ r ∈ connectedComponentIn offEdges (arcBase b), 3 / 5 < |((r.1 : ℂ)).re| := by
    intro r hr
    have hr' : ¬(r.2 = 1 ∧ |((r.1 : ℂ)).re| ≤ 3 / 5) := (hCs hr).2
    push Not at hr'
    exact hr' (top r hr)
  apply Subset.antisymm
  · intro r hr
    refine ⟨top r hr, ?_⟩
    by_contra hneg
    push Not at hneg
    have hI : IsPreconnected ((fun q : Ann => sgn b * ((q.1 : ℂ)).re) ''
        connectedComponentIn offEdges (arcBase b)) := hC.image _ (by fun_prop)
    have hbase : sgn b * ((arcBase b).1 : ℂ).re = 1 := by
      rw [arcBase_re, ← sq, sgn_sq]
    have hlt : sgn b * ((r.1 : ℂ)).re < -(3 / 5) := by
      rcases lt_abs.1 (far r hr) with h | h <;> cases b <;> simp only [sgn, cond] at hneg ⊢ <;>
        linarith
    obtain ⟨u, hu, hu0⟩ := hI.Icc_subset ⟨r, hr, rfl⟩ ⟨arcBase b, hx', hbase⟩
      (show (0 : ℝ) ∈ Icc (sgn b * ((r.1 : ℂ)).re) 1 from ⟨by linarith, by norm_num⟩)
    have hfar := far u hu
    simp only at hu0
    have hre0 : ((u.1 : ℂ)).re = 0 := by
      cases b <;> simp only [sgn, cond] at hu0 <;> linarith
    rw [hre0, abs_zero] at hfar
    norm_num at hfar
  · exact (isPreconnected_arc b).subset_connectedComponentIn (arcBase_mem b) (arc_subset b)

/-- Off the edges, the connected component of a point of an arc is that arc. -/
theorem connectedComponentIn_offEdges_of_mem_arc {b : Bool} {p : Ann} (hp : p ∈ arc b) :
    connectedComponentIn offEdges p = arc b := by
  rw [← connectedComponentIn_arcBase b] at hp
  rw [← connectedComponentIn_eq hp, connectedComponentIn_arcBase]

/-- The inner circle is a connected component of the boundary of the annulus without the edges of
`annulus`. -/
theorem innerCircle_isComponent :
    ∃ x ∈ annModel.boundary Ann \ ⋃ a, range (annulus.edge a),
      innerCircle = connectedComponentIn (annModel.boundary Ann \ ⋃ a, range (annulus.edge a)) x := by
  rw [iUnion_range_edge_annulus]
  exact ⟨innerBase, innerCircle_subset rfl,
    (connectedComponentIn_offEdges_of_mem_innerCircle rfl).symm⟩

/-- Each of the two arcs is a connected component of the boundary of the annulus without the edges
of `annulus`. -/
theorem arc_isComponent (b : Bool) :
    ∃ x ∈ annModel.boundary Ann \ ⋃ a, range (annulus.edge a),
      arc b = connectedComponentIn (annModel.boundary Ann \ ⋃ a, range (annulus.edge a)) x := by
  rw [iUnion_range_edge_annulus]
  exact ⟨arcBase b, arc_subset b (arcBase_mem b), (connectedComponentIn_arcBase b).symm⟩

/-- The two arcs are different sets. -/
theorem arc_true_ne_arc_false : arc true ≠ arc false := by
  intro h
  have hm := arcBase_mem true
  rw [h] at hm
  have := hm.2
  rw [arcBase_re] at this
  norm_num [sgn] at this

/-- The inner circle is neither of the two arcs. -/
theorem innerCircle_ne_arc (b : Bool) : innerCircle ≠ arc b := by
  intro h
  have hm : innerBase ∈ arc b := h ▸ (rfl : innerBase.2 = 0)
  have := congrArg Subtype.val hm.1
  simp [innerBase] at this

/-- The open unit interval is not compact. -/
theorem not_compactSpace_Ioo : ¬CompactSpace (Ioo (0 : ℝ) 1) := by
  intro h
  have hc : IsCompact (Ioo (0 : ℝ) 1) := isCompact_iff_compactSpace.mpr h
  have h' := hc.isClosed.closure_eq
  rw [closure_Ioo (by norm_num)] at h'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [h'] at h0
  exact lt_irrefl _ h0.1

/-- No compact space is homeomorphic to the open unit interval. -/
theorem not_nonempty_homeomorph_Ioo {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    ¬Nonempty (X ≃ₜ Ioo (0 : ℝ) 1) := fun ⟨e⟩ => not_compactSpace_Ioo e.compactSpace

/-- The arcs are not compact. -/
theorem not_compactSpace_arc (b : Bool) : ¬CompactSpace (arc b) := fun _ =>
  not_compactSpace_Ioo (arcHomeo b).compactSpace

/-- The annulus is connected: the connected component of each of its points is the whole annulus. -/
theorem connectedComponent_eq_univ (p : Ann) : connectedComponent p = univ := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact PreconnectedSpace.connectedComponent_eq_univ p

end AnnulusPunctures
