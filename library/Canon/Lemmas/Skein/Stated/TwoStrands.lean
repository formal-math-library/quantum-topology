import Canon.Skein.Stated.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Two vertical strands in the square

A small model for tests of notions on `∂S`-tangles. The surface is the square `[-1,1]²`, with its
bottom and top sides as boundary edges. The tangle consists of two vertical strands: the strand
`false` over `x = -1/2` at height `-1/2` and the strand `true` over `x = 1/2` at height `1/2`.
Each of the two edges then carries two ends, at different heights, and ends on different edges
may also have different heights.
-/

namespace ArcMarkedSurface.TwoStrands

open Set unitInterval
open scoped Manifold

noncomputable section

/-- The square `[-1,1]²`. -/
abbrev Sq : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

/-- The model with corners of the square. -/
abbrev sqModel := (𝓡∂ 1).prod (𝓡∂ 1)

/-- The midpoint of the unit interval. -/
def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The boundary points of `[-1,1]` are `-1` and `1`. -/
theorem mem_boundary_Icc_iff (p : Icc (-1 : ℝ) 1) :
    p ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) ↔ (p : ℝ) = -1 ∨ (p : ℝ) = 1 := by
  rw [boundary_Icc, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- The interior points of `[-1,1]` are those strictly between `-1` and `1`. -/
theorem mem_interior_Icc_iff (p : Icc (-1 : ℝ) 1) :
    p ∈ (𝓡∂ 1).interior (Icc (-1 : ℝ) 1) ↔ -1 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_Icc_iff, not_or]
  exact ⟨fun h => ⟨lt_of_le_of_ne p.2.1 (Ne.symm h.1), lt_of_le_of_ne p.2.2 h.2⟩,
    fun h => ⟨h.1.ne', h.2.ne⟩⟩

/-- The side `y = -1` (for `false`) or `y = 1` (for `true`) of the square, run along
`x = 2t - 1`. -/
def side (b : Bool) : C(I, Sq) :=
  ⟨fun t => (⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩,
    ⟨cond b 1 (-1), by cases b <;> norm_num, by cases b <;> norm_num⟩),
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

/-- The square with its bottom and top sides as boundary edges. -/
def square : ArcMarkedSurface sqModel Sq where
  Edge := Bool
  edge := side
  injective := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    have h1 : 2 * (t : ℝ) - 1 = 2 * t' - 1 := congrArg (fun p : Sq => (p.1 : ℝ)) h
    have h2 : cond b (1 : ℝ) (-1) = cond b' 1 (-1) := congrArg (fun p : Sq => (p.2 : ℝ)) h
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> first | rfl | (exfalso; norm_num at h2)
    obtain rfl : t = t' := Subtype.ext (by linarith)
    rfl
  edge_mem b t := by
    rw [ModelWithCorners.boundary_prod]
    refine Or.inl ⟨mem_univ _, (mem_boundary_Icc_iff _).2 ?_⟩
    change cond b (1 : ℝ) (-1) = -1 ∨ cond b (1 : ℝ) (-1) = 1
    cases b <;> simp
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The centre `-1/2` or `1/2` of the strand `a`: its abscissa and its height. -/
def centre (a : Bool) : ℝ := cond a (1 / 2) (-1 / 2)

/-- The abscissa of the point `(s, t, u)` of the strand `a`. -/
def strandX (a : Bool) (p : I × I × I) : ℝ := centre a + ((p.2.2 : ℝ) - 1 / 2) / 4

/-- The ordinate of the point `(s, t, u)` of a strand. -/
def strandY (p : I × I × I) : ℝ := 2 * (p.2.1 : ℝ) - 1

/-- The height of the point `(s, t, u)` of the strand `a`. -/
def strandZ (a : Bool) (p : I × I × I) : ℝ := centre a + ((p.1 : ℝ) - 1 / 2) / 4

theorem strandX_mem (a : Bool) (p : I × I × I) : -1 < strandX a p ∧ strandX a p < 1 := by
  have := unitInterval.nonneg p.2.2; have := unitInterval.le_one p.2.2
  cases a <;> simp only [strandX, centre, cond_false, cond_true] <;> constructor <;> linarith

theorem strandY_mem (p : I × I × I) : -1 ≤ strandY p ∧ strandY p ≤ 1 := by
  have := unitInterval.nonneg p.2.1; have := unitInterval.le_one p.2.1
  simp only [strandY]; constructor <;> linarith

theorem strandZ_mem (a : Bool) (p : I × I × I) : -1 < strandZ a p ∧ strandZ a p < 1 := by
  have := unitInterval.nonneg p.1; have := unitInterval.le_one p.1
  cases a <;> simp only [strandZ, centre, cond_false, cond_true] <;> constructor <;> linarith

/-- The thickened strand `a`. -/
def strand (a : Bool) : C(I × I × I, Sq × Icc (-1 : ℝ) 1) where
  toFun p := ((⟨strandX a p, (strandX_mem a p).1.le, (strandX_mem a p).2.le⟩,
    ⟨strandY p, strandY_mem p⟩),
    ⟨strandZ a p, (strandZ_mem a p).1.le, (strandZ_mem a p).2.le⟩)
  continuous_toFun := by
    refine ((Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)).prodMk
      (Continuous.subtype_mk ?_ _)
    · unfold strandX; fun_prop
    · unfold strandY; fun_prop
    · unfold strandZ; fun_prop

theorem strand_injective : Function.Injective fun p : Bool × (I × I × I) => strand p.1 p.2 := by
  rintro ⟨a, s, t, u⟩ ⟨a', s', t', u'⟩ h
  have hx : strandX a (s, t, u) = strandX a' (s', t', u') :=
    congrArg (fun q : Sq × Icc (-1 : ℝ) 1 => (q.1.1 : ℝ)) h
  have hy : strandY (s, t, u) = strandY (s', t', u') :=
    congrArg (fun q : Sq × Icc (-1 : ℝ) 1 => (q.1.2 : ℝ)) h
  have hz : strandZ a (s, t, u) = strandZ a' (s', t', u') :=
    congrArg (fun q : Sq × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) h
  have := unitInterval.nonneg u; have := unitInterval.le_one u
  have := unitInterval.nonneg u'; have := unitInterval.le_one u'
  obtain rfl : a = a' := by
    cases a <;> cases a' <;> simp only [strandX, centre, cond_false, cond_true] at hx <;>
      first | rfl | (exfalso; linarith)
  simp only [strandX, strandY, strandZ] at hx hy hz
  obtain rfl : u = u' := Subtype.ext (by linarith)
  obtain rfl : t = t' := Subtype.ext (by linarith)
  obtain rfl : s = s' := Subtype.ext (by linarith)
  rfl

theorem strand_mem (a : Bool) (y : I × I × I) (h0 : 0 < y.2.1) (h1 : y.2.1 < 1) :
    strand a y ∈ (sqModel.prod (𝓡∂ 1)).interior (Sq × Icc (-1 : ℝ) 1) := by
  have h0' : (0 : ℝ) < y.2.1 := h0
  have h1' : (y.2.1 : ℝ) < 1 := h1
  rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
    mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff]
  refine ⟨⟨strandX_mem a y, ?_⟩, strandZ_mem a y⟩
  change -1 < strandY y ∧ strandY y < 1
  unfold strandY
  constructor <;> linarith

/-- The parameter, on either side, of the point below and above the strand `a`. -/
def endParam (a : Bool) : I :=
  ⟨cond a (3 / 4) (1 / 4), by cases a <;> norm_num, by cases a <;> norm_num⟩

/-- The end `e` of the strand `a` lies on the side `e`. -/
theorem strand_end (a e : Bool) (s : I) :
    (strand a (s, cond e 1 0, mid)).1 = side e (endParam a) := by
  apply Prod.ext <;> apply Subtype.ext
  · change strandX a _ = 2 * (endParam a : ℝ) - 1
    cases a <;> norm_num [strandX, centre, mid, endParam]
  · change strandY _ = cond e 1 (-1)
    cases e <;> norm_num [strandY]

/-- An end of a strand lies on one side only. -/
theorem eq_of_side_eq_strand_end {a e b : Bool} {t : I}
    (h : side b t = (strand a (mid, cond e 1 0, mid)).1) : b = e := by
  have h2 : cond b (1 : ℝ) (-1) = cond e 1 (-1) :=
    congrArg (fun q : Sq => (q.2 : ℝ)) (h.trans (strand_end a e mid))
  cases b <;> cases e <;> first | rfl | (exfalso; norm_num at h2)

/-- Two vertical strands in the square, the strand `true` to the right of and above the strand
`false`. -/
def twoStrands : square.Tangle where
  link := FramedLink.empty _
  κ := Bool
  arc := strand
  injective := strand_injective
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem := strand_mem
  end_mem a e s := by
    refine ⟨⟨e, endParam a, (strand_end a e s).symm⟩, ?_⟩
    rw [abs_lt]
    exact strandZ_mem a _
  end_vertical _ _ _ := rfl
  end_up a e := by
    intro s₁ s₂ h
    have h' : (s₁ : ℝ) < s₂ := h
    change strandZ a _ < strandZ a _
    simp only [strandZ]
    linarith
  heights_ne a e a' e' b hne h h' := by
    change Bool at b
    obtain ⟨t, ht⟩ := h
    obtain ⟨t', ht'⟩ := h'
    have he : e = e' := (eq_of_side_eq_strand_end ht).symm.trans (eq_of_side_eq_strand_end ht')
    subst he
    have ha : a ≠ a' := fun h => hne (by rw [h])
    intro s s' hz
    have hz' : strandZ a (FramedLink.band s, cond e 1 0, mid) =
        strandZ a' (FramedLink.band s', cond e 1 0, mid) :=
      congrArg (fun q : Icc (-1 : ℝ) 1 => (q : ℝ)) hz
    have hb : ((FramedLink.band s : I) : ℝ) = (1 + 2 * (s : ℝ)) / 4 := rfl
    have hb' : ((FramedLink.band s' : I) : ℝ) = (1 + 2 * (s' : ℝ)) / 4 := rfl
    simp only [strandZ, hb, hb'] at hz'
    have := unitInterval.nonneg s; have := unitInterval.le_one s
    have := unitInterval.nonneg s'; have := unitInterval.le_one s'
    cases a <;> cases a' <;> simp only [centre, cond_false, cond_true] at hz' <;>
      first | exact ha rfl | linarith

/-- The end `e` of the strand `a` projects to a point of the side `e`. -/
theorem end_fst (a e : Bool) :
    (twoStrands.arc a (mid, cond e 1 0, mid)).1 = square.edge e (endParam a) :=
  strand_end a e mid

/-- The end `e` of the strand `a` has height `-1/2` (strand `false`) or `1/2` (strand `true`). -/
theorem end_height (a e : Bool) :
    ((twoStrands.arc a (mid, cond e 1 0, mid)).2 : ℝ) = centre a := by
  change centre a + ((mid : ℝ) - 1 / 2) / 4 = centre a
  norm_num [mid]

end

end ArcMarkedSurface.TwoStrands
