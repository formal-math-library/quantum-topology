import Canon.Lemmas.Skein.Stated.TwoStrands

/-!
# One vertical strand in the square

Single-arc tangles in the square `[-1,1]²` of `Canon.Lemmas.Skein.Stated.TwoStrands`, for tests
of notions on arcs. The strand runs over `x = 0` from the bottom side to the top side. Two flags
deform it: with `tilt` its height rises along the strand instead of being constant, and with
`twist` its framing band turns away from the vertical in the middle of the strand (it stays
vertical at both ends).
-/

namespace ArcMarkedSurface.TwoStrands

open Set unitInterval
open scoped Manifold

noncomputable section

/-- The abscissa of the point `(s, t, u)` of the single strand. -/
def soloX (twist : Bool) (p : I × I × I) : ℝ :=
  ((p.2.2 : ℝ) - 1 / 2) / 4 + cond twist (((p.1 : ℝ) - 1 / 2) * (p.2.1 * (1 - p.2.1)) / 2) 0

/-- The height of the point `(s, t, u)` of the single strand. -/
def soloZ (tilt : Bool) (p : I × I × I) : ℝ :=
  cond tilt (((p.2.1 : ℝ) - 1 / 2) / 4) 0 + ((p.1 : ℝ) - 1 / 2) / 4

/-- The abscissa `soloX twist p` lies strictly between `-1` and `1`. -/
theorem soloX_mem (twist : Bool) (p : I × I × I) : -1 < soloX twist p ∧ soloX twist p < 1 := by
  have h1 := unitInterval.nonneg p.2.2; have h2 := unitInterval.le_one p.2.2
  have h3 := unitInterval.nonneg p.1; have h4 := unitInterval.le_one p.1
  have h5 := unitInterval.nonneg p.2.1; have h6 := unitInterval.le_one p.2.1
  have h7 : 0 ≤ (p.2.1 : ℝ) * (1 - p.2.1) := mul_nonneg h5 (by linarith)
  have h8 : (p.2.1 : ℝ) * (1 - p.2.1) ≤ 1 := by nlinarith
  cases twist <;> simp only [soloX, cond_false, cond_true] <;> constructor <;> nlinarith

/-- The height `soloZ tilt p` lies strictly between `-1` and `1`. -/
theorem soloZ_mem (tilt : Bool) (p : I × I × I) : -1 < soloZ tilt p ∧ soloZ tilt p < 1 := by
  have := unitInterval.nonneg p.1; have := unitInterval.le_one p.1
  have := unitInterval.nonneg p.2.1; have := unitInterval.le_one p.2.1
  cases tilt <;> simp only [soloZ, cond_false, cond_true] <;> constructor <;> linarith

/-- The thickened single strand. -/
def solo (tilt twist : Bool) : C(I × I × I, Sq × Icc (-1 : ℝ) 1) where
  toFun p := ((⟨soloX twist p, (soloX_mem twist p).1.le, (soloX_mem twist p).2.le⟩,
    ⟨strandY p, strandY_mem p⟩),
    ⟨soloZ tilt p, (soloZ_mem tilt p).1.le, (soloZ_mem tilt p).2.le⟩)
  continuous_toFun := by
    refine ((Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)).prodMk
      (Continuous.subtype_mk ?_ _)
    · unfold soloX
      cases twist <;> simp only [cond_false, cond_true] <;> fun_prop
    · unfold strandY; fun_prop
    · unfold soloZ
      cases tilt <;> simp only [cond_false, cond_true] <;> fun_prop

/-- The thickened single strand `solo tilt twist` is injective. -/
theorem solo_injective (tilt twist : Bool) :
    Function.Injective fun p : Unit × (I × I × I) => solo tilt twist p.2 := by
  rintro ⟨⟨⟩, s, t, u⟩ ⟨⟨⟩, s', t', u'⟩ h
  have hx : soloX twist (s, t, u) = soloX twist (s', t', u') :=
    congrArg (fun q : Sq × Icc (-1 : ℝ) 1 => (q.1.1 : ℝ)) h
  have hy : strandY (s, t, u) = strandY (s', t', u') :=
    congrArg (fun q : Sq × Icc (-1 : ℝ) 1 => (q.1.2 : ℝ)) h
  have hz : soloZ tilt (s, t, u) = soloZ tilt (s', t', u') :=
    congrArg (fun q : Sq × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) h
  simp only [strandY] at hy
  obtain rfl : t = t' := Subtype.ext (by linarith)
  simp only [soloZ] at hz
  obtain rfl : s = s' := Subtype.ext (by linarith)
  simp only [soloX] at hx
  obtain rfl : u = u' := Subtype.ext (by linarith)
  rfl

/-- For `y` with `0 < y.2.1 < 1`, the point `solo tilt twist y` lies in the interior of the manifold
with corners `Sq × Icc (-1) 1`. -/
theorem solo_mem (tilt twist : Bool) (y : I × I × I) (h0 : 0 < y.2.1) (h1 : y.2.1 < 1) :
    solo tilt twist y ∈ (sqModel.prod (𝓡∂ 1)).interior (Sq × Icc (-1 : ℝ) 1) := by
  have h0' : (0 : ℝ) < y.2.1 := h0
  have h1' : (y.2.1 : ℝ) < 1 := h1
  rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
    mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff]
  refine ⟨⟨soloX_mem twist y, ?_⟩, soloZ_mem tilt y⟩
  change -1 < strandY y ∧ strandY y < 1
  unfold strandY
  constructor <;> linarith

/-- The end `e` of the single strand lies at the middle of the side `e`, for every point of the
band: the framing is vertical at the ends. -/
theorem solo_end (tilt twist e : Bool) (s : I) :
    (solo tilt twist (s, cond e 1 0, mid)).1 = side e mid := by
  apply Prod.ext <;> apply Subtype.ext
  · change soloX twist _ = 2 * (mid : ℝ) - 1
    cases twist <;> cases e <;> norm_num [soloX, mid]
  · change strandY _ = cond e 1 (-1)
    cases e <;> norm_num [strandY]

/-- An end of the single strand lies on one side only. -/
theorem eq_of_side_eq_solo_end {tilt twist e b : Bool} {t : I}
    (h : side b t = (solo tilt twist (mid, cond e 1 0, mid)).1) : b = e := by
  have h2 : cond b (1 : ℝ) (-1) = cond e 1 (-1) :=
    congrArg (fun q : Sq => (q.2 : ℝ)) (h.trans (solo_end tilt twist e mid))
  cases b <;> cases e <;> first | rfl | (exfalso; norm_num at h2)

/-- The tangle with one strand, from the bottom side to the top side of the square. -/
def oneStrand (tilt twist : Bool) : square.Tangle where
  link := FramedLink.empty _
  κ := Unit
  arc _ := solo tilt twist
  injective := solo_injective tilt twist
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem _ := solo_mem tilt twist
  end_mem _ e s := by
    refine ⟨⟨e, mid, (solo_end tilt twist e s).symm⟩, ?_⟩
    rw [abs_lt]
    exact soloZ_mem tilt _
  end_vertical _ e s := (solo_end tilt twist e s).trans (solo_end tilt twist e mid).symm
  end_up _ e := by
    intro s₁ s₂ h
    have h' : (s₁ : ℝ) < s₂ := h
    change soloZ tilt _ < soloZ tilt _
    simp only [soloZ]
    linarith
  heights_ne a e a' e' b hne h h' := by
    change Bool at b
    obtain ⟨t, ht⟩ := h
    obtain ⟨t', ht'⟩ := h'
    have he : e = e' := (eq_of_side_eq_solo_end ht).symm.trans (eq_of_side_eq_solo_end ht')
    exact absurd (by rw [he]) hne

/-- The strand starts on the bottom side. -/
theorem oneStrand_start (tilt twist : Bool) :
    ((oneStrand tilt twist).arc () (mid, 0, mid)).1 = square.edge false mid :=
  solo_end tilt twist false mid

/-- The strand ends on the top side. -/
theorem oneStrand_finish (tilt twist : Bool) :
    ((oneStrand tilt twist).arc () (mid, 1, mid)).1 = square.edge true mid :=
  solo_end tilt twist true mid

/-- The height of the core of the strand: constant without `tilt`, rising with it. -/
theorem oneStrand_height (tilt twist : Bool) (t : I) :
    (((oneStrand tilt twist).arc () (mid, t, mid)).2 : ℝ) =
      cond tilt (((t : ℝ) - 1 / 2) / 4) 0 := by
  change soloZ tilt (mid, t, mid) = _
  simp [soloZ, mid]

/-- The abscissa of the band of the strand above the point `t` of its core. -/
theorem oneStrand_band_fst (tilt twist : Bool) (s t : I) :
    (((oneStrand tilt twist).arc () (s, t, mid)).1.1 : ℝ) =
      cond twist (((s : ℝ) - 1 / 2) * (t * (1 - t)) / 2) 0 := by
  change soloX twist (s, t, mid) = _
  simp [soloX, mid]

/-- The segment `x = 0` of the square, from the bottom side to the top side. -/
def soloCore : C(I, Sq) :=
  ⟨fun t => (⟨0, by norm_num, by norm_num⟩,
    ⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩),
    continuous_const.prodMk
      (Continuous.subtype_mk (by fun_prop : Continuous fun t : I => 2 * (t : ℝ) - 1) _)⟩

/-- The segment `soloCore` is injective. -/
theorem soloCore_injective : Function.Injective soloCore := by
  intro t t' h
  have h1 : 2 * (t : ℝ) - 1 = 2 * t' - 1 := congrArg (fun q : Sq => (q.2 : ℝ)) h
  exact Subtype.ext (by linarith)

/-- Without `twist` the whole band of the strand lies over the segment `x = 0`. -/
theorem oneStrand_core (tilt : Bool) (s t : I) :
    ((oneStrand tilt false).arc () (s, t, mid)).1 = soloCore t := by
  apply Prod.ext <;> apply Subtype.ext
  · change soloX false (s, t, mid) = 0
    simp [soloX, mid]
  · rfl

/-- The core of the strand lies over the segment `x = 0`, whatever the framing. -/
theorem oneStrand_core_mid (tilt twist : Bool) (t : I) :
    ((oneStrand tilt twist).arc () (mid, t, mid)).1 = soloCore t := by
  apply Prod.ext <;> apply Subtype.ext
  · change soloX twist (mid, t, mid) = 0
    cases twist <;> simp [soloX, mid]
  · rfl

end

end ArcMarkedSurface.TwoStrands
