import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The boundary of the standard triangle is a circle

* `Complex.cornerTriangle`: the closed triangle of the complex plane with corners `0`, `1`
  and `i`; it is closed, convex and bounded, and a point of it lies on its frontier exactly when
  it lies on one of the three sides (`Complex.mem_frontier_cornerTriangle_iff`).
* `Complex.nonempty_homeomorph_stdSimplex_boundary_circle`: the set of the points of the standard
  simplex of `ℝ^3` with a vanishing coordinate is homeomorphic to the unit circle, through the
  frontier of this triangle and the rescaling of a convex body onto the unit disc.
-/

open Set Metric

namespace Complex

/-- The closed triangle of the complex plane with corners `0`, `1` and `i`. -/
def cornerTriangle : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The triangle `cornerTriangle` is closed. -/
theorem isClosed_cornerTriangle : IsClosed cornerTriangle :=
  (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le (continuous_re.add continuous_im) continuous_const))

/-- The triangle `cornerTriangle` is convex. -/
theorem convex_cornerTriangle : Convex ℝ cornerTriangle := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero] <;> nlinarith

/-- The triangle `cornerTriangle` is bounded. -/
theorem isBounded_cornerTriangle : Bornology.IsBounded cornerTriangle := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
  rintro z ⟨h0, h1, h2⟩
  rw [mem_closedBall_zero_iff]
  refine (norm_le_abs_re_add_abs_im z).trans ?_
  rwa [abs_of_nonneg h0, abs_of_nonneg h1]

/-- The points for which the three inequalities are strict are interior points. -/
theorem mem_interior_cornerTriangle {z : ℂ} (h0 : 0 < z.re) (h1 : 0 < z.im)
    (h2 : z.re + z.im < 1) : z ∈ interior cornerTriangle := by
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt (continuous_re.add continuous_im) continuous_const))
  exact interior_maximal (show {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} ⊆ cornerTriangle
    from fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) hopen ⟨h0, h1, h2⟩

/-- A point lies on the frontier of the triangle exactly when it lies on one of its sides. -/
theorem mem_frontier_cornerTriangle_iff {z : ℂ} :
    z ∈ frontier cornerTriangle ↔
      z ∈ cornerTriangle ∧ (z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 1) := by
  rw [frontier, isClosed_cornerTriangle.closure_eq, Set.mem_sdiff]
  refine and_congr_right fun hz => ?_
  obtain ⟨h0, h1, h2⟩ := hz
  constructor
  · intro hint
    by_contra hc
    simp only [not_or] at hc
    exact hint (mem_interior_cornerTriangle (lt_of_le_of_ne h0 (Ne.symm hc.1))
      (lt_of_le_of_ne h1 (Ne.symm hc.2.1)) (lt_of_le_of_ne h2 hc.2.2))
  · intro h hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rcases h with h | h | h
    · have hq : z - ((ε / 2 : ℝ) : ℂ) ∈ ball z ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
        linarith
      have := (hball hq).1
      simp only [sub_re, ofReal_re] at this
      linarith
    · have hq : z - ((ε / 2 : ℝ) : ℂ) * I ∈ ball z ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one, hn]
        linarith
      have := (hball hq).2.1
      simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero] at this
      linarith
    · have hq : z + ((ε / 2 : ℝ) : ℂ) ∈ ball z ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        linarith
      have := (hball hq).2.2
      simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at this
      linarith

/-- The set of the points of the standard simplex of `ℝ^3` with a vanishing coordinate, the
boundary of a triangle, is homeomorphic to the unit circle: the first two coordinates carry it
onto the frontier of the triangle with corners `0`, `1` and `i`, and the rescaling of a bounded
convex set with interior points onto the unit disc carries that frontier onto the circle. -/
theorem nonempty_homeomorph_stdSimplex_boundary_circle :
    Nonempty ({x : Fin 3 → ℝ | x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ k, x k = 0} ≃ₜ Circle) := by
  obtain ⟨g, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_cornerTriangle ⟨(1 / 4 : ℝ) + (1 / 4 : ℝ) * I, mem_interior_cornerTriangle
      (by norm_num) (by norm_num) (by norm_num)⟩ isBounded_cornerTriangle
  have hto : ∀ x : {x : Fin 3 → ℝ | x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ k, x k = 0},
      ((x : Fin 3 → ℝ) 0 : ℂ) + ((x : Fin 3 → ℝ) 1 : ℂ) * I ∈ frontier cornerTriangle := by
    rintro ⟨x, ⟨hx0, hx1⟩, k, hk⟩
    rw [Fin.sum_univ_three] at hx1
    have h2 := hx0 2
    rw [mem_frontier_cornerTriangle_iff]
    refine ⟨⟨by simpa using hx0 0, by simpa using hx0 1, by simp; linarith⟩, ?_⟩
    fin_cases k
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (Or.inl (by simpa using hk))
    · refine Or.inr (Or.inr ?_)
      have hk' : x 2 = 0 := hk
      simp
      linarith
  have hinv : ∀ z : frontier cornerTriangle,
      ![(z : ℂ).re, (z : ℂ).im, 1 - (z : ℂ).re - (z : ℂ).im] ∈
        {x : Fin 3 → ℝ | x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ k, x k = 0} := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨h0, h1, h2⟩, h⟩ := mem_frontier_cornerTriangle_iff.1 hz
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
      · show 0 ≤ 1 - z.re - z.im
        linarith
    · rw [Fin.sum_univ_three]
      show z.re + z.im + (1 - z.re - z.im) = 1
      ring
    · rcases h with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, show 1 - z.re - z.im = 0 by linarith⟩
  let e : {x : Fin 3 → ℝ | x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ k, x k = 0} ≃ₜ
      frontier cornerTriangle :=
    { toFun := fun x => ⟨_, hto x⟩
      invFun := fun z => ⟨_, hinv z⟩
      left_inv := by
        rintro ⟨x, ⟨hx0, hx1⟩, hk⟩
        rw [Fin.sum_univ_three] at hx1
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        · simp
        · simp
        · show 1 - ((x 0 : ℂ) + (x 1 : ℂ) * I).re - ((x 0 : ℂ) + (x 1 : ℂ) * I).im = x 2
          simp
          linarith
      right_inv := by
        rintro ⟨z, hz⟩
        refine Subtype.ext ?_
        apply Complex.ext <;> simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)).add
          ((continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)).mul
            continuous_const)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_re.comp continuous_subtype_val
        · exact continuous_im.comp continuous_subtype_val
        · exact (continuous_const.sub (continuous_re.comp continuous_subtype_val)).sub
            (continuous_im.comp continuous_subtype_val) }
  exact ⟨(e.trans ((g.image (frontier cornerTriangle)).trans (Homeomorph.setCongr hfr))).trans
    ((Homeomorph.refl ℂ).subtype (p := fun z => z ∈ sphere (0 : ℂ) 1)
      (q := fun z => z ∈ Submonoid.unitSphere ℂ) fun z => by simp [Submonoid.unitSphere])⟩

end Complex
