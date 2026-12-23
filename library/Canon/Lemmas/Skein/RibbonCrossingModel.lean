/-
The Gauss linking integral of the closed-up edges of the standard crossing of two ribbons.
-/
import Canon.Lemmas.Skein.RibbonPieces

/-!
# The model of the crossing of two ribbons

The two ribbons of the standard crossing of ribbons, laid flat at their ends
(`Skein.flatCrossingPiece`), have upper edges and lower edges.  Close up the two upper edges by
cone arcs upwards and the two lower edges by cone arcs downwards.  The projections of the two
closed curves to the plane meet, with the first curve below the second, only over the origin,
where the upper edge of the lower ribbon passes under the lower edge of the upper ribbon.  So for
a map `Φ` which is injective on the cube, with Jacobian determinant of constant sign `ε`, the
Gauss linking integral of the images of the two closed curves is `4π` times the sign of `ε`
(`Skein.gaussLinking_closure_flatCrossing`).
-/

open Set

open scoped ContDiff Topology

noncomputable section

namespace Skein

open GaussLinking

/-! ### The points of the two closed curves -/

/-- The points of the closed curve through the upper edges: on the upper edge of the upper
ribbon, on the upper edge of the lower ribbon, or on a cone arc: at a height `≥ 0`, and at the
height `2` or over one of the four end points `(±3, 1/4)`, `(1/4, ±3)`. -/
theorem flatCrossingEdge_one_chain_cases (s : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : chain (closure (flatCrossingEdge 1) 1) s = p) :
    (p.2.1 = 1 / 4 * twistSin p.1 ∧ p.2.2 = heightSquash (hill p.1 + 1 / 4 * twistCos p.1)) ∨
      (p.1 = 1 / 4 * twistSin p.2.1 ∧ p.2.2 = heightSquash (-hill p.2.1 + 1 / 4 * twistCos p.2.1)) ∨
      (0 ≤ p.2.2 ∧ (p.2.2 = 2 ∨ (p.2.1 = 1 / 4 ∧ (p.1 = 3 ∨ p.1 = -3)) ∨
        (p.1 = 1 / 4 ∧ (p.2.1 = 3 ∨ p.2.1 = -3)))) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h9 : ∀ e : ℝ, e = 0 ∨ e = 1 → 9 / 2 ≤ (-3 + 6 * e) * (-3 + 6 * e) := by
    rintro e (rfl | rfl) <;> norm_num
  subst hp
  rcases crossingModel_chain_cases (flatCrossingEdge 1) 1 s with
    ⟨r, v, -, h⟩ | ⟨r, e, he, z, hz, h⟩ | h
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, flatCrossingEdge_zero h1]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h, flatCrossingEdge_one h1]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, flatCrossingEdge_zero h1]
      refine ⟨by show 0 ≤ 1 * z; linarith [hz.1], Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · show 1 / 4 * twistSin (-3 + 6 * e) = 1 / 4
        rw [twistSin_eq_one (h9 e he), mul_one]
      · show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
        rcases he with rfl | rfl <;> norm_num
    · rw [h, flatCrossingEdge_one h1]
      refine ⟨by show 0 ≤ 1 * z; linarith [hz.1], Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · show 1 / 4 * twistSin (-3 + 6 * e) = 1 / 4
        rw [twistSin_eq_one (h9 e he), mul_one]
      · show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
        rcases he with rfl | rfl <;> norm_num
  · exact Or.inr (Or.inr ⟨by rw [h]; norm_num, Or.inl (by rw [h]; norm_num)⟩)

/-- The points of the closed curve through the lower edges: on the lower edge of the upper
ribbon, on the lower edge of the lower ribbon, or on a cone arc: at a height `≤ 0`, and at the
height `-2` or under one of the four end points `(±3, -1/4)`, `(-1/4, ±3)`. -/
theorem flatCrossingEdge_neg_one_chain_cases (t : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : chain (closure (flatCrossingEdge (-1)) (-1)) t = p) :
    (p.2.1 = -1 / 4 * twistSin p.1 ∧ p.2.2 = heightSquash (hill p.1 + -1 / 4 * twistCos p.1)) ∨
      (p.1 = -1 / 4 * twistSin p.2.1 ∧
        p.2.2 = heightSquash (-hill p.2.1 + -1 / 4 * twistCos p.2.1)) ∨
      (p.2.2 ≤ 0 ∧ (p.2.2 = -2 ∨ (p.2.1 = -1 / 4 ∧ (p.1 = 3 ∨ p.1 = -3)) ∨
        (p.1 = -1 / 4 ∧ (p.2.1 = 3 ∨ p.2.1 = -3)))) := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h9 : ∀ e : ℝ, e = 0 ∨ e = 1 → 9 / 2 ≤ (-3 + 6 * e) * (-3 + 6 * e) := by
    rintro e (rfl | rfl) <;> norm_num
  subst hp
  rcases crossingModel_chain_cases (flatCrossingEdge (-1)) (-1) t with
    ⟨r, v, -, h⟩ | ⟨r, e, he, z, hz, h⟩ | h
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, flatCrossingEdge_zero h1]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h, flatCrossingEdge_one h1]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, flatCrossingEdge_zero h1]
      refine ⟨by show -1 * z ≤ 0; linarith [hz.1], Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · show -1 / 4 * twistSin (-3 + 6 * e) = -1 / 4
        rw [twistSin_eq_one (h9 e he), mul_one]
      · show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
        rcases he with rfl | rfl <;> norm_num
    · rw [h, flatCrossingEdge_one h1]
      refine ⟨by show -1 * z ≤ 0; linarith [hz.1], Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · show -1 / 4 * twistSin (-3 + 6 * e) = -1 / 4
        rw [twistSin_eq_one (h9 e he), mul_one]
      · show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
        rcases he with rfl | rfl <;> norm_num
  · exact Or.inr (Or.inr ⟨by rw [h]; norm_num, Or.inl (by rw [h]; norm_num)⟩)

/-! ### The crossing over the origin -/

/-- The upper edge of the lower ribbon passes through the point over the origin at the height
`heightSquash (-3/4)`, at the parameter `1/2`. -/
theorem flatCrossingEdge_one_one_half :
    flatCrossingEdge 1 1 (1 / 2) = (0, 0, heightSquash (-(3 / 4))) := by
  rw [flatCrossingEdge_one (by norm_num)]
  have e : (-3 + 6 * (1 / 2) : ℝ) = 0 := by norm_num
  rw [e, twistSin_eq_zero (by norm_num), twistCos_eq_one (by norm_num), hill_zero]
  norm_num

/-- The lower edge of the upper ribbon passes through the point over the origin at the height
`heightSquash (3/4)`, at the parameter `1/2`. -/
theorem flatCrossingEdge_neg_one_zero_half :
    flatCrossingEdge (-1) 0 (1 / 2) = (0, 0, heightSquash (3 / 4)) := by
  rw [flatCrossingEdge_zero (by norm_num)]
  have e : (-3 + 6 * (1 / 2) : ℝ) = 0 := by norm_num
  rw [e, twistSin_eq_zero (by norm_num), twistCos_eq_one (by norm_num), hill_zero]
  norm_num

/-- The six arcs of the closed curve through the upper edges pass through the point
`(0, 0, heightSquash (-3/4))` only once: the upper edge of the lower ribbon, at the parameter
`1/2`. -/
theorem flatCrossingEdge_one_closure_eq_unique (q : ZMod 6) (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1)
    (h : closure (flatCrossingEdge 1) 1 q v = (0, 0, heightSquash (-(3 / 4)))) :
    q = 3 ∧ v = 1 / 2 := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hz : ((0, 0, heightSquash (-(3 / 4))) : ℝ × ℝ × ℝ).2.2 ≠ 2 * 1 := by
    show heightSquash (-(3 / 4)) ≠ 2 * 1
    linarith [heightSquash_nonpos (show (-(3 / 4) : ℝ) ≤ 0 by norm_num)]
  have key : ∀ q : Fin 6,
      closure (flatCrossingEdge 1) 1 q v = (0, 0, heightSquash (-(3 / 4))) → q = 3 ∧ v = 1 / 2 := by
    intro q h
    fin_cases q
    · exfalso
      have h' : flatCrossingEdge 1 0 v = (0, 0, heightSquash (-(3 / 4))) := h
      rw [flatCrossingEdge_zero h1] at h'
      have h2 := strictMono_heightSquash.injective (Prod.mk.inj (Prod.mk.inj h').2).2
      linarith [hill_nonneg (-3 + 6 * v), twistCos_nonneg (-3 + 6 * v)]
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := flatCrossingEdge 1 0 1) (Or.inl ?_) hz v h
      rw [flatCrossingEdge_zero h1]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := flatCrossingEdge 1 1 0) (Or.inr ?_) hz (1 - v) h
      rw [flatCrossingEdge_one h1]
      norm_num
    · have h' : flatCrossingEdge 1 1 v = (0, 0, heightSquash (-(3 / 4))) := h
      rw [flatCrossingEdge_one h1] at h'
      have h2 : -3 + 6 * v = 0 := (Prod.mk.inj (Prod.mk.inj h').2).1
      exact ⟨rfl, by linarith⟩
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := flatCrossingEdge 1 1 1) (Or.inr ?_) hz v h
      rw [flatCrossingEdge_one h1]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := flatCrossingEdge 1 0 0) (Or.inl ?_) hz (1 - v) h
      rw [flatCrossingEdge_zero h1]
      norm_num
  exact key q h

/-- The six arcs of the closed curve through the lower edges pass through the point
`(0, 0, heightSquash (3/4))` only once: the lower edge of the upper ribbon, at the parameter
`1/2`. -/
theorem flatCrossingEdge_neg_one_closure_eq_unique (q : ZMod 6) (v : ℝ)
    (_ : v ∈ Icc (0 : ℝ) 1)
    (h : closure (flatCrossingEdge (-1)) (-1) q v = (0, 0, heightSquash (3 / 4))) :
    q = 0 ∧ v = 1 / 2 := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hz : ((0, 0, heightSquash (3 / 4)) : ℝ × ℝ × ℝ).2.2 ≠ 2 * -1 := by
    show heightSquash (3 / 4) ≠ 2 * -1
    linarith [heightSquash_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
  have key : ∀ q : Fin 6,
      closure (flatCrossingEdge (-1)) (-1) q v = (0, 0, heightSquash (3 / 4)) →
        q = 0 ∧ v = 1 / 2 := by
    intro q h
    fin_cases q
    · have h' : flatCrossingEdge (-1) 0 v = (0, 0, heightSquash (3 / 4)) := h
      rw [flatCrossingEdge_zero h1] at h'
      have h2 : -3 + 6 * v = 0 := (Prod.mk.inj h').1
      exact ⟨rfl, by linarith⟩
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := flatCrossingEdge (-1) 0 1) (Or.inl ?_) hz v h
      rw [flatCrossingEdge_zero h1]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := flatCrossingEdge (-1) 1 0) (Or.inr ?_) hz
        (1 - v) h
      rw [flatCrossingEdge_one h1]
      norm_num
    · exfalso
      have h' : flatCrossingEdge (-1) 1 v = (0, 0, heightSquash (3 / 4)) := h
      rw [flatCrossingEdge_one h1] at h'
      have h2 := strictMono_heightSquash.injective (Prod.mk.inj (Prod.mk.inj h').2).2
      linarith [hill_nonneg (-3 + 6 * v), twistCos_nonneg (-3 + 6 * v)]
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := flatCrossingEdge (-1) 1 1) (Or.inr ?_) hz v h
      rw [flatCrossingEdge_one h1]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := flatCrossingEdge (-1) 0 0) (Or.inl ?_) hz
        (1 - v) h
      rw [flatCrossingEdge_zero h1]
      norm_num
  exact key q h

/-- **Where the projections of the two closed curves meet.**  If a point `p` of the closed curve
through the upper edges and a point `p'` of the closed curve through the lower edges have the
same projection to the plane, then `p'` is below `p`, or they are the two points over the origin
where the upper edge of the lower ribbon passes under the lower edge of the upper ribbon. -/
theorem flatCrossing_projection_cases {p p' : ℝ × ℝ × ℝ}
    (hp : (p.2.1 = 1 / 4 * twistSin p.1 ∧ p.2.2 = heightSquash (hill p.1 + 1 / 4 * twistCos p.1)) ∨
      (p.1 = 1 / 4 * twistSin p.2.1 ∧ p.2.2 = heightSquash (-hill p.2.1 + 1 / 4 * twistCos p.2.1)) ∨
      (0 ≤ p.2.2 ∧ (p.2.2 = 2 ∨ (p.2.1 = 1 / 4 ∧ (p.1 = 3 ∨ p.1 = -3)) ∨
        (p.1 = 1 / 4 ∧ (p.2.1 = 3 ∨ p.2.1 = -3)))))
    (hp' : (p'.2.1 = -1 / 4 * twistSin p'.1 ∧
        p'.2.2 = heightSquash (hill p'.1 + -1 / 4 * twistCos p'.1)) ∨
      (p'.1 = -1 / 4 * twistSin p'.2.1 ∧
        p'.2.2 = heightSquash (-hill p'.2.1 + -1 / 4 * twistCos p'.2.1)) ∨
      (p'.2.2 ≤ 0 ∧ (p'.2.2 = -2 ∨ (p'.2.1 = -1 / 4 ∧ (p'.1 = 3 ∨ p'.1 = -3)) ∨
        (p'.1 = -1 / 4 ∧ (p'.2.1 = 3 ∨ p'.2.1 = -3)))))
    (h1 : p.1 = p'.1) (h2 : p.2.1 = p'.2.1) :
    p'.2.2 < p.2.2 ∨ (p = (0, 0, heightSquash (-(3 / 4))) ∧ p' = (0, 0, heightSquash (3 / 4))) := by
  have b1 := hill_nonneg p.1
  have b2 := hill_nonneg p.2.1
  have b2' := hill_le_one p.2.1
  have b3 := hill_nonneg p'.1
  have b3' := hill_le_one p'.1
  have b4 := hill_nonneg p'.2.1
  have s1 := twistSin_nonneg p.1
  have s2 := twistSin_nonneg p.2.1
  have s3 := twistSin_nonneg p'.1
  have s4 := twistSin_nonneg p'.2.1
  have s1' := twistSin_le_one p.1
  have s2' := twistSin_le_one p.2.1
  have s3' := twistSin_le_one p'.1
  have s4' := twistSin_le_one p'.2.1
  have c1 := twistCos_nonneg p.1
  have c2 := twistCos_nonneg p.2.1
  have c2' := twistCos_le_one p.2.1
  have c3 := twistCos_nonneg p'.1
  have c3' := twistCos_le_one p'.1
  have c4 := twistCos_nonneg p'.2.1
  have u1 := heightSquash_nonneg (show 0 ≤ hill p.1 + 1 / 4 * twistCos p.1 by positivity)
  have u2 := (abs_le.1 (abs_heightSquash_le_one (z := -hill p.2.1 + 1 / 4 * twistCos p.2.1)
    (abs_le.2 ⟨by linarith, by linarith⟩))).1
  have u3 := (abs_le.1 (abs_heightSquash_le_one (z := hill p'.1 + -1 / 4 * twistCos p'.1)
    (abs_le.2 ⟨by linarith, by linarith⟩))).2
  have u4 := heightSquash_nonpos (show -hill p'.2.1 + -1 / 4 * twistCos p'.2.1 ≤ 0 by linarith)
  rcases hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a0, a⟩ <;>
    rcases hp' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e0, e⟩
  · -- the two edges of the upper ribbon
    left
    have z1 : twistSin p.1 = 0 := by rw [← h1] at e1; linarith
    rw [a2, e2, ← h1, twistCos_eq_one_of_twistSin_eq_zero z1]
    exact strictMono_heightSquash (by linarith)
  · -- the upper edge of the upper ribbon and the lower edge of the lower ribbon
    left
    have z1 : twistSin p.1 = 0 := twistSin_eq_zero (by nlinarith)
    rw [a2, e2, twistCos_eq_one_of_twistSin_eq_zero z1]
    have u5 : heightSquash 0 < heightSquash (hill p.1 + 1 / 4 * 1) :=
      strictMono_heightSquash (by linarith)
    rw [heightSquash_zero] at u5
    linarith
  · clear b2 b2' b3 b3' b4 s2 s2' s3 s3' s4 s4' c2 c2' c3 c3' c4 u2 u3 u4
    rcases e with e | ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩ <;>
      first | (exfalso; linarith) | (left; linarith)
  · -- the crossing
    right
    have z1 : twistSin p.2.1 = 0 := twistSin_eq_zero (by nlinarith)
    have x0 : p.1 = 0 := by rw [a1, z1, mul_zero]
    have x0' : p'.1 = 0 := by rw [← h1, x0]
    have z2 : twistSin p'.1 = 0 := twistSin_eq_zero (by rw [x0']; norm_num)
    have y0' : p'.2.1 = 0 := by rw [e1, z2, mul_zero]
    have y0 : p.2.1 = 0 := by rw [h2, y0']
    refine ⟨Prod.ext x0 (Prod.ext y0 ?_), Prod.ext x0' (Prod.ext y0' ?_)⟩
    · show p.2.2 = heightSquash (-(3 / 4))
      rw [a2, y0, hill_zero, twistCos_eq_one (by norm_num)]
      norm_num
    · show p'.2.2 = heightSquash (3 / 4)
      rw [e2, x0', hill_zero, twistCos_eq_one (by norm_num)]
      norm_num
  · -- the two edges of the lower ribbon
    left
    have z1 : twistSin p.2.1 = 0 := by rw [← h2] at e1; linarith
    rw [a2, e2, ← h2, twistCos_eq_one_of_twistSin_eq_zero z1]
    exact strictMono_heightSquash (by linarith)
  · clear b1 b2 b2' b3 b3' b4 s1 s1' s3 s3' s4 s4' c1 c2 c2' c3 c3' c4 u1 u3 u4
    rcases e with e | ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩ <;>
      first | (exfalso; linarith) | (left; linarith)
  · clear b1 b2 b2' b3 b3' b4 s1 s1' s2 s2' s4 s4' c1 c2 c2' c3 c3' c4 u1 u2 u4
    rcases a with a | ⟨a, a' | a'⟩ | ⟨a, a' | a'⟩ <;>
      first | (exfalso; linarith) | (left; linarith)
  · clear b1 b2 b2' b3 b3' b4 s1 s1' s2 s2' s3 s3' c1 c2 c2' c3 c3' c4 u1 u2 u3
    rcases a with a | ⟨a, a' | a'⟩ | ⟨a, a' | a'⟩ <;>
      first | (exfalso; linarith) | (left; linarith)
  · clear b1 b2 b2' b3 b3' b4 s1 s1' s2 s2' s3 s3' s4 s4' c1 c2 c2' c3 c3' c4 u1 u2 u3 u4
    rcases a with a | ⟨a, a' | a'⟩ | ⟨a, a' | a'⟩ <;>
      rcases e with e | ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩ <;>
      first | (exfalso; linarith) | (left; linarith)

/-- Near the parameter `1/2` the sideways displacement of an edge of a flattened ribbon of the
crossing vanishes: the ribbons are not twisted near the origin. -/
theorem hasDerivAt_twistSin_edgeParam (c : ℝ) :
    HasDerivAt (fun v : ℝ => c * twistSin (-3 + 6 * v)) 0 (1 / 2) := by
  refine (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  have hmem : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with v hv
  rw [twistSin_eq_zero (by nlinarith [hv.1, hv.2]), mul_zero]

/-- The velocity of the upper edge of the lower ribbon at the crossing: it runs in the direction
of the `y`-axis. -/
theorem deriv_flatCrossingEdge_one_one :
    ∃ d : ℝ, deriv (flatCrossingEdge 1 1) (1 / 2) = (0, 6, d) := by
  have hc : ContDiff ℝ 2 (flatCrossingEdge 1 1) := flatCrossingPiece_pair.2.2.2.2.contDiff_pos 1
  have e : flatCrossingEdge 1 1 = fun v =>
      (1 / 4 * twistSin (-3 + 6 * v), -3 + 6 * v, (flatCrossingEdge 1 1 v).2.2) := by
    funext v
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rw [flatCrossingEdge_one (by norm_num)]
  have h6 : HasDerivAt (fun v : ℝ => -3 + 6 * v) 6 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 6).const_add (-3)
  have hh : HasDerivAt (fun v : ℝ => (flatCrossingEdge 1 1 v).2.2)
      (deriv (fun v : ℝ => (flatCrossingEdge 1 1 v).2.2) (1 / 2)) (1 / 2) :=
    (((contDiff_snd.comp (contDiff_snd.comp hc)).differentiable (by norm_num)) _).hasDerivAt
  refine ⟨deriv (fun v : ℝ => (flatCrossingEdge 1 1 v).2.2) (1 / 2), ?_⟩
  rw [e]
  exact ((hasDerivAt_twistSin_edgeParam (1 / 4)).prodMk (h6.prodMk hh)).deriv

/-- The velocity of the lower edge of the upper ribbon at the crossing: it runs in the direction
of the `x`-axis. -/
theorem deriv_flatCrossingEdge_neg_one_zero :
    ∃ d : ℝ, deriv (flatCrossingEdge (-1) 0) (1 / 2) = (6, 0, d) := by
  have hc : ContDiff ℝ 2 (flatCrossingEdge (-1) 0) :=
    flatCrossingPiece_pair.2.2.2.2.contDiff_neg 0
  have e : flatCrossingEdge (-1) 0 = fun v =>
      (-3 + 6 * v, -1 / 4 * twistSin (-3 + 6 * v), (flatCrossingEdge (-1) 0 v).2.2) := by
    funext v
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rw [flatCrossingEdge_zero (by norm_num)]
  have h6 : HasDerivAt (fun v : ℝ => -3 + 6 * v) 6 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 6).const_add (-3)
  have hh : HasDerivAt (fun v : ℝ => (flatCrossingEdge (-1) 0 v).2.2)
      (deriv (fun v : ℝ => (flatCrossingEdge (-1) 0 v).2.2) (1 / 2)) (1 / 2) :=
    (((contDiff_snd.comp (contDiff_snd.comp hc)).differentiable (by norm_num)) _).hasDerivAt
  refine ⟨deriv (fun v : ℝ => (flatCrossingEdge (-1) 0 v).2.2) (1 / 2), ?_⟩
  rw [e]
  exact (h6.prodMk ((hasDerivAt_twistSin_edgeParam (-1 / 4)).prodMk hh)).deriv

/-- **The model of the crossing of two ribbons.**  Close up the upper edges of the two flattened
ribbons of the standard crossing of ribbons by cone arcs upwards and the lower edges by cone
arcs downwards.  For a map `Φ` which is injective on the cube, with Jacobian determinant of
constant sign `ε`, the Gauss linking integral of the images of the two closed curves is `4π`
times the sign of `ε`: the curves cross once with the first below the second, over the origin,
where the upper edge of the lower ribbon passes under the lower edge of the upper ribbon. -/
theorem gaussLinking_closure_flatCrossing {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hinj : InjOn Φ cube) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    gaussLinking 1 (fun s => Φ (chain (closure (flatCrossingEdge 1) 1) s))
      (fun t => Φ (chain (closure (flatCrossingEdge (-1)) (-1)) t)) =
        4 * Real.pi * Real.sign ε := by
  have hI := flatCrossingPiece_pair.2.2.2.2
  have hjP : ∀ q, closure (flatCrossingEdge 1) 1 q 1 = closure (flatCrossingEdge 1) 1 (q + 1) 0 :=
    closure_junction 1 fun r v hv => (hI.end_pos r v hv).1
  have hjN : ∀ q, closure (flatCrossingEdge (-1)) (-1) q 1 =
      closure (flatCrossingEdge (-1)) (-1) (q + 1) 0 :=
    closure_junction (-1) fun r v hv => (hI.end_neg r v hv).1
  have h₁ : ContDiff ℝ 2 (chain (closure (flatCrossingEdge 1) 1)) :=
    contDiff_chain (n := 2)
      (fun q => contDiff_closure 1 (WithTop.coe_le_coe.2 le_top) hI.contDiff_pos q) hjP
  have h₂ : ContDiff ℝ 2 (chain (closure (flatCrossingEdge (-1)) (-1))) :=
    contDiff_chain (n := 2)
      (fun q => contDiff_closure (-1) (WithTop.coe_le_coe.2 le_top) hI.contDiff_neg q) hjN
  have hm₁ : ∀ s, chain (closure (flatCrossingEdge 1) 1) s ∈ cube :=
    crossingModel_chain_mem_cube (Or.inl rfl) fun r v hv => (hI.mem_pos r v hv).1
  have hm₂ : ∀ t, chain (closure (flatCrossingEdge (-1)) (-1)) t ∈ cube :=
    crossingModel_chain_mem_cube (Or.inr rfl) fun r v hv => (hI.mem_neg r v hv).1
  -- the two passages through the crossing
  obtain ⟨s₀, r₁, hr₁, hs₀, hd₁, hu₁⟩ := exists_chain_eq_unique
    (γ := closure (flatCrossingEdge 1) 1)
    (fun q => contDiff_closure 1 (WithTop.coe_le_coe.2 le_top)
      (fun r => (hI.contDiff_pos r).of_le one_le_two) q) hjP
    (q₀ := 3) (v₀ := 1 / 2) (p := (0, 0, heightSquash (-(3 / 4))))
    ⟨by norm_num, by norm_num⟩ flatCrossingEdge_one_one_half
    flatCrossingEdge_one_closure_eq_unique
  obtain ⟨t₀, r₂, hr₂, ht₀, hd₂, hu₂⟩ := exists_chain_eq_unique
    (γ := closure (flatCrossingEdge (-1)) (-1))
    (fun q => contDiff_closure (-1) (WithTop.coe_le_coe.2 le_top)
      (fun r => (hI.contDiff_neg r).of_le one_le_two) q) hjN
    (q₀ := 0) (v₀ := 1 / 2) (p := (0, 0, heightSquash (3 / 4)))
    ⟨by norm_num, by norm_num⟩ flatCrossingEdge_neg_one_zero_half
    flatCrossingEdge_neg_one_closure_eq_unique
  obtain ⟨d₁, hdP⟩ := deriv_flatCrossingEdge_one_one
  obtain ⟨d₂, hdN⟩ := deriv_flatCrossingEdge_neg_one_zero
  have hd₁' : deriv (chain (closure (flatCrossingEdge 1) 1)) s₀ =
      r₁ • ((0 : ℝ), (6 : ℝ), d₁) := by
    rw [hd₁]
    exact congrArg (fun w : ℝ × ℝ × ℝ => r₁ • w) hdP
  have hd₂' : deriv (chain (closure (flatCrossingEdge (-1)) (-1))) t₀ =
      r₂ • ((6 : ℝ), (0 : ℝ), d₂) := by
    rw [hd₂]
    exact congrArg (fun w : ℝ × ℝ × ℝ => r₂ • w) hdN
  have hD : (deriv (chain (closure (flatCrossingEdge 1) 1)) s₀).1 *
        (deriv (chain (closure (flatCrossingEdge (-1)) (-1))) t₀).2.1 -
      (deriv (chain (closure (flatCrossingEdge 1) 1)) s₀).2.1 *
        (deriv (chain (closure (flatCrossingEdge (-1)) (-1))) t₀).1 = -(36 * (r₁ * r₂)) := by
    rw [hd₁', hd₂']
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hneg : -(36 * (r₁ * r₂)) < 0 := by
    have := mul_pos hr₁ hr₂
    linarith
  have hlow : heightSquash (-(3 / 4)) < heightSquash (3 / 4) :=
    strictMono_heightSquash (by norm_num)
  -- the projections meet only where the first curve is above, or at the crossing
  have honly : ∀ s t,
      (chain (closure (flatCrossingEdge 1) 1) s).1 =
        (chain (closure (flatCrossingEdge (-1)) (-1)) t).1 →
      (chain (closure (flatCrossingEdge 1) 1) s).2.1 =
        (chain (closure (flatCrossingEdge (-1)) (-1)) t).2.1 →
      (chain (closure (flatCrossingEdge (-1)) (-1)) t).2.2 <
          (chain (closure (flatCrossingEdge 1) 1) s).2.2 ∨
        ((∃ m : ℤ, s = s₀ + m) ∧ ∃ n : ℤ, t = t₀ + n) := by
    intro s t h1 h2
    rcases flatCrossing_projection_cases (flatCrossingEdge_one_chain_cases s rfl)
      (flatCrossingEdge_neg_one_chain_cases t rfl) h1 h2 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨hu₁ s h, hu₂ t h'⟩
  have key := gaussLinking_comp_eq_of_one_below hΦ hinj hε h₁ h₂ (chain_periodic _)
    (chain_periodic _) hm₁ hm₂ (s₀ := s₀) (t₀ := t₀) (by rw [hs₀, ht₀]) (by rw [hs₀, ht₀])
    (by rw [hs₀, ht₀]; exact hlow)
    honly (by rw [hD]; exact hneg.ne)
  rw [key, hD, Real.sign_of_neg hneg]
  ring

end Skein
