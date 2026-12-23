/-
Regular directions of a singular closed curve and the crossings of its projection.
-/
import Canon.Lemmas.Vassiliev.Curve
import Canon.Lemmas.Vassiliev.Perturbation
import Canon.Lemmas.Knot.RegularProjection

/-!
# Regular directions of singular closed curves

A direction `e` is regular for a singular closed curve `κ` in `ℝ³` if the projection of `κ` along
`e` is an immersion whose double points are transversal, the double points of `κ` among them, with
no further point of the curve above or below a double point of `κ` and no triple points.

## Main results

* `Vassiliev.exists_isRegularDir`: every singular closed curve has a regular direction.
* `Vassiliev.exists_finset_crossings`: for a regular direction, the pairs of parameters of the
  curve that lie one above the other form a finite set modulo the period.
-/

open scoped ContDiff
open MeasureTheory Topology Filter

namespace Vassiliev

variable {k : ℕ}

/-- The direction `e` is regular for the singular closed curve `κ` with double points at the
parameters `a j`, `b j`: no velocity of `κ` is parallel to `e`; at every double point the two
velocities and `e` are linearly independent; wherever two points of `κ` differ by a nonzero
multiple of `e`, the two velocities there and `e` are linearly independent; no point of `κ`
differs from a double point by a nonzero multiple of `e`; and no three points of `κ` differ
pairwise by nonzero multiples of `e`. -/
def IsRegularDir (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t, LinearIndependent ℝ ![deriv κ t, e]) ∧
  (∀ j, LinearIndependent ℝ ![deriv κ (a j), deriv κ (b j), e]) ∧
  (∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e →
    LinearIndependent ℝ ![deriv κ s, deriv κ t, e]) ∧
  (∀ (s : ℝ) (j : Fin k) (r : ℝ), r ≠ 0 → κ s - κ (a j) ≠ r • e) ∧
  ∀ (s t u r r' : ℝ), r ≠ 0 → r' ≠ 0 → r + r' ≠ 0 → κ s - κ t = r • e → κ t - κ u ≠ r' • e

/-- A vector that is not linearly independent of two linearly independent vectors is a linear
combination of them. -/
theorem exists_eq_add_of_not_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y z : V} (hxy : LinearIndependent ℝ ![x, y]) (h : ¬ LinearIndependent ℝ ![x, y, z]) :
    ∃ α β : ℝ, z = α • x + β • y := by
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hg, i, hi⟩ := h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have h2 : g 2 ≠ 0 := by
    intro h2
    rw [h2, zero_smul, add_zero] at hg
    have := LinearIndependent.pair_iff.1 hxy (g 0) (g 1) hg
    fin_cases i
    · exact hi this.1
    · exact hi this.2
    · exact hi h2
  refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
  have h3 : g 2 • z = -(g 0 • x + g 1 • y) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hg
  have h4 : z = (g 2)⁻¹ • (g 2 • z) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [h4, h3, smul_neg, smul_add, smul_smul, smul_smul, neg_smul, neg_smul, neg_add]
  congr 2 <;> field_simp

/-- The directions that are not regular for the singular curve `κ`, by one of five failures. -/
def badDirs (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range (Knot.RegularProjection.tangentCone (deriv κ)) ∪
    Knot.RegularProjection.secantCritical κ κ ∪
    Knot.RegularProjection.tripleDirections κ κ κ ∪
    (⋃ j, Knot.RegularProjection.secantCritical κ fun _ => κ (a j)) ∪
    ⋃ j, Knot.RegularProjection.secantCritical (fun t : ℝ => t • deriv κ (a j))
      fun t : ℝ => t • deriv κ (b j)

/-- The directions that are not regular for a smooth curve form a null set. -/
theorem volume_badDirs {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ)
    (a b : Fin k → ℝ) : volume (badDirs κ a b) = 0 := by
  have h1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  have h2 : ContDiff ℝ 1 (deriv κ) := ((contDiff_infty_iff_deriv.1 hκ).2).of_le (by simp)
  have hline : ∀ w : EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 fun t : ℝ => t • w := fun w =>
    contDiff_id.smul contDiff_const
  refine measure_union_null (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_)
    ?_) ?_
  · exact Knot.RegularProjection.volume_range_tangentCone h2
  · exact Knot.RegularProjection.volume_secantCritical h1 h1
  · exact Knot.RegularProjection.volume_tripleDirections h1 h1 h1
  · exact measure_iUnion_null fun j =>
      Knot.RegularProjection.volume_secantCritical h1 contDiff_const
  · exact measure_iUnion_null fun j =>
      Knot.RegularProjection.volume_secantCritical (hline _) (hline _)

/-- **Regular directions exist.** Every singular closed curve in `ℝ³` has a regular direction of
norm one. -/
theorem exists_isRegularDir {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) : ∃ e, ‖e‖ = 1 ∧ IsRegularDir κ a b e := by
  have hd : Dense (badDirs κ a b)ᶜ :=
    interior_eq_empty_iff_dense_compl.1
      (Measure.interior_eq_empty_of_null (volume_badDirs hκ.1 a b))
  -- a direction outside the null set, near a unit vector
  obtain ⟨v, hvbad, hvball⟩ := hd.exists_mem_open Metric.isOpen_ball
    (⟨EuclideanSpace.single 0 1, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩ :
      (Metric.ball (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 2)).Nonempty)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg] at hvball
    simp at hvball
    norm_num at hvball
  simp only [badDirs, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists]
    at hvbad
  obtain ⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩ := hvbad
  have hc : ‖v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hv0)
  have hsm : ∀ r : ℝ, r • ‖v‖⁻¹ • v = (r * ‖v‖⁻¹) • v := fun r => smul_smul _ _ _
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, fun t => ?_, fun j => ?_, fun s t r hr h => ?_,
    fun s j r hr h => ?_, fun s t u r r' hr hr' hrr h h' => ?_⟩
  · have hspan := Knot.RegularProjection.notMem_span_of_notMem_range_tangentCone hv1 (hκ.2.1 t)
    rw [LinearIndependent.pair_symm_iff,
      LinearIndependent.pair_iff' (smul_ne_zero hc hv0)]
    intro c hcv
    apply hspan
    rw [Submodule.mem_span_singleton]
    exact ⟨c * ‖v‖⁻¹, by rw [← hcv, smul_smul]⟩
  · rw [Knot.RegularProjection.linearIndependent_smul_third_iff hc]
    by_contra hli
    obtain ⟨α, β, hαβ⟩ := exists_eq_add_of_not_linearIndependent (hκ.2.2.2 j) hli
    have h1 : (fun t : ℝ => t • deriv κ (a j)) α - (fun t : ℝ => t • deriv κ (b j)) (-β) =
        (1 : ℝ) • v := by
      simp only [one_smul, neg_smul, sub_neg_eq_add]
      exact hαβ.symm
    have h2 := Knot.RegularProjection.linearIndependent_of_notMem_secantCritical (hv5 j)
      one_ne_zero h1
    have hderiv : ∀ (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ), deriv (fun t : ℝ => t • w) x = w := by
      intro w x
      have := ((hasDerivAt_id x).smul_const w).deriv
      simpa using this
    rw [hderiv, hderiv] at h2
    exact hli h2
  · rw [Knot.RegularProjection.linearIndependent_smul_third_iff hc]
    rw [hsm] at h
    exact Knot.RegularProjection.linearIndependent_of_notMem_secantCritical hv2
      (mul_ne_zero hr hc) h
  · rw [hsm] at h
    have h2 := Knot.RegularProjection.linearIndependent_of_notMem_secantCritical (hv4 j)
      (c₂ := fun _ => κ (a j)) (t := 0) (mul_ne_zero hr hc) h
    have h3 := h2.ne_zero 1
    simp at h3
  · rw [hsm] at h h'
    have hne : r * ‖v‖⁻¹ + r' * ‖v‖⁻¹ ≠ 0 := by
      rw [← add_mul]
      exact mul_ne_zero hrr hc
    exact Knot.RegularProjection.not_collinear_of_notMem hv2 hv3 (mul_ne_zero hr hc)
      (mul_ne_zero hr' hc) hne h h'

/-! ### Crossings of the projection -/

/-- Chain rule for a curve composed with a continuous linear functional. -/
theorem hasStrictFDerivAt_comp_clm {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → F} {d : F} (l : V →L[ℝ] ℝ) (x : V)
    (h : HasStrictDerivAt c d (l x)) :
    HasStrictFDerivAt (fun y : V => c (l y)) (l.smulRight d) x := by
  have h2 := h.hasStrictFDerivAt.comp x l.hasStrictFDerivAt
  have h3 : l.smulRight d = (ContinuousLinearMap.toSpanSingleton ℝ d).comp l := by
    ext z
    simp
  rw [h3]
  exact h2

/-- Near a pair of parameters at which the two velocities of a smooth curve and the vector `e`
are linearly independent, the map `(s, t, r) ↦ κ s - κ t - r • e` is injective. -/
theorem eventually_eq_of_linearIndependent_triple {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hκ : ContDiff ℝ ∞ κ) {e : EuclideanSpace ℝ (Fin 3)} {s₀ t₀ : ℝ}
    (hli : LinearIndependent ℝ ![deriv κ s₀, deriv κ t₀, e]) (r₀ : ℝ) :
    ∀ᶠ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 ((s₀, t₀, r₀), (s₀, t₀, r₀)),
      κ p.1.1 - κ p.1.2.1 - p.1.2.2 • e = κ p.2.1 - κ p.2.2.1 - p.2.2.2 • e → p.1 = p.2 := by
  set l₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) with hl₁
  set l₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hl₂
  set l₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hl₃
  have h1 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => κ (l₁ x)) (l₁.smulRight (deriv κ s₀))
      (s₀, t₀, r₀) := hasStrictFDerivAt_comp_clm l₁ _ (hκ.hasStrictDerivAt (by simp))
  have h2 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => κ (l₂ x)) (l₂.smulRight (deriv κ t₀))
      (s₀, t₀, r₀) := hasStrictFDerivAt_comp_clm l₂ _ (hκ.hasStrictDerivAt (by simp))
  have h3 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => l₃ x • e) (l₃.smulRight e) (s₀, t₀, r₀) :=
    l₃.hasStrictFDerivAt.smul_const e
  have h := (h1.sub h2).sub h3
  refine Perturbation.eventually_eq_of_hasStrictFDerivAt h ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz' : z.1 • deriv κ s₀ - z.2.1 • deriv κ t₀ - z.2.2 • e = 0 := by
    simpa [hl₁, hl₂, hl₃] using hz
  rw [Fintype.linearIndependent_iff] at hli
  have h4 := hli ![z.1, -z.2.1, -z.2.2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← hz']
    simp only [neg_smul]
    abel)
  have e0 := h4 0
  have e1 := h4 1
  have e2 := h4 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, neg_eq_zero] at e0 e1 e2
  exact Prod.ext e0 (Prod.ext e1 e2)

/-- Near a parameter at which the velocity of a smooth curve and the vector `e` are linearly
independent, the map `(s, r) ↦ κ s - r • e` is injective. -/
theorem eventually_eq_of_linearIndependent_pair {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hκ : ContDiff ℝ ∞ κ) {e : EuclideanSpace ℝ (Fin 3)} {s₀ : ℝ}
    (hli : LinearIndependent ℝ ![deriv κ s₀, e]) (r₀ : ℝ) :
    ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((s₀, r₀), (s₀, r₀)),
      κ p.1.1 - p.1.2 • e = κ p.2.1 - p.2.2 • e → p.1 = p.2 := by
  set l₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ with hl₁
  set l₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ with hl₂
  have h1 : HasStrictFDerivAt (fun x : ℝ × ℝ => κ (l₁ x)) (l₁.smulRight (deriv κ s₀))
      (s₀, r₀) := hasStrictFDerivAt_comp_clm l₁ _ (hκ.hasStrictDerivAt (by simp))
  have h2 : HasStrictFDerivAt (fun x : ℝ × ℝ => l₂ x • e) (l₂.smulRight e) (s₀, r₀) :=
    l₂.hasStrictFDerivAt.smul_const e
  have h := h1.sub h2
  refine Perturbation.eventually_eq_of_hasStrictFDerivAt h ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz' : z.1 • deriv κ s₀ - z.2 • e = 0 := by
    simpa [hl₁, hl₂] using hz
  have h4 := LinearIndependent.pair_iff.1 hli z.1 (-z.2) (by
    rw [← hz', neg_smul]
    abel)
  exact Prod.ext h4.1 (neg_eq_zero.1 h4.2)

/-- The velocity of a singular closed curve is the same at parameters that are the same point of
the circle. -/
theorem IsSingCurve.deriv_eq_of_samePt {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) {s t : ℝ} (h : SamePt s t) : deriv κ s = deriv κ t := by
  obtain ⟨m, hm⟩ := h
  have hs : s = t + m * (2 * Real.pi) := by linarith
  have hper : (fun x => κ (x + m * (2 * Real.pi))) = κ :=
    funext fun x => SamePt.apply_eq hκ.periodic ⟨m, by ring⟩
  rw [hs, ← deriv_comp_add_const, hper]

/-- **Crossings are isolated.** For a regular direction `e` of a singular closed curve `κ`, every
pair of parameters has a neighbourhood in which it is the only pair, if any, whose points differ
by a nonzero multiple of `e`. -/
theorem eventually_crossing_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e)
    (q₀ : ℝ × ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, (∃ r : ℝ, r ≠ 0 ∧ κ q.1 - κ q.2 = r • e) → q = q₀ := by
  have he0 : e ≠ 0 := by
    have := (he.1 0).ne_zero 1
    simpa using this
  have hee : inner ℝ e e ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 he0)
  -- the multiple of `e` by which two points differ, as a continuous function
  set ρ : ℝ × ℝ → ℝ := fun q => inner ℝ (κ q.1 - κ q.2) e / inner ℝ e e with hρ
  have hρeq : ∀ (q : ℝ × ℝ) (r : ℝ), κ q.1 - κ q.2 = r • e → ρ q = r := by
    intro q r h
    simp only [hρ]
    rw [h, real_inner_smul_left, mul_div_assoc, div_self hee, mul_one]
  have hκc : Continuous κ := hκ.1.continuous
  have hρc : Continuous ρ :=
    (((hκc.comp continuous_fst).sub (hκc.comp continuous_snd)).inner continuous_const).div_const _
  by_cases hline : ∃ r₀ : ℝ, κ q₀.1 - κ q₀.2 = r₀ • e
  swap
  · -- the two points are not on a line of direction `e`, and this persists nearby
    have hcont : Continuous fun q : ℝ × ℝ => κ q.1 - κ q.2 - ρ q • e :=
      ((hκc.comp continuous_fst).sub (hκc.comp continuous_snd)).sub (hρc.smul continuous_const)
    have hne : κ q₀.1 - κ q₀.2 - ρ q₀ • e ≠ 0 := fun h0 => hline ⟨ρ q₀, sub_eq_zero.1 h0⟩
    filter_upwards [hcont.continuousAt.eventually_ne hne] with q hq
    rintro ⟨r, -, hr⟩
    exact absurd (by rw [hρeq q r hr, hr, sub_self]) hq
  obtain ⟨r₀, hr₀⟩ := hline
  -- the transverse case
  have htrans : LinearIndependent ℝ ![deriv κ q₀.1, deriv κ q₀.2, e] →
      ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, (∃ r : ℝ, r ≠ 0 ∧ κ q.1 - κ q.2 = r • e) → q = q₀ := by
    intro hli
    have hev := eventually_eq_of_linearIndependent_triple hκ.1 hli r₀
    have hφ : Tendsto (fun q : ℝ × ℝ => ((q.1, q.2, ρ q), (q₀.1, q₀.2, r₀))) (𝓝 q₀)
        (𝓝 ((q₀.1, q₀.2, r₀), (q₀.1, q₀.2, r₀))) := by
      have hcont : Continuous fun q : ℝ × ℝ => ((q.1, q.2, ρ q), (q₀.1, q₀.2, r₀)) :=
        (continuous_fst.prodMk (continuous_snd.prodMk hρc)).prodMk continuous_const
      have h := hcont.tendsto q₀
      rw [hρeq q₀ r₀ hr₀] at h
      exact h
    filter_upwards [hφ.eventually hev] with q hq
    rintro ⟨r, hr, hqr⟩
    have h1 : ρ q = r := hρeq q r hqr
    have h2 : (q.1, q.2, ρ q) = (q₀.1, q₀.2, r₀) := hq (by
      show κ q.1 - κ q.2 - ρ q • e = κ q₀.1 - κ q₀.2 - r₀ • e
      rw [h1, hqr, hr₀, sub_self, sub_self])
    exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj (Prod.mk.inj h2).2).1
  by_cases hr₀0 : r₀ = 0
  swap
  · exact htrans (he.2.2.1 _ _ r₀ hr₀0 hr₀)
  subst hr₀0
  rw [zero_smul, sub_eq_zero] at hr₀
  rcases (hκ.2.2.1 _ _).1 hr₀ with hsame | ⟨j, hpair⟩
  · -- the two parameters are the same point of the circle
    obtain ⟨m, hm⟩ := hsame
    have hper : ∀ t, κ (t + m * (2 * Real.pi)) = κ t := fun t =>
      SamePt.apply_eq hκ.periodic ⟨m, by ring⟩
    have hev := eventually_eq_of_linearIndependent_pair hκ.1 (he.1 q₀.1) 0
    have hψ : Tendsto (fun q : ℝ × ℝ => ((q.1, ρ q), (q.2 + m * (2 * Real.pi), (0 : ℝ))))
        (𝓝 q₀) (𝓝 ((q₀.1, 0), (q₀.1, 0))) := by
      have hcont : Continuous
          fun q : ℝ × ℝ => ((q.1, ρ q), (q.2 + m * (2 * Real.pi), (0 : ℝ))) :=
        (continuous_fst.prodMk hρc).prodMk
          ((continuous_snd.add continuous_const).prodMk continuous_const)
      have h := hcont.tendsto q₀
      have h0 : ρ q₀ = 0 := hρeq q₀ 0 (by rw [zero_smul, sub_eq_zero]; exact hr₀)
      have h1 : q₀.2 + m * (2 * Real.pi) = q₀.1 := by linarith
      rw [h0, h1] at h
      exact h
    filter_upwards [hψ.eventually hev] with q hq
    rintro ⟨r, hr, hqr⟩
    have h1 : ρ q = r := hρeq q r hqr
    have h2 : (q.1, ρ q) = (q.2 + m * (2 * Real.pi), (0 : ℝ)) := hq (by
      show κ q.1 - ρ q • e = κ (q.2 + m * (2 * Real.pi)) - (0 : ℝ) • e
      rw [h1, hper, zero_smul, sub_zero, ← hqr]
      abel)
    exact absurd (h1.symm.trans (Prod.mk.inj h2).2) hr
  · -- the two parameters are the two preimages of a double point
    apply htrans
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hκ.deriv_eq_of_samePt h1, hκ.deriv_eq_of_samePt h2]
      exact he.2.1 j
    · rw [hκ.deriv_eq_of_samePt h1, hκ.deriv_eq_of_samePt h2]
      have h3 := (he.2.1 j).comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
      convert h3 using 1
      funext i
      fin_cases i <;> rfl

/-- **Finitely many crossings.** For a regular direction `e` of a singular closed curve `κ`, the
pairs of parameters whose points differ by a nonzero multiple of `e` are, modulo the period,
finitely many. -/
theorem exists_finset_crossings {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) :
    ∃ C : Finset (ℝ × ℝ), (∀ c ∈ C, ∃ r : ℝ, r ≠ 0 ∧ κ c.1 - κ c.2 = r • e) ∧
      ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ∃ c ∈ C, SamePt s c.1 ∧ SamePt t c.2 := by
  have hsq : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hfin : ({q : ℝ × ℝ | ∃ r : ℝ, r ≠ 0 ∧ κ q.1 - κ q.2 = r • e} ∩
      Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)).Finite := by
    refine hsq.induction_on
      (p := fun V => ({q : ℝ × ℝ | ∃ r : ℝ, r ≠ 0 ∧ κ q.1 - κ q.2 = r • e} ∩ V).Finite)
      (by simp) (fun V W hVW hW => hW.subset (Set.inter_subset_inter_right _ hVW))
      (fun V W hV hW => by
        rw [Set.inter_union_distrib_left]
        exact hV.union hW) fun q₀ _ => ?_
    refine ⟨{q | (∃ r : ℝ, r ≠ 0 ∧ κ q.1 - κ q.2 = r • e) → q = q₀},
      mem_nhdsWithin_of_mem_nhds (eventually_crossing_eq hκ he q₀), ?_⟩
    refine (Set.finite_singleton q₀).subset ?_
    rintro q ⟨hqS, hq⟩
    exact hq hqS
  refine ⟨hfin.toFinset, fun c hc => ((hfin.mem_toFinset).1 hc).1, fun s t r hr h => ?_⟩
  refine ⟨(toIcoMod Real.two_pi_pos 0 s, toIcoMod Real.two_pi_pos 0 t), ?_,
    (samePt_toIcoMod 0 s).symm, (samePt_toIcoMod 0 t).symm⟩
  rw [hfin.mem_toFinset]
  refine ⟨⟨r, hr, ?_⟩, ?_⟩
  · simp only
    rw [SamePt.apply_eq hκ.periodic (samePt_toIcoMod 0 s),
      SamePt.apply_eq hκ.periodic (samePt_toIcoMod 0 t)]
    exact h
  · have h1 := toIcoMod_mem_Ico' Real.two_pi_pos s
    have h2 := toIcoMod_mem_Ico' Real.two_pi_pos t
    exact ⟨⟨h1.1, h1.2.le⟩, ⟨h2.1, h2.2.le⟩⟩

end Vassiliev
