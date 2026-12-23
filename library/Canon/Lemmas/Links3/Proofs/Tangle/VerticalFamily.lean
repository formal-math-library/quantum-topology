import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.VerticalEndsGeneric

/-!
# Isotopies of plane diagrams through tangles with vertical ends

The members of an isotopy of plane diagrams (`TangleB.DiagramIsotopic`) are tangles in a box whose
arcs may leave the faces of the box in any direction, even tangentially.  If the arcs of the first
and of the last member are vertical near their end points, then the isotopy can be replaced by one
all of whose members have such arcs.

One end point is treated at a time.  Near it an arc with velocity `v` at the end point has nonzero
derivative in the coordinate `z + σ v₁ x` of the plane of the diagram, where `σ` is the sign of the
vertical velocity that keeps the arc in the box; this holds uniformly in time.  The arc is moved
along the levels of this coordinate onto the vertical line through the end point.

## Main results

* `Published3.Links.exists_vertical_family`: isotopies of diagrams with vertical ends.
-/

open Set Filter Topology TangleB
open scoped ContDiff

namespace Published3.Links

variable {k l : ℕ}

namespace VerticalFamily

/-! ### Uniform neighbourhoods -/

/-- A property that holds near the parameter `t₀` at every time of `[0, 1]`, also for nearby times,
holds at all these times up to a common distance from `t₀`. -/
private theorem eventually_tube {R : ℝ → ℝ → Prop} {t₀ : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (t₀, s), R z.2 z.1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ δ, R s t := by
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1, R s t :=
    isCompact_Icc.eventually_forall_of_forall_eventually h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ s hs t ht
  exact hball (lt_of_le_of_lt (Metric.mem_closedBall.1 ht) hδ.2) s hs

/-- A property of the points of a set near `t₀` holds on the closed balls of small radius. -/
private theorem eventually_closedBall {t₀ : ℝ} {S : Set ℝ} {p : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[S] t₀, p t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Metric.closedBall t₀ δ, t ∈ S → p t := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht hS
  exact hball (lt_of_le_of_lt (Metric.mem_closedBall.1 ht) hδ.2) hS

/-- A continuous function that is positive on a compact set is bounded below there by all small
positive numbers. -/
private theorem eventually_le {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {d : X → ℝ} (hd : Continuous d) (hpos : ∀ p ∈ K, 0 < d p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ K, r ≤ d p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun r p hp => absurd hp (notMem_empty p)
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
    filter_upwards [Ioo_mem_nhdsGT (hpos p₀ hp₀)] with r hr p hp
    exact hr.2.le.trans (isMinOn_iff.1 hmin p hp)

/-- The derivative at `0` of a function that is at least its value at `0` on `(0, 1)`. -/
private theorem deriv_nonneg {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, f 0 ≤ f t) : 0 ≤ f' := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    h.hasDerivWithinAt
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hf t ht)) (by linarith [ht.1])

/-! ### One end point -/

section

variable {F : ℝ → TangleB k l}

/-- The sign of the vertical velocity that keeps an arc in the box at its end point of parameter
`t₀`: it is `1` where the arc starts on the bottom face or ends on the top face, and `-1` where it
starts on the top face or ends on the bottom face. -/
private noncomputable def inward (T : TangleB k l) (i : Fin k) (t₀ : ℝ) : ℝ :=
  (if (T.arc i t₀).2.2 = 0 then 1 else -1) * (1 - 2 * t₀)

private theorem endLines_mem (T : TangleB k l) (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    T.arc i t₀ ∈ endLines T.width T.height := by
  rcases ht₀ with rfl | rfl
  exacts [T.arc_zero_mem i, T.arc_one_mem i]

/-- The vertical velocity at an end point does not point out of the box. -/
private theorem inward_mul_nonneg (T : TangleB k l) (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    0 ≤ inward T i t₀ * (deriv (T.arc i) t₀).2.2 := by
  have hd : HasDerivAt (fun t => (T.arc i t).2.2) (deriv (T.arc i) t₀).2.2 t₀ :=
    (((T.arc_contDiff i).differentiable (by simp)) t₀).hasDerivAt.snd.snd
  have hl : HasDerivAt (fun u : ℝ => t₀ + (1 - 2 * t₀) * u) (1 - 2 * t₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - 2 * t₀)).const_add t₀
  have hc := (HasDerivAt.comp (0 : ℝ) (by simpa using hd) hl).const_mul
    (if (T.arc i t₀).2.2 = 0 then (1 : ℝ) else -1)
  have h := deriv_nonneg hc fun u hu => ?_
  · rw [inward]
    linarith
  · have hb := (T.arc_mem_openBox i (t₀ + (1 - 2 * t₀) * u) (by
      rcases ht₀ with rfl | rfl
      · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).2.2.2.2
    have he := (endLines_mem T i ht₀).2.2.2
    simp only [Function.comp_apply, mul_zero, add_zero]
    rcases he with he | he
    · rw [if_pos he, he]
      linarith [hb.1]
    · rw [if_neg (by rw [he]; exact T.height_pos.ne'), he]
      linarith [hb.2]

private theorem arc_end_eq (hE : HasFixedEnds F) (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (s s' : ℝ) : (F s).arc i t₀ = (F s').arc i t₀ := by
  rcases ht₀ with rfl | rfl
  exacts [hE.arc_zero s s' i, hE.arc_one s s' i]

/-- **The neighbourhood of an end point, uniformly in time.**  If a coordinate `z + q s x` of the
plane of the diagram has nonzero derivative, of a fixed sign, along the arc `i` at its end point of
parameter `t₀`, then it has so up to a distance `ε₁` from `t₀`, and over a disc round the
projection of the end point lies nothing of the tangles but points of the arc `i` with such
parameters. -/
private theorem exists_uniform_endChart (hF : IsSmoothFamily F) (hE : HasFixedEnds F) (i : Fin k)
    {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) {q : ℝ → ℝ} (hq : Continuous q) {σ : ℝ}
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1,
      0 < σ * ((deriv ((F s).arc i) t₀).2.2 + q s * (deriv ((F s).arc i) t₀).1)) :
    ∃ ε₁ r : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧ 0 < r ∧ r ≤ (F 0).height ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε₁,
        0 < σ * ((deriv ((F s).arc i) t).2.2 + q s * (deriv ((F s).arc i) t).1)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (F s).carrier,
        proj p ∈ Metric.ball (proj ((F 0).arc i t₀)) r →
          ∃ t ∈ Metric.closedBall t₀ ε₁, p = (F s).arc i t := by
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hprojc : Continuous proj := by
    unfold proj
    fun_prop
  have hcd : Continuous fun z : ℝ × ℝ => deriv ((F z.2).arc i) z.1 :=
    (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s t => (F s).arc i t)
      (hF.contDiff_arc i)).continuous.comp (continuous_snd.prodMk continuous_fst)
  have hc : Continuous fun z : ℝ × ℝ =>
      σ * ((deriv ((F z.2).arc i) z.1).2.2 + q z.2 * (deriv ((F z.2).arc i) z.1).1) :=
    continuous_const.mul (hcd.snd.snd.add ((hq.comp continuous_snd).mul hcd.fst))
  obtain ⟨ε₁, ⟨hder, hε₁⟩, hε₁0⟩ := ((eventually_tube (t₀ := t₀) (R := fun s t =>
      0 < σ * ((deriv ((F s).arc i) t).2.2 + q s * (deriv ((F s).arc i) t).1)) fun s hs =>
    (hc.continuousAt (x := (t₀, s))).eventually (lt_mem_nhds (hpos s hs))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and self_mem_nhdsWithin |>.exists
  have hε₁0 : 0 < ε₁ := hε₁0
  -- the rest of the tangles keeps away from the vertical line through the end point
  have harc : ∀ i', ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      {z : ℝ × ℝ | i' = i → ε₁ ≤ dist z.2 t₀},
        r ≤ dist (proj ((F z.1).arc i' z.2)) (proj ((F 0).arc i t₀)) := by
    intro i'
    refine eventually_le ((isCompact_Icc.prod isCompact_Icc).inter_right ?_)
      ((hprojc.comp (hF.contDiff_arc i').continuous).dist continuous_const) ?_
    · by_cases hi : i' = i
      · simp only [hi, forall_const]
        exact isClosed_le continuous_const (continuous_snd.dist continuous_const)
      · simp [hi]
    · rintro ⟨s, t⟩ ⟨⟨-, ht⟩, hne⟩
      refine dist_pos.2 fun h => ?_
      rw [arc_end_eq hE i ht₀ 0 s] at h
      have e := eq_of_proj_eq_arc_end (F s) i ht₀ (Or.inl (mem_iUnion.2 ⟨i', t, ht, rfl⟩)) h
      obtain ⟨h1, h2⟩ := (F s).arc_injective i' i t ht t₀ ht₀' e
      have h3 := hne h1
      simp only [h2, dist_self] at h3
      exact absurd h3 (not_le.2 hε₁0)
  have hcirc : ∀ j, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      r ≤ dist (proj ((F z.1).circle j z.2)) (proj ((F 0).arc i t₀)) := by
    intro j
    refine eventually_le (isCompact_Icc.prod isCompact_Icc)
      ((hprojc.comp (hF.contDiff_circle j).continuous).dist continuous_const) ?_
    rintro ⟨s, t⟩ -
    refine dist_pos.2 fun h => ?_
    rw [arc_end_eq hE i ht₀ 0 s] at h
    have e := eq_of_proj_eq_arc_end (F s) i ht₀ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)) h
    exact (F s).arc_ne_circle i j t₀ ht₀' t e.symm
  obtain ⟨r, ⟨⟨hra, hrc⟩, hrh⟩, hr⟩ := ((eventually_all.2 harc).and (eventually_all.2 hcirc)).and
    (Ioc_mem_nhdsGT (F 0).height_pos) |>.and self_mem_nhdsWithin |>.exists
  refine ⟨ε₁, r, hε₁0, hε₁.2, hr, hrh.2, hder, fun s hs p hp hpr => ?_⟩
  have hpr := Metric.mem_ball.1 hpr
  rcases hp with hp | hp
  · obtain ⟨i', t, ht, rfl⟩ := mem_iUnion.1 hp
    by_cases h : i' = i → ε₁ ≤ dist t t₀
    · exact absurd hpr (not_lt.2 (hra i' (s, t) ⟨⟨hs, ht⟩, h⟩))
    · obtain ⟨hi, hlt⟩ := Classical.not_imp.1 h
      exact ⟨t, Metric.mem_closedBall.2 (not_le.1 hlt).le, by rw [hi]⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    refine absurd hpr (not_lt.2 ?_)
    have e : (F s).circle j t = (F s).circle j (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact (F s).circle_add_int j _ _
    rw [e]
    exact hrc j (s, Int.fract t) ⟨hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- The point `p` moved by the fraction `w` of the way to the line `x = x₀`, `y = 0`, along the
levels of the function `z + q x`. -/
private def pull (q x₀ w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + w * (x₀ - p.1), p.2.1 + w * (0 - p.2.1),
    p.2.2 + w * (p.2.2 + q * (p.1 - x₀) - p.2.2))

private theorem pull_zero (q x₀ : ℝ) (p : ℝ × ℝ × ℝ) : pull q x₀ 0 p = p := by
  simp [pull]

private theorem pull_eq_self {q x₀ w : ℝ} {p : ℝ × ℝ × ℝ} (h1 : p.1 = x₀) (h2 : p.2.1 = 0) :
    pull q x₀ w p = p := by
  ext <;> simp [pull, h1, h2]

private theorem combination_mem {a b c d w : ℝ} (ha : c < a ∧ a < d) (hb : c < b ∧ b < d)
    (hw : w ∈ Icc (0 : ℝ) 1) : c < a + w * (b - a) ∧ a + w * (b - a) < d :=
  (convex_Ioo c d).add_smul_sub_mem ha hb hw

private theorem contDiff_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q w : E → ℝ}
    {γ : E → ℝ × ℝ × ℝ} (x₀ : ℝ) (hq : ContDiff ℝ ∞ q) (hw : ContDiff ℝ ∞ w)
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun p => pull (q p) x₀ (w p) (γ p) := by
  have hx : ContDiff ℝ ∞ fun p => (γ p).1 := contDiff_fst.comp hγ
  have hy : ContDiff ℝ ∞ fun p => (γ p).2.1 := contDiff_fst.comp (contDiff_snd.comp hγ)
  have hz : ContDiff ℝ ∞ fun p => (γ p).2.2 := contDiff_snd.comp (contDiff_snd.comp hγ)
  exact (hx.add (hw.mul (contDiff_const.sub hx))).prodMk
    ((hy.add (hw.mul (contDiff_const.sub hy))).prodMk
      (hz.add (hw.mul ((hz.add (hq.mul (hx.sub contDiff_const))).sub hz))))

/-- The arc `i` of the tangle runs on the vertical line through its end point of parameter `t₀`, in
the plane `y = 0`, for the parameters of `[0, 1]` near `t₀`. -/
private def IsVerticalAt (T : TangleB k l) (i : Fin k) (t₀ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[Icc 0 1] t₀, (T.arc i t).1 = (T.arc i t₀).1 ∧ (T.arc i t).2.1 = 0

/-- The velocity of the arc `i` of the tangle is vertical for the parameters near `t₀`. -/
private def HasVerticalVelocity (T : TangleB k l) (i : Fin k) (t₀ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 t₀, (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0

/-- **One end point.**  An isotopy of plane diagrams is changed near one end point of one arc so
that this arc is vertical there at all times.  At the times `0` and `1`, when it is so already,
nothing changes. -/
private theorem exists_vertical_end (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, (F s).HasGenericProjection) (i : Fin k) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (h0 : IsVerticalAt (F 0) i t₀) (h1 : IsVerticalAt (F 1) i t₀) :
    ∃ G : ℝ → TangleB k l, IsSmoothFamily G ∧ HasFixedEnds G ∧
      (∀ s, (G s).HasGenericProjection) ∧ (∀ s, HasVerticalVelocity (G s) i t₀) ∧
      (∀ s j t₁, (t₁ = 0 ∨ t₁ = 1) → (j = i → t₁ ≠ t₀) →
        (G s).arc j =ᶠ[𝓝 t₁] (F (Real.smoothTransition s)).arc j) ∧
      ∀ s, s = 0 ∨ s = 1 → (G s).width = (F s).width ∧ (G s).height = (F s).height ∧
        (∀ j, EqOn ((G s).arc j) ((F s).arc j) (Icc 0 1)) ∧ (G s).circle = (F s).circle := by
  classical
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set e := (F 0).arc i t₀ with he
  have hes : ∀ s, (F s).arc i t₀ = e := fun s => arc_end_eq hE i ht₀ s 0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = inward (F 0) i t₀ := ⟨_, rfl⟩
  have hσs : ∀ s, σ = inward (F s) i t₀ := fun s => by rw [hσ, inward, inward, hes s]
  have hσ2 : σ * σ = 1 := by
    rw [hσ, inward]
    rcases ht₀ with rfl | rfl <;> split_ifs <;> norm_num
  -- the slope of the levels along which the arc is moved
  let q : ℝ → ℝ := fun s => σ * (deriv ((F s).arc i) t₀).1
  have hqs : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_fst.comp
    ((Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s t => (F s).arc i t)
      (hF.contDiff_arc i)).comp (contDiff_id.prodMk (contDiff_const (c := t₀)))))
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1,
      0 < σ * ((deriv ((F s).arc i) t₀).2.2 + q s * (deriv ((F s).arc i) t₀).1) := by
    intro s hs
    have hz := inward_mul_nonneg (F s) i ht₀
    rw [← hσs s] at hz
    have hne : proj (deriv ((F s).arc i) t₀) ≠ 0 :=
      (hg s hs).1 ((F s).arc i t₀, deriv ((F s).arc i) t₀) (Or.inl ⟨i, t₀, ht₀', rfl⟩)
    have e1 : σ * ((deriv ((F s).arc i) t₀).2.2 + q s * (deriv ((F s).arc i) t₀).1) =
        σ * (deriv ((F s).arc i) t₀).2.2 + (deriv ((F s).arc i) t₀).1 ^ 2 := by
      simp only [q]
      linear_combination (deriv ((F s).arc i) t₀).1 ^ 2 * hσ2
    rw [e1]
    by_cases hx : (deriv ((F s).arc i) t₀).1 = 0
    · have hz0 : σ * (deriv ((F s).arc i) t₀).2.2 ≠ 0 := by
        refine mul_ne_zero (fun h => by simp [h] at hσ2) fun h => hne (Prod.ext hx h)
      have := hz.lt_of_ne hz0.symm
      positivity
    · positivity
  obtain ⟨ε₁, r, hε₁0, hε₁2, hr, hrh, hder, honly⟩ :=
    exists_uniform_endChart hF hE i ht₀ hqs.continuous hpos
  have he0 : e ∈ endLines (F 0).width (F 0).height := endLines_mem (F 0) i ht₀
  have hey : e.2.1 = 0 := he0.2.2.1
  -- the part of the arc that is moved
  have hγ : Continuous fun z : ℝ × ℝ => (F z.2).arc i z.1 :=
    (hF.contDiff_arc i).continuous.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨ε, ⟨⟨⟨hnear, hv0⟩, hv1⟩, hεε₁⟩, hε⟩ := ((((eventually_tube (t₀ := t₀) (R := fun s t =>
      |((F s).arc i t).1 - e.1| < r ∧ |((F s).arc i t).2.2 - e.2.2| < r ∧
        |((F s).arc i t).2.2 + q s * (((F s).arc i t).1 - e.1) - e.2.2| < r) fun s hs => by
    have hc1 : Continuous fun z : ℝ × ℝ => |((F z.2).arc i z.1).1 - e.1| := by fun_prop
    have hc2 : Continuous fun z : ℝ × ℝ => |((F z.2).arc i z.1).2.2 - e.2.2| := by fun_prop
    have hc3 : Continuous fun z : ℝ × ℝ =>
        |((F z.2).arc i z.1).2.2 + q z.2 * (((F z.2).arc i z.1).1 - e.1) - e.2.2| :=
      ((hγ.snd.snd.add ((hqs.continuous.comp continuous_snd).mul
        (hγ.fst.sub continuous_const))).sub continuous_const).abs
    filter_upwards [(hc1.continuousAt (x := (t₀, s))).eventually (gt_mem_nhds (by simpa [hes])),
      (hc2.continuousAt (x := (t₀, s))).eventually (gt_mem_nhds (by simpa [hes])),
      (hc3.continuousAt (x := (t₀, s))).eventually (gt_mem_nhds (by simpa [hes]))] with z a b c
    exact ⟨a, b, c⟩).and (eventually_closedBall h0)).and (eventually_closedBall h1)).and
      (Ioo_mem_nhdsGT hε₁0)).and self_mem_nhdsWithin |>.exists
  have hε : 0 < ε := hε
  have hε₁ : ε < ε₁ := hεε₁.2
  let φ : ContDiffBump t₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hφs : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ0 : ∀ t, t ∉ Metric.closedBall t₀ ε → φ t = 0 := fun t ht =>
    φ.zero_of_le_dist (not_le.1 fun h => ht (Metric.mem_closedBall.2 h)).le
  have hsub : Metric.closedBall t₀ ε ⊆ Metric.closedBall t₀ ε₁ :=
    Metric.closedBall_subset_closedBall hε₁.le
  -- the levels
  let g : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ := fun s =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      q s • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hgp : ∀ s p, g s p = p.2.2 + q s * p.1 := fun s p => rfl
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun t => σ * g s ((F s).arc i t)) (Metric.closedBall t₀ ε₁) := by
    intro s hs
    have hd : ∀ t, HasDerivAt (fun t => σ * g s ((F s).arc i t))
        (σ * g s (deriv ((F s).arc i) t)) t := fun t =>
      ((g s).hasFDerivAt.comp_hasDerivAt t
        ((((F s).arc_contDiff i).differentiable (by simp)) t).hasDerivAt).const_mul σ
    refine strictMonoOn_of_deriv_pos (convex_closedBall t₀ ε₁)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hd t).deriv, hgp]
    exact hder s hs t (interior_subset ht)
  -- the heights of the levels of the points of the arc over the vertical line lie in the box
  have hlevel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Ioo (0 : ℝ) 1 →
      0 < ((F s).arc i t).2.2 + q s * (((F s).arc i t).1 - e.1) ∧
        ((F s).arc i t).2.2 + q s * (((F s).arc i t).1 - e.1) < (F 0).height := by
    intro s hs t ht ht01
    have hr3 := abs_lt.1 (hnear s hs t ht).2.2
    have hm := hmono s hs
    have ht₁ : t₀ ∈ Metric.closedBall t₀ ε₁ := Metric.mem_closedBall_self hε₁0.le
    have hlt : 0 < (if e.2.2 = 0 then (1 : ℝ) else -1) *
        (((F s).arc i t).2.2 + q s * (((F s).arc i t).1 - e.1) - e.2.2) := by
      have key : 0 < (1 - 2 * t₀) * (σ * g s ((F s).arc i t) - σ * g s ((F s).arc i t₀)) := by
        rcases ht₀ with rfl | rfl
        · linarith [hm ht₁ (hsub ht) ht01.1]
        · linarith [hm (hsub ht) ht₁ ht01.2]
      have h12 : (1 - 2 * t₀) * (1 - 2 * t₀) = 1 := by rcases ht₀ with rfl | rfl <;> norm_num
      rw [hgp, hgp, hes s, hσ, inward, ← he] at key
      refine lt_of_lt_of_eq key ?_
      linear_combination (if e.2.2 = 0 then (1 : ℝ) else -1) *
        (((F s).arc i t).2.2 + q s * (((F s).arc i t).1 - e.1) - e.2.2) * h12
    rcases he0.2.2.2 with h | h
    · rw [if_pos h] at hlt
      constructor <;> linarith [hr3.2]
    · rw [if_neg (by rw [h]; exact (F 0).height_pos.ne')] at hlt
      constructor <;> linarith [hr3.1]
  have hφfar : ∀ t₁ : ℝ, (t₁ = 0 ∨ t₁ = 1) → t₁ ≠ t₀ → ∀ᶠ t in 𝓝 t₁, φ t = 0 := by
    intro t₁ ht₁ hne
    have hd : dist t₁ t₀ = 1 := by
      rcases ht₀ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;> simp_all
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (show t₁ ∈ (Metric.closedBall t₀ ε)ᶜ from fun h => by
        linarith [Metric.mem_closedBall.1 h])] with t ht using hφ0 t ht
  have hstay : ∀ u t₁, (t₁ = 0 ∨ t₁ = 1) →
      pull (q u) e.1 (φ t₁) ((F u).arc i t₁) = (F u).arc i t₁ := by
    intro u t₁ ht₁
    by_cases h : t₁ = t₀
    · rw [h, hes u]
      exact pull_eq_self rfl hey
    · rw [(hφfar t₁ ht₁ h).self_of_nhds, pull_zero]
  have hex : ∀ s : ℝ, ∃ T' : TangleB k l, T'.width = (F (Real.smoothTransition s)).width ∧
      T'.height = (F (Real.smoothTransition s)).height ∧
      T'.arc = Function.update (F (Real.smoothTransition s)).arc i
        (fun t => pull (q (Real.smoothTransition s)) e.1 (φ t)
          ((F (Real.smoothTransition s)).arc i t)) ∧
      T'.circle = (F (Real.smoothTransition s)).circle ∧ T'.HasGenericProjection := by
    intro s
    obtain ⟨u, hu⟩ : ∃ u, u = Real.smoothTransition s := ⟨_, rfl⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := hu ▸ hρ s
    rw [← hu]
    have hφ1 : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun t => ⟨φ.nonneg, φ.le_one⟩
    refine exists_replaceArc (hg u hu01) i (α := fun t => pull (q u) e.1 (φ t) ((F u).arc i t))
      (contDiff_pull e.1 contDiff_const hφs ((F u).arc_contDiff i)) (g := g u)
      (J := Metric.closedBall t₀ ε) (J₁ := Metric.closedBall t₀ ε₁)
      (D := Metric.ball (proj e) r) (fun p p' h => ?_) Metric.isClosed_closedBall hsub
      (fun t ht => ?_) (fun t ht ht01 => ?_) (honly u hu01) (fun t => ?_) (fun t ht t' ht' h => ?_)
      (fun t ht h => ?_) (fun t ht ht01 => ?_) ?_ ?_
    · have h1 : (proj p).1 = (proj p').1 := congrArg Prod.fst h
      have h2 : (proj p).2 = (proj p').2 := congrArg Prod.snd h
      rw [hgp, hgp, show p.1 = p'.1 from h1, show p.2.2 = p'.2.2 from h2]
    · rw [hφ0 t ht, pull_zero]
    · obtain ⟨n1, n2, n3⟩ := hnear u hu01 t ht
      rw [abs_lt] at n1 n2 n3
      have c1 := combination_mem (a := ((F u).arc i t).1) (b := e.1) (c := e.1 - r) (d := e.1 + r)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hφ1 t)
      have c2 := combination_mem (a := ((F u).arc i t).2.2)
        (b := ((F u).arc i t).2.2 + q u * (((F u).arc i t).1 - e.1)) (c := e.2.2 - r)
        (d := e.2.2 + r) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hφ1 t)
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨lt_sub_iff_add_lt'.2 c1.1, sub_lt_iff_lt_add'.2 c1.2⟩,
        ⟨lt_sub_iff_add_lt'.2 c2.1, sub_lt_iff_lt_add'.2 c2.2⟩⟩
    · rw [hgp, hgp, pull]
      ring
    · exact (hmono u hu01).injOn ht ht' (congrArg (σ * ·) h)
    · have h' := hder u hu01 t ht
      rw [← hgp, h, mul_zero] at h'
      exact lt_irrefl _ h'
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (F u).arc_mem_openBox i t ht01
      have hl := hlevel u hu01 t ht ht01
      rw [← hF.2.1 u] at hl
      have c1 := combination_mem ⟨b1, b2⟩ ⟨he0.1, (hF.1 u).symm ▸ he0.2.1⟩ (hφ1 t)
      have c2 := combination_mem ⟨b3, b4⟩ ⟨neg_one_lt_zero, zero_lt_one⟩ (hφ1 t)
      have c3 := combination_mem ⟨b5, b6⟩ hl (hφ1 t)
      exact ⟨c1.1, c1.2, c2.1, c2.2, c3.1, c3.2⟩
    · exact hstay u 0 (Or.inl rfl)
    · exact hstay u 1 (Or.inr rfl)
  choose G hGw hGh hGa hGc hGg using hex
  have hGi : ∀ s t, (G s).arc i t = pull (q (Real.smoothTransition s)) e.1 (φ t)
      ((F (Real.smoothTransition s)).arc i t) := fun s t => by
    rw [hGa, Function.update_self]
  have hGne : ∀ s j, j ≠ i → (G s).arc j = (F (Real.smoothTransition s)).arc j :=
    fun s j hj => by rw [hGa, Function.update_of_ne hj]
  -- at an end point nothing moves
  have hend : ∀ s j t₁, (t₁ = 0 ∨ t₁ = 1) →
      (G s).arc j t₁ = (F (Real.smoothTransition s)).arc j t₁ := by
    intro s j t₁ ht₁
    by_cases hj : j = i
    · rw [hj, hGi, hstay _ t₁ ht₁]
    · rw [hGne s j hj]
  refine ⟨G, ?_, ?_, hGg, fun s => ?_, fun s j t₁ ht₁ hj => ?_, fun s hs => ?_⟩
  · refine IsSmoothFamily.of_forall (fun s => ?_) (fun s => ?_) (fun j => ?_) (fun j => ?_)
    · rw [hGw, hGw, hF.1, hF.1 (Real.smoothTransition 0)]
    · rw [hGh, hGh, hF.2.1, hF.2.1 (Real.smoothTransition 0)]
    · have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F (Real.smoothTransition p.1)).arc j p.2 :=
        (hF.contDiff_arc j).comp
          ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
      by_cases hj : j = i
      · subst hj
        simp only [hGi]
        exact contDiff_pull e.1 (hqs.comp (Real.smoothTransition.contDiff.comp contDiff_fst))
          (hφs.comp contDiff_snd) hm
      · simpa only [hGne _ j hj] using hm
    · simp only [hGc]
      exact (hF.contDiff_circle j).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · refine HasFixedEnds.of_forall (fun s j => ?_) (fun s j => ?_)
    · rw [hend s j 0 (Or.inl rfl), hend 0 j 0 (Or.inl rfl)]
      exact hE.arc_zero _ _ j
    · rw [hend s j 1 (Or.inr rfl), hend 0 j 1 (Or.inr rfl)]
      exact hE.arc_one _ _ j
  · have hφ1 : ∀ᶠ t in 𝓝 t₀, φ t = 1 := φ.eventuallyEq_one
    refine hφ1.eventually_nhds.mono fun t ht => ?_
    have hd := (((G s).arc_contDiff i).differentiable (by simp) t).hasDerivAt
    have h1 : (fun t => ((G s).arc i t).1) =ᶠ[𝓝 t] fun _ => e.1 := by
      filter_upwards [ht] with t ht
      simp [hGi, ht, pull]
    have h2 : (fun t => ((G s).arc i t).2.1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [ht] with t ht
      simp [hGi, ht, pull]
    have d1 : HasDerivAt (fun t => ((G s).arc i t).1) (deriv ((G s).arc i) t).1 t := hd.fst
    have d2 : HasDerivAt (fun t => ((G s).arc i t).2.1) (deriv ((G s).arc i) t).2.1 t := hd.snd.fst
    exact ⟨d1.unique ((hasDerivAt_const t e.1).congr_of_eventuallyEq h1),
      d2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2)⟩
  · by_cases hji : j = i
    · subst hji
      filter_upwards [hφfar t₁ ht₁ (hj rfl)] with t ht
      rw [hGi, ht, pull_zero]
    · rw [hGne s j hji]
  · have hs' : Real.smoothTransition s = s := by
      rcases hs with rfl | rfl
      exacts [Real.smoothTransition.zero, Real.smoothTransition.one]
    refine ⟨by rw [hGw, hs'], by rw [hGh, hs'], fun j t ht => ?_, by rw [hGc, hs']⟩
    by_cases hj : j = i
    · rw [hj, hGi, hs']
      by_cases htJ : t ∈ Metric.closedBall t₀ ε
      · have hv : ((F s).arc i t).1 = e.1 ∧ ((F s).arc i t).2.1 = 0 := by
          rw [← hes s]
          rcases hs with rfl | rfl
          exacts [hv0 t htJ ht, hv1 t htJ ht]
        exact pull_eq_self hv.1 hv.2
      · rw [hφ0 t htJ, pull_zero]
    · rw [hGne s j hj, hs']

end

private theorem isVerticalAt_of_hasVerticalEnds {T T' : TangleB k l} (hT : T.HasVerticalEnds)
    {i : Fin k} (h : EqOn (T'.arc i) (T.arc i) (Icc 0 1)) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    IsVerticalAt T' i t₀ := by
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  obtain ⟨δ, hδ, hδ0⟩ := (hT.eventually_arc_eq.and self_mem_nhdsWithin).exists
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2
    ⟨2 * δ, mul_pos two_pos hδ0, fun t ht ht01 => ?_⟩)
  rw [h ht01, h ht₀']
  exact hδ i t₀ ht₀ t ht01 ht.le

private theorem hasVerticalEnds_of_hasVerticalVelocity {T : TangleB k l}
    (h : ∀ i t₀, (t₀ = 0 ∨ t₀ = 1) → HasVerticalVelocity T i t₀) : T.HasVerticalEnds := by
  intro i
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1 (h i 0 (Or.inl rfl))
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (h i 1 (Or.inr rfl))
  have hm : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  refine ⟨min ε₀ ε₁ / 2, half_pos hm, fun t ht => ?_⟩
  rcases ht with ht | ht
  · refine h0 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left ε₀ ε₁]
  · refine h1 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε₀ ε₁]

end VerticalFamily

open VerticalFamily in
/-- **Vertical ends in isotopies of plane diagrams.**  Let the arcs of the first and of the last
tangle of an isotopy of plane diagrams be vertical near their end points.  Then there is an isotopy
of plane diagrams between tangles with the same images, all of whose members have such arcs. -/
theorem exists_vertical_family {F : ℝ → TangleB k l} (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, (F s).HasGenericProjection) (h0 : (F 0).HasVerticalEnds)
    (h1 : (F 1).HasVerticalEnds) :
    ∃ G : ℝ → TangleB k l, IsSmoothFamily G ∧ HasFixedEnds G ∧
      (∀ s, (G s).HasGenericProjection) ∧ (∀ s, (G s).HasVerticalEnds) ∧
      ∀ s, s = 0 ∨ s = 1 → (G s).width = (F s).width ∧ (G s).height = (F s).height ∧
        (G s).carrier = (F s).carrier := by
  classical
  -- the end points are treated one after the other
  have key : ∀ S : Finset (Fin k × Bool), ∃ G : ℝ → TangleB k l, IsSmoothFamily G ∧
      HasFixedEnds G ∧ (∀ s ∈ Icc (0 : ℝ) 1, (G s).HasGenericProjection) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ e ∈ S, HasVerticalVelocity (G s) e.1 (if e.2 then 1 else 0)) ∧
      ∀ s, s = 0 ∨ s = 1 → (G s).width = (F s).width ∧ (G s).height = (F s).height ∧
        (∀ j, EqOn ((G s).arc j) ((F s).arc j) (Icc 0 1)) ∧ (G s).circle = (F s).circle := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨F, hF, hE, hg, fun s _ e he => absurd he (Finset.notMem_empty e),
        fun s _ => ⟨rfl, rfl, fun j => eqOn_refl _ _, rfl⟩⟩
    | insert e S _ ih =>
      obtain ⟨G, hG, hGE, hGg, hGv, hGs⟩ := ih
      have ht : ∀ b : Bool, (if b then (1 : ℝ) else 0) = 0 ∨ (if b then (1 : ℝ) else 0) = 1 := by
        rintro (_ | _) <;> simp
      obtain ⟨G', hG', hGE', hGg', hGv', hne, hGs'⟩ :=
        exists_vertical_end hG hGE hGg e.1 (ht e.2)
          (isVerticalAt_of_hasVerticalEnds h0 ((hGs 0 (Or.inl rfl)).2.2.1 e.1) (ht e.2))
          (isVerticalAt_of_hasVerticalEnds h1 ((hGs 1 (Or.inr rfl)).2.2.1 e.1) (ht e.2))
      refine ⟨G', hG', hGE', fun s _ => hGg' s, fun s _ e' he' => ?_, fun s hs => ?_⟩
      · by_cases h : e' = e
        · rw [h]
          exact hGv' s
        · have hn := hne s e'.1 _ (ht e'.2) fun h1 h2 => h (Prod.ext h1 (by
            cases h3 : e'.2 <;> cases h4 : e.2 <;> simp_all))
          filter_upwards [hn.deriv, hGv _ ⟨Real.smoothTransition.nonneg s,
            Real.smoothTransition.le_one s⟩ e' ((Finset.mem_insert.1 he').resolve_left h)]
            with t e1 e2
          rwa [e1]
      · obtain ⟨a1, a2, a3, a4⟩ := hGs' s hs
        obtain ⟨b1, b2, b3, b4⟩ := hGs s hs
        exact ⟨a1.trans b1, a2.trans b2, fun j => (a3 j).trans (b3 j), a4.trans b4⟩
  obtain ⟨G, hG, hGE, hGg, hGv, hGs⟩ := key Finset.univ
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun s => G (Real.smoothTransition s), hG.comp Real.smoothTransition.contDiff,
    hGE.comp _, fun s => hGg _ (hρ s), fun s => hasVerticalEnds_of_hasVerticalVelocity
      fun i t₀ ht₀ => ?_, fun s hs => ?_⟩
  · rcases ht₀ with rfl | rfl
    · simpa using hGv _ (hρ s) (i, false) (Finset.mem_univ _)
    · simpa using hGv _ (hρ s) (i, true) (Finset.mem_univ _)
  · have hs' : Real.smoothTransition s = s := by
      rcases hs with rfl | rfl
      exacts [Real.smoothTransition.zero, Real.smoothTransition.one]
    obtain ⟨a1, a2, a3, a4⟩ := hGs s hs
    simp only [hs']
    exact ⟨a1, a2, by simp only [carrier, a4, fun j => (a3 j).image_eq]⟩

end Published3.Links
