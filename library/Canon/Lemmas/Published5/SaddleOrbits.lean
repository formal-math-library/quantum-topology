/-
Orbits near a critical point of index two.
-/
import Canon.Lemmas.Manifold.HandleOrderModels
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Orbits near a saddle

In a chart in which a field is linear its integral curves are the curves of the linear flow, as long
as these stay in the chart.  Near a critical point of index two the linear flow contracts one plane
and expands the other.
-/

open Filter Set Metric Export.Manifold Export.Manifold.DiagQuadratic Manifold Manifold.HandleModels
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.Saddle

/-- A function that grows at each of its zeros is positive after each point where it is not
negative. -/
theorem pos_of_growing {u : ℝ → ℝ} (hc : Continuous u) (hu : ∀ t, u t = 0 → 0 < deriv u t) {a b : ℝ}
    (ha : 0 ≤ u a) (hab : a < b) : 0 < u b := by
  have hsub : Icc a b ⊆ {t | 0 ≤ u t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_le continuous_const hc).inter isClosed_Icc) ha fun t ht => ?_
    have h0 : 0 ≤ u t := ht.1
    rcases h0.eq_or_lt with h | h
    · have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos (hu t h.symm) h.symm
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs'
      rw [sign_pos (sub_pos.2 hs')] at hs
      exact (sign_eq_one_iff.1 hs).le
    · exact nhdsWithin_le_nhds (((hc.tendsto t).eventually (lt_mem_nhds h)).mono fun s hs => hs.le)
  refine lt_of_le_of_ne (hsub (right_mem_Icc.2 hab.le)) fun h => ?_
  have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos (hu b h.symm) h.symm
  have h2 : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨s, hs, hs'⟩ := (h2.and (nhdsWithin_le_nhds h1)).exists
  rw [sign_neg (sub_neg.2 hs.2)] at hs'
  exact absurd (hsub ⟨hs.1.le, hs.2.le⟩) (not_le.2 (sign_eq_neg_one_iff.1 hs'))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  {X : ∀ x : M, TangentSpace (𝓡 4) x} {e : OpenPartialHomeomorph M E4} {w : Fin 4 → ℝ}

/-- The curves of the linear flow in the chart are integral curves. -/
theorem isMIntegralCurveOn_symm (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (hX : ∀ x ∈ e.source, (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (X x)) = grad w (e x)) {y : E4}
    {s : Set ℝ} (hs : ∀ t ∈ s, quadFlow w t y ∈ e.target) :
    IsMIntegralCurveOn (fun t => e.symm (quadFlow w t y)) X s := by
  intro t ht
  have hd : e.MDifferentiable (𝓡 4) (𝓡 4) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hz := hs t ht
  have hq : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t => quadFlow w t y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (grad w (quadFlow w t y))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_quadFlow w y t).hasFDerivAt
  have h := ((hd.mdifferentiableAt_symm hz).hasMFDerivAt.comp t hq).hasMFDerivWithinAt (s := s)
  refine h.congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
  have hx := e.map_target hz
  have h1 := hX _ hx
  rw [e.right_inv hz] at h1
  have h2 := DFunLike.congr_fun (hd.symm_comp_deriv hx) (X (e.symm (quadFlow w t y)))
  have h3 : (show E4 from mfderiv (𝓡 4) (𝓡 4) e.symm (quadFlow w t y)
      (grad w (quadFlow w t y))) = (show E4 from X (e.symm (quadFlow w t y))) := by
    rw [← h1]
    refine Eq.trans ?_ h2
    show (show E4 from mfderiv (𝓡 4) (𝓡 4) e.symm (quadFlow w t y) _) =
      (show E4 from mfderiv (𝓡 4) (𝓡 4) e.symm (e (e.symm (quadFlow w t y))) _)
    rw [e.right_inv hz]
    rfl
  show (show E4 from mfderiv (𝓡 4) (𝓡 4) e.symm (quadFlow w t y)
      ((show ℝ from r) • grad w (quadFlow w t y))) =
    (show ℝ from r) • (show E4 from X (e.symm (quadFlow w t y)))
  rw [← h3]
  exact map_smul (mfderiv (𝓡 4) (𝓡 4) e.symm (quadFlow w t y)) (show ℝ from r)
    (grad w (quadFlow w t y))

/-- An integral curve through a point of the chart follows the linear flow as long as this stays in
the chart. -/
theorem apply_add_eq_of_Ioo [IsManifold (𝓡 4) ∞ M] [T2Space M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (hX : ∀ x ∈ e.source, (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (X x)) = grad w (e x))
    (hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) {y : E4} {r a b : ℝ} (h0 : γ r = e.symm y)
    (ha : a < 0) (hb : 0 < b) (hs : ∀ t ∈ Ioo a b, quadFlow w t y ∈ e.target) {t : ℝ}
    (ht : t ∈ Ioo a b) : γ (r + t) = e.symm (quadFlow w t y) := by
  have h1 : IsMIntegralCurveOn (fun t => γ (t + r)) X (Ioo a b) :=
    (hγ.comp_add r).isMIntegralCurveOn _
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨ha, hb⟩
    (hXs.of_le (by simp)) h1 (isMIntegralCurveOn_symm he hX hs) (by simpa using h0) ht
  rw [add_comm]
  exact h

theorem continuous_quadFlow {n : ℕ} (w : Fin n → ℝ) (y : En n) :
    Continuous fun t => quadFlow w t y :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_quadFlow w y t).continuousAt

theorem apply_add_eq [IsManifold (𝓡 4) ∞ M] [T2Space M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (hX : ∀ x ∈ e.source, (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (X x)) = grad w (e x))
    (hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) {y : E4} {r t : ℝ} (h0 : γ r = e.symm y)
    (hs : ∀ s ∈ uIcc 0 t, quadFlow w s y ∈ e.target) : γ (r + t) = e.symm (quadFlow w t y) := by
  have hU : IsOpen ((fun t => quadFlow w t y) ⁻¹' e.target) :=
    e.open_target.preimage (continuous_quadFlow w y)
  obtain ⟨ε₁, h1, hε₁⟩ := Metric.isOpen_iff.1 hU 0 (hs 0 left_mem_uIcc)
  obtain ⟨ε₂, h2, hε₂⟩ := Metric.isOpen_iff.1 hU t (hs t right_mem_uIcc)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min h1 h2
  have hm0 : min 0 t ≤ 0 := min_le_left 0 t
  have hM0 : 0 ≤ max 0 t := le_max_left 0 t
  refine apply_add_eq_of_Ioo he hX hXs hγ h0 (a := min 0 t - ε) (b := max 0 t + ε) (by linarith)
    (by linarith) (fun s hs' => ?_) ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  by_cases hin : s ∈ uIcc 0 t
  · exact hs s hin
  rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at hin
  have hcases : |s| < ε ∨ |s - t| < ε := by
    rcases le_total 0 t with h | h
    · rw [min_eq_left h, max_eq_right h] at hs' hin
      rcases hin with hin | hin
      · exact Or.inl (abs_lt.2 ⟨by linarith [hs'.1], by linarith⟩)
      · exact Or.inr (abs_lt.2 ⟨by linarith, by linarith [hs'.2]⟩)
    · rw [min_eq_right h, max_eq_left h] at hs' hin
      rcases hin with hin | hin
      · exact Or.inr (abs_lt.2 ⟨by linarith [hs'.1], by linarith⟩)
      · exact Or.inl (abs_lt.2 ⟨by linarith, by linarith [hs'.2]⟩)
  rcases hcases with h | h
  · exact hε₁ (by rw [mem_ball, Real.dist_eq, sub_zero]; exact h.trans_le (min_le_left _ _))
  · exact hε₂ (by rw [mem_ball, Real.dist_eq]; exact h.trans_le (min_le_right _ _))

/-! ### The linear flow of a saddle -/

/-- The signs of a saddle with two contracting and two expanding directions. -/
def sgn : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The square of the length in the contracting plane. -/
def low (y : E4) : ℝ := y 0 ^ 2 + y 1 ^ 2

/-- The square of the length in the expanding plane. -/
def high (y : E4) : ℝ := y 2 ^ 2 + y 3 ^ 2

theorem low_nonneg (y : E4) : 0 ≤ low y := by unfold low; positivity

theorem high_nonneg (y : E4) : 0 ≤ high y := by unfold high; positivity

theorem norm_sq_eq (y : E4) : ‖y‖ ^ 2 = low y + high y := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, low, high]
  ring

theorem grad_sgn (y : E4) : grad sgn y = !₂[-2 * y 0, -2 * y 1, 2 * y 2, 2 * y 3] := by
  ext i
  fin_cases i <;> simp [sgn]

theorem quadFlow_sgn (t : ℝ) (y : E4) : quadFlow sgn t y =
    !₂[Real.exp (-(2 * t)) * y 0, Real.exp (-(2 * t)) * y 1, Real.exp (2 * t) * y 2,
      Real.exp (2 * t) * y 3] := by
  ext i
  fin_cases i <;> simp [sgn, quadFlow]

theorem low_quadFlow (t : ℝ) (y : E4) : low (quadFlow sgn t y) = Real.exp (-(4 * t)) * low y := by
  have h : Real.exp (-(4 * t)) = Real.exp (-(2 * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [quadFlow_sgn, low, low, h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem high_quadFlow (t : ℝ) (y : E4) : high (quadFlow sgn t y) = Real.exp (4 * t) * high y := by
  have h : Real.exp (4 * t) = Real.exp (2 * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [quadFlow_sgn, high, high, h]
  simp only [Matrix.cons_val]
  ring

/-- Between the times `0` and `t` the point stays in the ball of radius `R` if it is there for a
point with the larger of the two lengths in each plane. -/
theorem quadFlow_mem_closedBall {y : E4} {t R : ℝ} (hR : 0 ≤ R)
    (h : max (low y) (Real.exp (-(4 * t)) * low y) + max (high y) (Real.exp (4 * t) * high y) ≤
      R ^ 2) {s : ℝ} (hs : s ∈ uIcc 0 t) : quadFlow sgn s y ∈ closedBall 0 R := by
  rw [mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ hR
  rw [norm_sq_eq, low_quadFlow, high_quadFlow]
  refine le_trans (add_le_add ?_ ?_) h
  · rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      refine le_max_of_le_left (mul_le_of_le_one_left (low_nonneg y) ?_)
      exact Real.exp_le_one_iff.2 (by linarith [hs.1])
    · rw [uIcc_of_ge ht] at hs
      refine le_max_of_le_right (mul_le_mul_of_nonneg_right ?_ (low_nonneg y))
      exact Real.exp_le_exp.2 (by linarith [hs.1])
  · rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      refine le_max_of_le_right (mul_le_mul_of_nonneg_right ?_ (high_nonneg y))
      exact Real.exp_le_exp.2 (by linarith [hs.2])
    · rw [uIcc_of_ge ht] at hs
      refine le_max_of_le_left (mul_le_of_le_one_left (high_nonneg y) ?_)
      exact Real.exp_le_one_iff.2 (by linarith [hs.2])

/-! ### Orbits into a saddle -/

/-- The chart `e` is centred at `p` and shows there a saddle with two contracting and two expanding
directions: the function `f` and the field `X` have their normal forms. -/
def IsSaddleChart (f : M → ℝ) (X : ∀ x : M, TangentSpace (𝓡 4) x) (p : M)
    (e : OpenPartialHomeomorph M E4) : Prop :=
  e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ p ∈ e.source ∧ e p = 0 ∧
    ∀ x ∈ e.source, f x = f p - e x 0 ^ 2 - e x 1 ^ 2 + e x 2 ^ 2 + e x 3 ^ 2 ∧
      mfderiv (𝓡 4) (𝓡 4) e x (X x) = !₂[-2 * e x 0, -2 * e x 1, 2 * e x 2, 2 * e x 3]

variable {f : M → ℝ} {p : M} {R : ℝ} {γ : ℝ → M}

theorem IsSaddleChart.mfderiv_eq (h : IsSaddleChart f X p e) :
    ∀ x ∈ e.source, (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (X x)) = grad sgn (e x) :=
  fun x hx => (h.2.2.2 x hx).2.trans (grad_sgn _).symm

theorem IsSaddleChart.apply_symm (h : IsSaddleChart f X p e) {y : E4} (hy : y ∈ e.target) :
    f (e.symm y) = f p - low y + high y := by
  rw [(h.2.2.2 _ (e.map_target hy)).1, e.right_inv hy, low, high]
  ring

theorem IsSaddleChart.symm_zero (h : IsSaddleChart f X p e) : e.symm 0 = p := by
  rw [← h.2.2.1, e.left_inv h.2.1]

variable [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- An orbit through a point of the contracting plane tends to the saddle. -/
theorem IsSaddleChart.tendsto (h : IsSaddleChart f X p e)
    (hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hR : 0 < R) (hball : closedBall 0 R ⊆ e.target) (hγ : IsMIntegralCurve γ X) {r : ℝ} {y : E4}
    (h0 : γ r = e.symm y) (hy : low y ≤ R ^ 2) (hy' : high y = 0) : Tendsto γ atTop (𝓝 p) := by
  have h1 : ∀ t, 0 ≤ t → γ (r + t) = e.symm (quadFlow sgn t y) := fun t ht =>
    apply_add_eq h.1 h.mfderiv_eq hXs hγ h0 fun s hs => hball (quadFlow_mem_closedBall hR.le (by
      rw [hy', mul_zero, max_self, add_zero, max_eq_left]
      · exact hy
      · exact mul_le_of_le_one_left (low_nonneg y) (Real.exp_le_one_iff.2 (by linarith))) hs)
  have h2 : Tendsto (fun t => quadFlow sgn t y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun t : ℝ => Real.exp (-(4 * t)) * low y) atTop (𝓝 0) := by
      have h4 : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_id)
      simpa using h4.mul_const (low y)
    have h5 := h3.sqrt
    rw [Real.sqrt_zero] at h5
    refine h5.congr fun t => ?_
    rw [← low_quadFlow, ← add_zero (low _), ← mul_zero (Real.exp (4 * t)), ← hy',
      ← high_quadFlow, ← norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have h3 := (e.continuousAt_symm (hball (mem_closedBall_self hR.le))).tendsto.comp h2
  rw [h.symm_zero] at h3
  have h4 : Tendsto (fun t => γ (r + t)) atTop (𝓝 p) :=
    h3.congr' (eventually_atTop.2 ⟨0, fun t ht => (h1 t ht).symm⟩)
  exact (h4.comp (tendsto_atTop_add_const_right atTop (-r) tendsto_id)).congr fun t => by
    simp

/-- An orbit that tends to the saddle reaches the contracting plane: there it meets each circle
about the saddle, unless it rests. -/
theorem IsSaddleChart.exists_apply_eq (h : IsSaddleChart f X p e)
    (hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hR : 0 < R) (hball : closedBall 0 R ⊆ e.target) (hγ : IsMIntegralCurve γ X)
    (hlim : Tendsto γ atTop (𝓝 p)) (hne : ∀ r, γ r ≠ p) {c : ℝ} (hc : 0 < c) (hcR : c ≤ R) :
    ∃ r y, γ r = e.symm y ∧ high y = 0 ∧ low y = c ^ 2 := by
  have hsrc : ∀ᶠ t in atTop, γ t ∈ e.source ∧ ‖e (γ t)‖ < c / 2 := by
    have h1 := hlim.eventually (e.open_source.mem_nhds h.2.1)
    have h2 := ((e.continuousAt h.2.1).tendsto.comp hlim).norm
    rw [h.2.2.1, norm_zero] at h2
    exact h1.and (h2.eventually (gt_mem_nhds (half_pos hc)))
  obtain ⟨r, hr⟩ := eventually_atTop.1 hsrc
  set y := e (γ r) with hy
  have h0 : γ r = e.symm y := (e.left_inv (hr r le_rfl).1).symm
  have hn : ‖y‖ ^ 2 < (c / 2) ^ 2 := by
    have := (hr r le_rfl).2
    nlinarith [norm_nonneg y]
  rw [norm_sq_eq] at hn
  have hlow := low_nonneg y
  have hhigh := high_nonneg y
  have hcR' : c ^ 2 ≤ R ^ 2 := by nlinarith
  have hhigh0 : high y = 0 := by
    by_contra hne0
    have hpos : 0 < high y := lt_of_le_of_ne hhigh (Ne.symm hne0)
    set t := Real.log ((c / 2) ^ 2 / high y) / 4
    have hexp : Real.exp (4 * t) * high y = (c / 2) ^ 2 := by
      rw [show 4 * t = Real.log ((c / 2) ^ 2 / high y) by ring, Real.exp_log (by positivity)]
      field_simp
    have ht : 0 ≤ t := by
      refine div_nonneg (Real.log_nonneg ((one_le_div hpos).2 (by linarith))) (by norm_num)
    have h1 := apply_add_eq h.1 h.mfderiv_eq hXs hγ h0 (t := t) fun s hs =>
      hball (quadFlow_mem_closedBall hR.le (by
        rw [hexp, max_eq_left (mul_le_of_le_one_left hlow (Real.exp_le_one_iff.2 (by linarith))),
          max_eq_right (by linarith)]
        nlinarith) hs)
    have hmem : quadFlow sgn t y ∈ e.target := hball (by
      refine quadFlow_mem_closedBall hR.le (t := t) ?_ right_mem_uIcc
      rw [hexp, max_eq_left (mul_le_of_le_one_left hlow (Real.exp_le_one_iff.2 (by linarith))),
        max_eq_right (by linarith)]
      nlinarith)
    have h2 := (hr (r + t) (by linarith)).2
    rw [h1, e.right_inv hmem] at h2
    have h3 : (c / 2) ^ 2 ≤ ‖quadFlow sgn t y‖ ^ 2 := by
      rw [norm_sq_eq, high_quadFlow, hexp]
      linarith [low_nonneg (quadFlow sgn t y)]
    nlinarith [norm_nonneg (quadFlow sgn t y)]
  have hlow0 : 0 < low y := by
    refine lt_of_le_of_ne hlow fun h1 => hne r ?_
    have h2 : y = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_eq, ← h1, hhigh0, add_zero]
    rw [h0, h2, h.symm_zero]
  set t := -(Real.log (c ^ 2 / low y) / 4)
  have hexp : Real.exp (-(4 * t)) * low y = c ^ 2 := by
    rw [show -(4 * t) = Real.log (c ^ 2 / low y) by ring, Real.exp_log (by positivity)]
    field_simp
  refine ⟨r + t, quadFlow sgn t y, apply_add_eq h.1 h.mfderiv_eq hXs hγ h0 fun s hs =>
    hball (quadFlow_mem_closedBall hR.le ?_ hs), ?_, ?_⟩
  · rw [hexp, hhigh0, mul_zero, max_self, add_zero]
    exact max_le (by nlinarith) hcR'
  · rw [high_quadFlow, hhigh0, mul_zero]
  · rw [low_quadFlow, hexp]

end Published5.Saddle
