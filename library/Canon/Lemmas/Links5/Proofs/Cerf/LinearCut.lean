/-
Functions on a four-manifold made linear at a regular zero.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.BirthTransport
import Canon.Manifold.Morse

/-!
# Functions made linear at a regular zero

A function which has the sign of the first coordinate of a chart, and a regular zero at the centre,
can be changed near the centre into a positive multiple of this coordinate.  The signs are kept and
no critical point arises.

## Main results

* `Links5.Cerf.exists_linear_cut`: the changed function.
-/

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- A function with the sign of the first coordinate rises along it at a regular zero. -/
theorem pos_of_sign_eq {g : EuclideanSpace ℝ (Fin 4) → ℝ} {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L 0) (hL : L ≠ 0)
    (hneg : ∀ᶠ y : EuclideanSpace ℝ (Fin 4) in 𝓝 0, g y < 0 ↔ y 0 < 0)
    (hzero : ∀ᶠ y : EuclideanSpace ℝ (Fin 4) in 𝓝 0, g y = 0 ↔ y 0 = 0) :
    0 < L (EuclideanSpace.single 0 1) := by
  set e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₀
  have hline : ∀ v, HasDerivAt (fun t : ℝ => g (t • v)) (L v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hg) h1
  have htend (v : EuclideanSpace ℝ (Fin 4)) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => t • v := by fun_prop
    simpa using this.tendsto 0
  have h0 : g 0 = 0 := hzero.self_of_nhds.2 rfl
  -- it vanishes where the coordinate does
  have hker : ∀ v : EuclideanSpace ℝ (Fin 4), v 0 = 0 → L v = 0 := fun v hv => by
    have h1 : (fun t : ℝ => g (t • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(htend v).eventually hzero] with t ht
      exact ht.2 (by simp [hv])
    exact (hline v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h1)
  have hge : 0 ≤ L e₀ := by
    refine ge_of_tendsto (hline e₀).tendsto_slope_zero_right ?_
    filter_upwards [nhdsWithin_le_nhds ((htend e₀).eventually hneg), self_mem_nhdsWithin] with t ht
      (htp : 0 < t)
    have h2 : 0 ≤ g (t • e₀) := not_lt.1 fun h => by
      have := ht.1 h
      simp only [he₀, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at this
      exact htp.not_gt this
    simpa [h0] using mul_nonneg (inv_nonneg.2 htp.le) h2
  refine lt_of_le_of_ne hge fun h => hL (ContinuousLinearMap.ext fun v => ?_)
  have h1 := hker (v - v 0 • e₀) (by simp [he₀])
  rw [map_sub, map_smul, ← h, smul_zero, sub_zero] at h1
  exact h1

/-- The cut-off which is `1` on the ball of radius `ε` and `0` outside the ball of radius `√2 ε`. -/
def ballCutoff (ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.smoothTransition (2 - ‖y‖ ^ 2 / ε ^ 2)

/-- The cut-off is smooth. -/
theorem contDiff_ballCutoff (ε : ℝ) : ContDiff ℝ ∞ (ballCutoff ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

/-- The cut-off falls away from the centre, with a bounded rate. -/
theorem fderiv_ballCutoff {ε : ℝ} (hε : 0 < ε) (y : EuclideanSpace ℝ (Fin 4)) :
    ∃ c : ℝ, 0 ≤ c ∧ c * ‖y‖ ≤ 6 / ε ∧
      ∀ i, fderiv ℝ (ballCutoff ε) y (EuclideanSpace.single i 1) = -(c * y i) := by
  set u : EuclideanSpace ℝ (Fin 4) → ℝ := fun y => 2 - ‖y‖ ^ 2 / ε ^ 2 with hudef
  have hu : HasFDerivAt u (-((2 / ε ^ 2) • innerSL ℝ y)) y := by
    have h1 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.mul_const ((ε ^ 2)⁻¹)).const_sub 2
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun z => by simp [u, div_eq_mul_inv])
    ext v
    simp [div_eq_mul_inv]
    ring
  have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u y)) (u y) :=
    (Real.smoothTransition.contDiff (n := 1).differentiable (by simp) _).hasDerivAt
  have hS0 : 0 ≤ deriv Real.smoothTransition (u y) := Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨deriv Real.smoothTransition (u y) * (2 / ε ^ 2), by positivity, ?_, fun i => ?_⟩
  · rcases le_or_gt (u y) 0 with h | h
    · have hmin : IsLocalMin Real.smoothTransition (u y) := .of_forall fun t => by
        rw [Real.smoothTransition.zero_of_nonpos h]
        exact Real.smoothTransition.nonneg t
      rw [hmin.deriv_eq_zero]
      simp only [zero_mul]
      positivity
    · have h1 : ‖y‖ ≤ 3 / 2 * ε := by
        rw [hudef, sub_pos, div_lt_iff₀ (by positivity)] at h
        nlinarith [norm_nonneg y]
      calc deriv Real.smoothTransition (u y) * (2 / ε ^ 2) * ‖y‖
          ≤ 2 * (2 / ε ^ 2) * (3 / 2 * ε) := by
            gcongr
            exact deriv_smoothTransition_le_two _
        _ = 6 / ε := by field_simp; norm_num
  · have h2 : HasFDerivAt (ballCutoff ε) _ y := hS.comp_hasFDerivAt y hu
    rw [h2.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}

omit [T2Space M] in
/-- The critical points of a function in a chart. -/
theorem isCriticalPoint_symm_iff (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {y} (hy : y ∈ Φ.target) :
    Manifold.IsCriticalPoint (𝓡 4) h (Φ.symm y) ↔ fderiv ℝ (h ∘ Φ.symm) y = 0 := by
  have := isCriticalPoint_iff_fderiv_extend_eq_zero hΦ (Φ.map_target hy)
    BoundarylessManifold.isInteriorPoint (hh.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply, id_eq,
    Φ.right_inv hy] at this
  exact this

/-- **A function made linear at a regular zero.**  If a function has the sign of the first
coordinate of a chart and is regular at the centre, a function with the same signs is a positive
multiple of this coordinate near the centre, and near its critical points it is the given one. -/
theorem exists_linear_cut (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hΦ : Φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Φ.target)
    (hneg : ∀ x ∈ Φ.source, h x < 0 ↔ Φ x 0 < 0) (hzero : ∀ x ∈ Φ.source, h x = 0 ↔ Φ x 0 = 0)
    (hreg : ¬Manifold.IsCriticalPoint (𝓡 4) h (Φ.symm 0)) :
    ∃ (κ : ℝ) (h₁ : M → ℝ), 0 < κ ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h₁ ∧ (∀ x, h₁ x < 0 ↔ h x < 0) ∧
      (∀ x, h₁ x = 0 ↔ h x = 0) ∧ (∀ᶠ x in 𝓝 (Φ.symm 0), h₁ x = κ * Φ x 0) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡 4) h₁ x → h₁ =ᶠ[𝓝 x] h := by
  set g : EuclideanSpace ℝ (Fin 4) → ℝ := h ∘ Φ.symm with hgdef
  have hg : ContDiffOn ℝ ∞ g Φ.target :=
    (hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hΦ)).contDiffOn
  have hgd : ∀ y ∈ Φ.target, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hgneg : ∀ y ∈ Φ.target, g y < 0 ↔ y 0 < 0 := fun y hy => by
    have := hneg _ (Φ.map_target hy)
    rwa [Φ.right_inv hy] at this
  have hgzero : ∀ y ∈ Φ.target, g y = 0 ↔ y 0 = 0 := fun y hy => by
    have := hzero _ (Φ.map_target hy)
    rwa [Φ.right_inv hy] at this
  have hpos := pos_of_sign_eq (hgd 0 h0) (fun h => hreg ((isCriticalPoint_symm_iff hh hΦ h0).2 h))
    (eventually_of_mem (Φ.open_target.mem_nhds h0) hgneg)
    (eventually_of_mem (Φ.open_target.mem_nhds h0) hgzero)
  set e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₀
  set m := fderiv ℝ g 0 e₀ / 2 with hm
  -- a ball in which the function rises
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ ⊆
      {y | y ∈ Φ.target ∧ m < fderiv ℝ g y e₀} := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 ?_
    have hc : ContinuousAt (fun y => fderiv ℝ g y e₀) 0 :=
      ((hg.contDiffAt (Φ.open_target.mem_nhds h0)).fderiv_right
        (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    exact (Φ.open_target.eventually_mem h0).and (hc.eventually_const_lt (by linarith))
  have hlin : ∀ y ∈ closedBall 0 ρ, y 0 * (m * y 0 - g y) ≤ 0 := fun y hy => by
    set y' : EuclideanSpace ℝ (Fin 4) := y - y 0 • e₀ with hy'
    have hmem : ∀ t ∈ Icc (-|y 0|) |y 0|, y' + t • e₀ ∈ closedBall 0 ρ := fun t ht => by
      refine mem_closedBall_zero_iff.2 (le_trans ?_ (mem_closedBall_zero_iff.1 hy))
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have ht2 := sq_le_sq' ht.1 ht.2
      rw [sq_abs] at ht2
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, hy', he₀]
      simpa using ht2
    have hline : ∀ t ∈ Icc (-|y 0|) |y 0|, HasDerivAt (fun t : ℝ => g (y' + t • e₀))
        (fderiv ℝ g (y' + t • e₀) e₀) t := fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => y' + t • e₀) e₀ t := by
        simpa using ((hasDerivAt_id t).smul_const e₀).const_add y'
      exact (hgd _ (hball (hmem t ht)).1).comp_hasDerivAt t h1
    have hmono := (convex_Icc (-|y 0|) |y 0|).mul_sub_le_image_sub_of_le_deriv (C := m)
      (f := fun t : ℝ => g (y' + t • e₀)) (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hline t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hline t (interior_subset ht)).deriv]
        exact (hball (hmem t (interior_subset ht))).2.le
    have hz : (0 : ℝ) ∈ Icc (-|y 0|) |y 0| := by simp
    have hy0 : y 0 ∈ Icc (-|y 0|) |y 0| := ⟨neg_abs_le _, le_abs_self _⟩
    have e0 : g (y' + (0 : ℝ) • e₀) = 0 := (hgzero _ (hball (hmem 0 hz)).1).2 (by simp [hy', he₀])
    have e1 : g (y' + y 0 • e₀) = g y := by simp [hy', he₀]
    rcases le_total 0 (y 0) with h | h
    · have := hmono 0 hz (y 0) hy0 h
      simp only [e0, e1] at this
      exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)
    · have := hmono (y 0) hy0 0 hz h
      simp only [e0, e1] at this
      exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
  set θ : EuclideanSpace ℝ (Fin 4) → ℝ := ballCutoff (ρ / 2)
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => Real.smoothTransition.nonneg _
  have hθ1 : ∀ y, θ y ≤ 1 := fun y => Real.smoothTransition.le_one _
  set X : EuclideanSpace ℝ (Fin 4) → ℝ := fun y => θ y * (m * y 0 - g y)
  have hy0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 0 := contDiff_piLp_apply 2
  have hX : ContDiffOn ℝ ∞ X Φ.target := (contDiff_ballCutoff _).contDiffOn.mul
    ((contDiff_const.mul hy0).contDiffOn.sub hg)
  have hX0 : ∀ y ∉ closedBall 0 ρ, X y = 0 := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)) _
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hKt : closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ ⊆ Φ.target := fun y hy => (hball hy).1
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ) := isCompact_closedBall _ _
  set h₁ : M → ℝ := fun x => h x + Φ.source.indicator (fun x => X (Φ x)) x with h₁def
  have hh₁ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h₁ := hh.add
    ((HandleCalculus.contMDiff_indicator_chart (n := 3) hΦ (X := fun q => X q.2)
      (hX.comp contDiffOn_snd fun q hq => hq.2) hK hKt fun _ y _ hy => hX0 y hy).comp
        (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id))
  have hin : ∀ x ∈ Φ.source, h₁ x = (1 - θ (Φ x)) * h x + θ (Φ x) * (m * Φ x 0) := fun x hx => by
    simp only [h₁def, indicator_of_mem hx, X, hgdef, comp_apply, Φ.left_inv hx]
    ring
  have hmpos : 0 < m := half_pos hpos
  have hsign : ∀ x, (h₁ x < 0 ↔ h x < 0) ∧ (h₁ x = 0 ↔ h x = 0) := fun x => by
    by_cases hx : x ∈ Φ.source
    · rw [hin x hx]
      rcases lt_trichotomy (Φ x 0) 0 with h0 | h0 | h0
      · have h1 := (hneg x hx).2 h0
        have h2 : (1 - θ (Φ x)) * h x + θ (Φ x) * (m * Φ x 0) < 0 := convex_Iio (0 : ℝ) h1
          (mul_neg_of_pos_of_neg hmpos h0) (sub_nonneg.2 (hθ1 _)) (hθ0 _) (sub_add_cancel _ _)
        exact ⟨iff_of_true h2 h1, iff_of_false h2.ne h1.ne⟩
      · simp [h0, (hzero x hx).2 h0]
      · have h1 : 0 < h x := lt_of_le_of_ne (not_lt.1 fun h => h0.not_gt ((hneg x hx).1 h))
          fun h => h0.ne' ((hzero x hx).1 h.symm)
        have h2 : 0 < (1 - θ (Φ x)) * h x + θ (Φ x) * (m * Φ x 0) := convex_Ioi (0 : ℝ) h1
          (mul_pos hmpos h0) (sub_nonneg.2 (hθ1 _)) (hθ0 _) (sub_add_cancel _ _)
        exact ⟨iff_of_false h2.not_gt h1.not_gt, iff_of_false h2.ne' h1.ne'⟩
    · simp [h₁def, hx]
  refine ⟨m, h₁, hmpos, hh₁, fun x => (hsign x).1, fun x => (hsign x).2, ?_, fun x hx => ?_⟩
  · have h1 : ∀ᶠ x in 𝓝 (Φ.symm 0), Φ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ / 2) :=
      (Φ.continuousAt (Φ.map_target h0)).eventually (by
        rw [Φ.right_inv h0]
        exact ball_mem_nhds _ (half_pos hρ))
    filter_upwards [h1, Φ.open_source.mem_nhds (Φ.map_target h0)] with x hx hxs
    have : θ (Φ x) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [mem_ball_zero_iff] at hx
      have : ‖Φ x‖ ^ 2 / (ρ / 2) ^ 2 ≤ 1 := (div_le_one (by positivity)).2
        (pow_le_pow_left₀ (norm_nonneg _) hx.le 2)
      linarith)
    rw [hin x hxs, this]
    ring
  · by_cases hxK : x ∈ Φ.symm '' closedBall 0 ρ
    · obtain ⟨y, hy, rfl⟩ := hxK
      have hyt := hKt hy
      have hev : h₁ ∘ Φ.symm =ᶠ[𝓝 y] fun y => g y + X y := by
        filter_upwards [Φ.open_target.mem_nhds hyt] with z hz
        simp [h₁def, Φ.map_target hz, Φ.right_inv hz, hgdef]
      have h2 := (isCriticalPoint_symm_iff hh₁ hΦ hyt).1 hx
      obtain ⟨c, hc, -, hcθ⟩ := fderiv_ballCutoff (half_pos hρ) y
      have hθd : HasFDerivAt θ (fderiv ℝ θ y) y :=
        ((contDiff_ballCutoff _).differentiable (by simp) y).hasFDerivAt
      have hyd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 0)
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y :=
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
      have h3 := (hgd y hyt).add (hθd.mul ((hyd.const_mul m).sub (hgd y hyt)))
      have h3' : fderiv ℝ (fun y => g y + X y) y = _ := h3.fderiv
      rw [hev.fderiv_eq, h3'] at h2
      have h4 : fderiv ℝ g y e₀ + (θ y * (m * e₀ 0 - fderiv ℝ g y e₀) +
          (m * y 0 - g y) * fderiv ℝ θ y e₀) = 0 := DFunLike.congr_fun h2 e₀
      rw [hcθ] at h4
      have h5 := mul_nonneg hc (neg_nonneg.2 (hlin y hy))
      have h6 := mul_nonneg (sub_nonneg.2 (hθ1 y)) (sub_nonneg.2 (hball hy).2.le)
      simp only [he₀, PiLp.single_apply, if_true, mul_one] at h4
      nlinarith
    · have hcl : IsClosed (Φ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ) :=
        (hK.image_of_continuousOn (Φ.continuousOn_symm.mono hKt)).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds hxK] with z hz
      simp only [h₁def, add_eq_left, indicator_apply_eq_zero]
      exact fun hzs => hX0 _ fun h => hz ⟨_, h, Φ.left_inv hzs⟩

end Links5.Cerf
