/-
Paths of functions on a three-manifold that come to rest extend smoothly to their limits.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# The limit of a path that comes to rest

A path `f` of functions on a three-manifold that comes to rest at its ends, at the time `s + 1 / a`,
is a smooth function of `a`, of `s` and of the point up to `a = 0` and beyond, with the limit of `f`
where `a` is not positive: its derivative in `a` is exponentially small in `1 / a`.

## Main definition

* `SeibergWitten.VortexSurface.slowed`: functions of `1 / a`, times powers of `1 / a`.

## Main results

* `SeibergWitten.VortexSurface.contDiffOn_slowed`: they are smooth if they are exponentially small.
* `SeibergWitten.VortexSurface.IsSteady.exists_extension`: the extension.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Slowed

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {D : Set V} {ψ : ℝ × V → F} {ς δ : ℝ}

/-- The function `ψ` of the time and a point as a function of the inverse `a` of a large time, of
another time and the point, times a power of `1 / a`; zero where `a` is not positive. -/
def slowed (ς : ℝ) (m : ℕ) (ψ : ℝ × V → F) (p : ℝ × ℝ × V) : F :=
  if 0 < p.1 then p.1⁻¹ ^ m • ψ (p.2.1 + ς * p.1⁻¹, p.2.2) else 0

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The values for positive `a`. -/
theorem slowed_of_pos {m : ℕ} {p : ℝ × ℝ × V} (hp : 0 < p.1) :
    slowed ς m ψ p = p.1⁻¹ ^ m • ψ (p.2.1 + ς * p.1⁻¹, p.2.2) := if_pos hp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The value zero for the other `a`. -/
theorem slowed_of_nonpos {m : ℕ} {p : ℝ × ℝ × V} (hp : p.1 ≤ 0) : slowed ς m ψ p = 0 :=
  if_neg hp.not_gt

/-- A power of a large number is small against its exponential. -/
private theorem pow_mul_exp_le (hδ : 0 < δ) (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ k * Real.exp (-(δ * y)) ≤ k.factorial / δ ^ k := by
  have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hδ.le hy) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

omit [NormedSpace ℝ V] in
/-- The function is small of the second order at `a = 0`. -/
private theorem isBigO_slowed (hς : |ς| = 1) (hδ : 0 < δ) (m : ℕ) {C : ℝ}
    (h : ∀ q : ℝ × V, q.2 ∈ D → ‖ψ q‖ ≤ C * Real.exp (-(δ * |q.1|))) (hD : IsOpen D) (s : ℝ) {x : V}
    (hx : x ∈ D) : slowed ς m ψ =O[𝓝 ((0 : ℝ), s, x)] fun p => ‖p - (0, s, x)‖ ^ 2 := by
  refine Asymptotics.IsBigO.of_bound
    (|C| * Real.exp (δ * (|s| + 1)) * ((m + 2).factorial / δ ^ (m + 2))) ?_
  have h1 : ∀ᶠ p : ℝ × ℝ × V in 𝓝 ((0 : ℝ), s, x), p.2.2 ∈ D :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually (hD.mem_nhds hx)
  have h2 : ∀ᶠ p : ℝ × ℝ × V in 𝓝 ((0 : ℝ), s, x), |p.2.1| < |s| + 1 :=
    (continuous_abs.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually
      (gt_mem_nhds (lt_add_one |s|))
  filter_upwards [h1, h2] with p hp hs
  rcases le_or_gt p.1 0 with h0 | h0
  · rw [slowed_of_nonpos h0, norm_zero]
    positivity
  have h3 : p.1 ≤ ‖p - (0, s, x)‖ := by
    have := norm_fst_le (p - (0, s, x))
    rw [Prod.fst_sub, sub_zero, Real.norm_eq_abs, abs_of_pos h0] at this
    exact this
  have h4 : p.1⁻¹ - (|s| + 1) ≤ |p.2.1 + ς * p.1⁻¹| := by
    have h5 := abs_sub_abs_le_abs_sub (ς * p.1⁻¹) (-p.2.1)
    rw [abs_mul, hς, one_mul, abs_of_pos (inv_pos.2 h0), abs_neg, sub_neg_eq_add, add_comm] at h5
    linarith
  have h5 := pow_mul_exp_le hδ (m + 2) (inv_pos.2 h0).le
  have h6 : Real.exp (-(δ * |p.2.1 + ς * p.1⁻¹|)) ≤
      Real.exp (δ * (|s| + 1)) * Real.exp (-(δ * p.1⁻¹)) := by
    rw [← Real.exp_add]
    gcongr
    nlinarith
  rw [slowed_of_pos h0, norm_smul, norm_pow, norm_inv, Real.norm_eq_abs, abs_of_pos h0, norm_pow,
    norm_norm]
  have h7 : p.1⁻¹ ^ m = p.1⁻¹ ^ (m + 2) * p.1 ^ 2 := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h0.ne', one_pow, mul_one]
  calc p.1⁻¹ ^ m * ‖ψ (p.2.1 + ς * p.1⁻¹, p.2.2)‖
      ≤ p.1⁻¹ ^ m * (|C| * (Real.exp (δ * (|s| + 1)) * Real.exp (-(δ * p.1⁻¹)))) := by
        gcongr
        refine (h (p.2.1 + ς * p.1⁻¹, p.2.2) hp).trans ?_
        gcongr
        exact le_abs_self C
    _ = |C| * Real.exp (δ * (|s| + 1)) * (p.1⁻¹ ^ (m + 2) * Real.exp (-(δ * p.1⁻¹))) * p.1 ^ 2 := by
        rw [h7]
        ring
    _ ≤ _ := by gcongr

/-- The derivative is of the same form. -/
private theorem hasFDerivAt_slowed (hς : |ς| = 1) (hδ : 0 < δ) (m : ℕ) (hD : IsOpen D)
    (hψ : ContDiffOn ℝ ∞ ψ (univ ×ˢ D)) {C : ℝ}
    (h : ∀ q : ℝ × V, q.2 ∈ D → ‖ψ q‖ ≤ C * Real.exp (-(δ * |q.1|))) {p : ℝ × ℝ × V}
    (hp : p.2.2 ∈ D) : HasFDerivAt (slowed ς m ψ)
      (-(m : ℝ) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × V)).smulRight (slowed ς (m + 1) ψ p) +
        (slowed ς m (fderiv ℝ ψ) p).comp (.snd ℝ ℝ (ℝ × V)) -
          ς • (slowed ς (m + 2) (fderiv ℝ ψ) p).comp ((ContinuousLinearMap.inl ℝ ℝ V).comp
            (.fst ℝ ℝ (ℝ × V)))) p := by
  rcases lt_trichotomy p.1 0 with h0 | h0 | h0
  · simp only [slowed_of_nonpos h0.le]
    have h1 : slowed ς m ψ =ᶠ[𝓝 p] fun _ => 0 :=
      (continuous_fst.continuousAt.eventually (gt_mem_nhds h0)).mono fun q hq =>
        slowed_of_nonpos (le_of_lt hq)
    refine ((hasFDerivAt_const (0 : F) p).congr_of_eventuallyEq h1).congr_fderiv ?_
    ext <;> simp
  · obtain ⟨a, s, x⟩ := p
    obtain rfl : a = 0 := h0
    simp only [slowed_of_nonpos (p := ((0 : ℝ), s, x)) le_rfl]
    refine ((isBigO_slowed hς hδ m h hD s hp).hasFDerivAt one_lt_two).congr_fderiv ?_
    ext <;> simp
  · simp only [slowed_of_pos h0]
    have h1 : slowed ς m ψ =ᶠ[𝓝 p] fun q => q.1⁻¹ ^ m • ψ (q.2.1 + ς * q.1⁻¹, q.2.2) :=
      (continuous_fst.continuousAt.eventually (lt_mem_nhds h0)).mono fun q hq => slowed_of_pos hq
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × V => q.1⁻¹)
        (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × V)) p :=
      (hasDerivAt_inv h0.ne').comp_hasFDerivAt p hasFDerivAt_fst
    have h3 : HasFDerivAt ψ (fderiv ℝ ψ (p.2.1 + ς * p.1⁻¹, p.2.2))
        (p.2.1 + ς * p.1⁻¹, p.2.2) :=
      ((hψ.contDiffAt ((isOpen_univ.prod hD).mem_nhds (x := (p.2.1 + ς * p.1⁻¹, p.2.2))
        ⟨trivial, hp⟩)).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun q : ℝ × ℝ × V => (q.2.1 + ς * q.1⁻¹, q.2.2))
        (((ContinuousLinearMap.fst ℝ ℝ V).comp (.snd ℝ ℝ (ℝ × V)) +
          ς • (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × V))).prod
            ((ContinuousLinearMap.snd ℝ ℝ V).comp (.snd ℝ ℝ (ℝ × V)))) p :=
      ((hasFDerivAt_fst.comp p hasFDerivAt_snd).add (h2.const_mul ς)).prodMk
        (hasFDerivAt_snd.comp p hasFDerivAt_snd)
    refine (((h2.pow m).smul (h3.comp p h4)).congr_of_eventuallyEq h1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have h5 : fderiv ℝ ψ (p.2.1 + ς * p.1⁻¹, p.2.2) (v.2.1 + -(ς * ((p.1 ^ 2)⁻¹ * v.1)), v.2.2) =
        fderiv ℝ ψ (p.2.1 + ς * p.1⁻¹, p.2.2) v.2 -
          (ς * (p.1 ^ 2)⁻¹) • fderiv ℝ ψ (p.2.1 + ς * p.1⁻¹, p.2.2) (v.1, 0) := by
      rw [← map_smul, ← map_sub]
      congr 1
      ext
      · simp
        ring
      · simp
    have h6 : (m : ℝ) * (p.1 ^ (m - 1))⁻¹ * ((p.1 ^ 2)⁻¹ * v.1) =
        m * (v.1 * (p.1 ^ (m + 1))⁻¹) := by
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl, pow_add, mul_inv]
        ring
    have h7 : (p.1 ^ m)⁻¹ * (ς * (p.1 ^ 2)⁻¹) = ς * (p.1 ^ (m + 2))⁻¹ := by
      rw [pow_add, mul_inv]
      ring
    simp
    rw [h5, h6, smul_sub, smul_smul, h7]
    module

/-- **The function is smooth** if all derivatives of `ψ` are exponentially small at large times. -/
theorem contDiffOn_slowed (hς : |ς| = 1) (hδ : 0 < δ) (m : ℕ) (hD : IsOpen D)
    (hψ : ContDiffOn ℝ ∞ ψ (univ ×ˢ D))
    (h : ∀ N, DerivBoundOn N (fun q => Real.exp (-(δ * |q.1|))) ψ (univ ×ˢ D)) :
    ContDiffOn ℝ ∞ (slowed ς m ψ) (univ ×ˢ univ ×ˢ D) := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing m F with
  | zero =>
    obtain ⟨C, hC⟩ := (h 0).exists_norm_le
    exact contDiffOn_zero.2 fun p hp => (hasFDerivAt_slowed hς hδ m hD hψ
      (fun q hq => hC q ⟨trivial, hq⟩) hp.2.2).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨C, hC⟩ := (h 0).exists_norm_le
    have h1 (p : ℝ × ℝ × V) (hp : p ∈ (univ ×ˢ univ ×ˢ D : Set (ℝ × ℝ × V))) :=
      hasFDerivAt_slowed hς hδ m hD hψ (fun q hq => hC q ⟨trivial, hq⟩) hp.2.2
    have h2 := hψ.fderiv_of_isOpen (isOpen_univ.prod hD) (m := ∞) (by simp)
    have h3 (N : ℕ) := (h (N + 1)).fderiv
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := n)
      (isOpen_univ.prod (isOpen_univ.prod hD))).2
      ⟨fun p hp => (h1 p hp).differentiableAt.differentiableWithinAt, by simp,
        ContDiffOn.congr ?_ fun p hp => (h1 p hp).fderiv⟩
    refine .sub (.add (.const_smul _ ?_) ?_) (.const_smul _ ?_)
    · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × V) F
        (.fst ℝ ℝ (ℝ × V))).contDiff.comp_contDiffOn (ih (m + 1) hψ h)
    · exact (ih m h2 h3).clm_comp contDiffOn_const
    · exact (ih (m + 2) h2 h3).clm_comp contDiffOn_const

end Slowed

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Y → F}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The values at a point are a smooth function of the time. -/
private theorem IsSteady.hasDerivAt (hf : IsSteady e f) (t : ℝ) (y : Y) :
    HasDerivAt (fun t => f t y) (VortexSurface.pathDeriv e f t y (unit 0)) t := by
  rw [pathDeriv_unit_zero]
  exact ((hf.contMDiff.comp (f := fun t : ℝ => (t, y))
    (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt

omit [IsManifold (𝓡 3) ∞ Y] in
/-- At two late times at a bounded distance the values are close. -/
private theorem IsSteady.tendsto_sub (hf : IsSteady e f) {ς : ℝ} (hς : |ς| = 1) (s : ℝ) (y : Y) :
    Tendsto (fun a : ℝ => f (s + ς * a⁻¹) y - f (0 + ς * a⁻¹) y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, h1⟩ := hf.exists_velocity
  obtain ⟨C, hC⟩ := h1 []
  have h3 (a : ℝ) (ha : 0 < a) : ‖f (s + ς * a⁻¹) y - f (0 + ς * a⁻¹) y‖ ≤
      |C| * Real.exp (δ * |s|) * |s| * Real.exp (-(δ * a⁻¹)) := by
    have h4 := (convex_closedBall (0 + ς * a⁻¹) |s|).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => f t y) (C := |C| * (Real.exp (δ * |s|) * Real.exp (-(δ * a⁻¹))))
      (fun t _ => (hf.hasDerivAt t y).differentiableAt) (fun t ht => ?_)
      (Metric.mem_closedBall_self (abs_nonneg s))
      (y := s + ς * a⁻¹) (by simp)
    · refine h4.trans_eq ?_
      simp
      ring
    · have h5 := hC (t, y) trivial
      rw [pathDerivs, ← (hf.hasDerivAt t y).deriv] at h5
      refine h5.trans ?_
      have h6 := abs_sub_abs_le_abs_sub (ς * a⁻¹) t
      rw [abs_mul, hς, one_mul, abs_of_pos (inv_pos.2 ha), abs_sub_comm] at h6
      rw [Metric.mem_closedBall, Real.dist_eq, zero_add] at ht
      rw [← Real.exp_add]
      refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
      nlinarith
  refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono h3) ?_
  have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ)).const_mul (|C| * Real.exp (δ * |s|) * |s|)
  simpa using h4

/-- **A family that comes to rest** extends smoothly to its limit. -/
theorem IsSteady.exists_extension [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ F]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hf : IsSteady e f) (ς : ℤˣ) :
    ∃ g : ℝ → ℝ → Y → F, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, F) ∞
        (fun x : ℝ × ℝ × Y => g x.1 x.2.1 x.2.2) ∧
      (∀ a > 0, ∀ s, g a s = f (s + (ς : ℤ) / a)) ∧ ∀ a ≤ 0, ∀ s, g a s = g 0 0 := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ _ _ => 0, contMDiff_const, fun a _ s => funext isEmptyElim, fun a _ s => rfl⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨δ, hδ, hv⟩ := hf.exists_velocity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (ς : ℤ) := ⟨_, rfl⟩
  have hθ1 : |θ| = 1 := by
    rcases Int.units_eq_one_or ς with h | h <;> simp [hθ, h]
  have h1 := contMDiff_pathDeriv he hf.contMDiff (unit 0)
  obtain ⟨k, hk⟩ : ∃ k : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → F, k = slowed θ 2 fun q =>
    VortexSurface.pathDeriv e f q.1 (A.retract q.2) (unit 0) := ⟨_, rfl⟩
  have h2 (p : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.2.2 ∈ A.dom) : ContDiffAt ℝ ∞ k p := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (A.isOpen_dom.mem_nhds hp)
    rw [hk]
    refine (contDiffOn_slowed hθ1 hδ 2 (D := Metric.ball p.2.2 r) Metric.isOpen_ball
      ((A.contDiffOn_comp (f := fun t y => VortexSurface.pathDeriv e f t y (unit 0)) h1).mono
        (prod_mono subset_rfl (Metric.ball_subset_closedBall.trans h)))
      fun N => (A.derivBoundOn_comp he h1 hv (fun _ => (Real.exp_pos _).le)
        (isCompact_closedBall p.2.2 r) h N).mono_set (S := univ ×ˢ Metric.ball p.2.2 r) fun q hq =>
          ⟨Metric.ball_subset_closedBall hq.2, trivial⟩).contDiffAt
      ((isOpen_univ.prod (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
        ⟨trivial, trivial, Metric.mem_ball_self hr⟩)
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → F, G = fun p =>
    f (p.2.1 + θ) (A.retract p.2.2) + ∫ b in (1 : ℝ)..p.1, -θ • k (b, p.2) := ⟨_, rfl⟩
  have h3 (p : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.2.2 ∈ A.dom) : ContDiffAt ℝ ∞ G p := by
    have h4 : G = fun p => f (p.2.1 + θ) (A.retract p.2.2) +
        (p.1 - 1) • ∫ u in (0 : ℝ)..1, -θ • k (1 + (p.1 - 1) * u, p.2) := by
      rw [hG]
      funext p
      rw [intervalIntegral.smul_integral_comp_add_mul (fun b => -θ • k (b, p.2))]
      simp
    rw [h4]
    refine .add ?_ (.smul (by fun_prop) (FurtherTheory.Faithful.contDiffAt_integral
      (f := fun x : (ℝ × ℝ × EuclideanSpace ℝ (Fin m)) × ℝ =>
        -θ • k (1 + (x.1.1 - 1) * x.2, x.1.2)) fun t _ => ?_))
    · exact ((A.contDiffOn_comp hf.contMDiff).contDiffAt ((isOpen_univ.prod A.isOpen_dom).mem_nhds
        (x := (p.2.1 + θ, p.2.2)) ⟨trivial, hp⟩)).comp p
          (f := fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin m) => (p.2.1 + θ, p.2.2)) (by fun_prop)
    · exact ((h2 (1 + (p.1 - 1) * t, p.2) hp).comp (p, t)
        (f := fun x : (ℝ × ℝ × EuclideanSpace ℝ (Fin m)) × ℝ => (1 + (x.1.1 - 1) * x.2, x.1.2))
        (by fun_prop)).const_smul (-θ)
  have h4 (s : ℝ) (y : Y) : Continuous fun b => -θ • k (b, s, A.emb y) := by
    refine continuous_iff_continuousAt.2 fun b => ?_
    exact ((h2 (b, s, A.emb y) (A.emb_mem y)).continuousAt.comp
      (f := fun b => (b, s, A.emb y)) (by fun_prop)).const_smul (-θ)
  have h5 (a : ℝ) (ha : 0 < a) (s : ℝ) (y : Y) : G (a, s, A.emb y) = f (s + θ * a⁻¹) y := by
    have h6 (b : ℝ) (hb : b ∈ uIcc 1 a) :
        HasDerivAt (fun b => f (s + θ * b⁻¹) y) (-θ • k (b, s, A.emb y)) b := by
      have hb0 : 0 < b := (lt_min one_pos ha).trans_le hb.1
      refine ((hf.hasDerivAt (s + θ * b⁻¹) y).scomp b
        (((hasDerivAt_inv hb0.ne').const_mul θ).const_add s)).congr_deriv ?_
      rw [hk, slowed_of_pos hb0]
      simp [A.retract_emb, smul_smul]
    rw [hG]
    simp only [A.retract_emb]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h6 ((h4 s y).intervalIntegrable _ _)]
    simp
  have h6 (a : ℝ) (ha : a ≤ 0) (s : ℝ) (y : Y) : G (a, s, A.emb y) = G (0, s, A.emb y) := by
    have h7 : ∫ b in (0 : ℝ)..a, -θ • k (b, s, A.emb y) = 0 := by
      refine (intervalIntegral.integral_congr fun b hb => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_ge ha] at hb
      simp [hk, slowed_of_nonpos (p := (b, s, A.emb y)) hb.2]
    rw [hG]
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals ((h4 s y).intervalIntegrable 1 0)
      ((h4 s y).intervalIntegrable 0 a), h7, add_zero]
  have h7 (s : ℝ) (y : Y) : G (0, s, A.emb y) = G (0, 0, A.emb y) := by
    have h8 (s : ℝ) : Tendsto (fun a => G (a, s, A.emb y)) (𝓝[>] 0) (𝓝 (G (0, s, A.emb y))) :=
      ((h3 (0, s, A.emb y) (A.emb_mem y)).continuousAt.comp (f := fun a : ℝ => (a, s, A.emb y))
        (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    refine sub_eq_zero.1 (tendsto_nhds_unique ((h8 s).sub (h8 0)) ((hf.tendsto_sub hθ1 s y).congr'
      (eventually_mem_nhdsWithin.mono fun a ha => ?_)))
    exact (congrArg₂ (· - ·) (h5 a ha s y) (h5 a ha 0 y)).symm
  refine ⟨fun a s y => G (a, s, A.emb y), fun x => ?_, fun a ha s => funext fun y => ?_,
    fun a ha s => funext fun y => (h6 a ha s y).trans (h7 s y)⟩
  · exact (h3 (x.1, x.2.1, A.emb x.2.2) (A.emb_mem _)).contMDiffAt.comp x
      (contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
        (A.contMDiff_emb.comp (contMDiff_snd.comp contMDiff_snd))) x)
  · exact (h5 a ha s y).trans (by rw [hθ, div_eq_mul_inv])

end SeibergWitten.VortexSurface
