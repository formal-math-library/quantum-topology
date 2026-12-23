import Canon.Models.LinkingNumber.Local
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open Set Function Filter Topology
open scoped unitInterval ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Linking

/-- `n` is the framing number of the closed curve `t ↦ f t` with the vector field `ν`: for every
small enough `ε > 0` the push-off `f + ε ν` has linking number `n` with `f`. -/
def IsFramingNumber (f ν : ℝ → ℝ³) (hf : Continuous f) (hν : Continuous ν) (n : ℤ) : Prop :=
  ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
    lk (loopOf f hf) (loopOf (fun t => f t + ε • ν t) (by fun_prop)) = n

open scoped Classical in
/-- The framing number of `f` with the vector field `ν` (`0` if the push-offs do not settle). -/
def framingNumber (f ν : ℝ → ℝ³) (hf : Continuous f) (hν : Continuous ν) : ℤ :=
  if h : ∃ n, IsFramingNumber f ν hf hν n then h.choose else 0

end Linking

namespace Linking.Framing

/-- A framed closed curve: a smooth curve `f` of period `2π`, injective on a period, with nowhere
zero velocity, and a smooth field `ν` of period `2π` nowhere parallel to the velocity. -/
structure FramedCurve where
  /-- The curve. -/
  f : ℝ → ℝ³
  /-- The framing. -/
  ν : ℝ → ℝ³
  f_contDiff : ContDiff ℝ ∞ f
  ν_contDiff : ContDiff ℝ ∞ ν
  f_periodic : Periodic f (2 * Real.pi)
  ν_periodic : Periodic ν (2 * Real.pi)
  f_inj : ∀ a b, f a = f b → ∃ m : ℤ, a = b + m * (2 * Real.pi)
  deriv_ne_zero : ∀ t, deriv f t ≠ 0
  ν_ne : ∀ t (c : ℝ), ν t ≠ c • deriv f t

@[simp]
lemma FramedCurve.f_two_pi (C : FramedCurve) : C.f (2 * Real.pi) = C.f 0 := by
  simpa using C.f_periodic 0

@[simp]
lemma FramedCurve.ν_two_pi (C : FramedCurve) : C.ν (2 * Real.pi) = C.ν 0 := by
  simpa using C.ν_periodic 0

/-- Two independent vectors bound the coefficients of their combinations. -/
lemma indep_bound (u v : ℝ³) (h : ∀ x y : ℝ, x • u + y • v = 0 → x = 0 ∧ y = 0) :
    ∃ C > 0, ∀ x y : ℝ, |x| + |y| ≤ C * ‖x • u + y • v‖ := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ³ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hL : Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    obtain ⟨h1, h2⟩ := h p.1 p.2 (by simpa [L] using hp)
    exact Prod.ext h1 h2
  obtain ⟨K, hK, hA⟩ := L.injective_iff_antilipschitz.1 hL
  refine ⟨2 * K, by positivity, fun x y => ?_⟩
  have h1 := hA.le_mul_dist (x, y) 0
  simp only [dist_zero_right, map_zero, L] at h1
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
    LinearMap.snd_apply] at h1
  have hx : |x| ≤ ‖(x, y)‖ := by simp
  have hy : |y| ≤ ‖(x, y)‖ := by simp
  linarith

/-- The derivative of a slice `t ↦ g (τ, t)` is `Dg (0, 1)`. -/
lemma deriv_slice (g : ℝ × ℝ → ℝ³) (hg : ContDiff ℝ 1 g) (τ t : ℝ) :
    deriv (fun t => g (τ, t)) t = fderiv ℝ g (τ, t) (0, 1) := by
  have h1 : HasFDerivAt g (fderiv ℝ g (τ, t)) (τ, t) :=
    (hg.differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (τ, s)) (0, 1) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (h1.comp_hasDerivAt t h2).deriv

variable (g : ℝ × ℝ → ℝ³) (N : ℝ × ℝ × ℝ → ℝ³)

/-- Near a point of the diagonal, `g (τ, a) - g (τ, b)` is not a positive multiple of `N`. -/
lemma diag_local (hg : ContDiff ℝ 1 g) (hN : Continuous N) (τ₀ t₀ : ℝ)
    (hind : ∀ x y : ℝ, x • fderiv ℝ g (τ₀, t₀) (0, 1) + y • N (τ₀, t₀, t₀) = 0 →
      x = 0 ∧ y = 0) :
    ∀ᶠ q : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, τ₀, t₀, t₀),
      0 < q.1 → g (q.2.1, q.2.2.1) - g (q.2.1, q.2.2.2) ≠ q.1 • N q.2 := by
  obtain ⟨C, hC, hb⟩ := indep_bound _ _ hind
  set D := fderiv ℝ g (τ₀, t₀)
  have hs : HasStrictFDerivAt g D (τ₀, t₀) := hg.contDiffAt.hasStrictFDerivAt (by norm_num)
  have ho := hasStrictFDerivAt_iff_isLittleO.1 hs
  have hφ : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ => ((q.2.1, q.2.2.1), (q.2.1, q.2.2.2)))
      (𝓝 (0, τ₀, t₀, t₀)) (𝓝 ((τ₀, t₀), (τ₀, t₀))) :=
    (Continuous.tendsto (by fun_prop) _)
  have h1 := (ho.comp_tendsto hφ).def (show (0 : ℝ) < 1 / (2 * C) by positivity)
  have h2 : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, τ₀, t₀, t₀),
      ‖N q.2 - N (τ₀, t₀, t₀)‖ < 1 / (2 * C) := by
    exact (tendsto_iff_norm_sub_tendsto_zero.1 ((hN.comp continuous_snd).tendsto
      (0, τ₀, t₀, t₀))).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C) by positivity))
  filter_upwards [h1, h2] with q hq1 hq2 hpos heq
  obtain ⟨ε, τ, a, b⟩ := q
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self] at hq1 hq2 hpos heq
  have hD : D (0, a - b) = (a - b) • D (0, 1) := by
    rw [← map_smul]; simp
  have hn : ‖((0 : ℝ), a - b)‖ = |a - b| := by simp
  rw [hD, hn] at hq1
  have key := hb (a - b) (-ε)
  have e : (a - b) • D (0, 1) + (-ε) • N (τ₀, t₀, t₀) =
      ε • (N (τ, a, b) - N (τ₀, t₀, t₀)) - (g (τ, a) - g (τ, b) - (a - b) • D (0, 1)) := by
    rw [heq, smul_sub, neg_smul]; abel
  rw [e] at key
  have k2 := norm_sub_le (ε • (N (τ, a, b) - N (τ₀, t₀, t₀)))
    (g (τ, a) - g (τ, b) - (a - b) • D (0, 1))
  rw [norm_smul, Real.norm_of_nonneg hpos.le] at k2
  have k3 : ε * ‖N (τ, a, b) - N (τ₀, t₀, t₀)‖ ≤ ε * (1 / (2 * C)) :=
    mul_le_mul_of_nonneg_left hq2.le hpos.le
  have k4 : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  rw [abs_neg, abs_of_pos hpos] at key
  nlinarith [abs_nonneg (a - b)]

/-- Push-offs along `N` of the loops `g (τ, ·)`, `τ ∈ [0, 1]`, miss the loops, uniformly for
small positive lengths. -/
theorem uniform_ne (hg : ContDiff ℝ 1 g) (hN : Continuous N)
    (hper : ∀ τ t (m : ℤ), g (τ, t + m * (2 * Real.pi)) = g (τ, t))
    (hNper : ∀ τ a b (m : ℤ), N (τ, a + m * (2 * Real.pi), b) = N (τ, a, b))
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a b, g (τ, a) = g (τ, b) →
      ∃ m : ℤ, a = b + m * (2 * Real.pi))
    (hind : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ x y : ℝ,
      x • fderiv ℝ g (τ, t) (0, 1) + y • N (τ, t, t) = 0 →
      x = 0 ∧ y = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc 0 (2 * Real.pi),
      ∀ b ∈ Icc 0 (2 * Real.pi), g (τ, a) - g (τ, b) ≠ ε • N (τ, a, b) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hP := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε y => 0 < ε → g (y.1, y.2.1) - g (y.1, y.2.2) ≠ ε • N y) ?_
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hP
    refine ⟨δ, hδ, fun ε hε τ hτ a ha b hb => ?_⟩
    refine hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) (τ, a, b)
      ⟨hτ, ha, hb⟩ hε.1
  rintro ⟨τ₀, a₀, b₀⟩ ⟨hτ₀, -⟩
  by_cases h : g (τ₀, a₀) = g (τ₀, b₀)
  · obtain ⟨m, hm⟩ := hinj τ₀ hτ₀ a₀ b₀ h
    have hψ : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ =>
        (q.1, q.2.1, q.2.2.1 - m * (2 * Real.pi), q.2.2.2))
        (𝓝 (0, τ₀, a₀, b₀)) (𝓝 (0, τ₀, b₀, b₀)) := by
      have := (Continuous.tendsto (f := fun q : ℝ × ℝ × ℝ × ℝ =>
        (q.1, q.2.1, q.2.2.1 - m * (2 * Real.pi), q.2.2.2)) (by fun_prop) (0, τ₀, a₀, b₀))
      convert this using 3
      simp [hm]
    have hd := hψ.eventually (diag_local g N hg hN τ₀ b₀ (hind τ₀ hτ₀ b₀))
    filter_upwards [hd] with q hq hpos heq
    obtain ⟨ε, τ, a, b⟩ := q
    refine hq hpos ?_
    have e1 := hper τ (a - m * (2 * Real.pi)) m
    have e2 := hNper τ (a - m * (2 * Real.pi)) b m
    rw [sub_add_cancel] at e1 e2
    simp only at heq ⊢
    rwa [e1, e2] at heq
  · have hF : Continuous fun q : ℝ × ℝ × ℝ × ℝ =>
        g (q.2.1, q.2.2.1) - g (q.2.1, q.2.2.2) - q.1 • N q.2 := by fun_prop
    exact (hF.continuousAt.eventually_ne (y := (0 : ℝ³)) (by simpa [sub_eq_zero] using h)).mono
      fun q hq _ e => hq (by rw [e, sub_self])

/-- The determinant of the rows `u, v, w`. -/
def D3 (u v w : ℝ³) : ℝ := Matrix.det (Matrix.of ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w])

lemma D3_eq (u v w : ℝ³) : D3 u v w = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
    u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  simp [D3, Matrix.det_fin_three]

/-- Rows with a nonzero determinant are independent. -/
lemma indep3 {u v w : ℝ³} (h : D3 u v w ≠ 0) {a b c : ℝ} (e : a • u + b • v + c • w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e0 := congrArg (fun z : ℝ³ => z 0) e
  have e1 := congrArg (fun z : ℝ³ => z 1) e
  have e2 := congrArg (fun z : ℝ³ => z 2) e
  simp at e0 e1 e2
  rw [D3_eq] at h
  refine ⟨?_, ?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_right h
  · linear_combination (v 1 * w 2 - v 2 * w 1) * e0 + (-v 0 * w 2 + v 2 * w 0) * e1 +
      (v 0 * w 1 - v 1 * w 0) * e2
  · linear_combination (-u 1 * w 2 + u 2 * w 1) * e0 + (u 0 * w 2 - u 2 * w 0) * e1 +
      (-u 0 * w 1 + u 1 * w 0) * e2
  · linear_combination (u 1 * v 2 - u 2 * v 1) * e0 + (-u 0 * v 2 + u 2 * v 0) * e1 +
      (u 0 * v 1 - u 1 * v 0) * e2

/-- The cross product `u × v`. -/
def cross (u v : ℝ³) : ℝ³ :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma D3_cross (u v : ℝ³) : D3 u v (cross u v) = (u 1 * v 2 - u 2 * v 1) ^ 2 +
    (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  rw [D3_eq]; simp [cross]; ring

lemma continuous_cross {X : Type*} [TopologicalSpace X] {u v : X → ℝ³} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun x => cross (u x) (v x) := by
  have h : ∀ j, Continuous fun x => u x j := fun j => (PiLp.continuous_apply 2 _ j).comp hu
  have h' : ∀ j, Continuous fun x => v x j := fun j => (PiLp.continuous_apply 2 _ j).comp hv
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- Two families of closed loops that stay disjoint over `τ ∈ [0, 1]` have the same linking
number at both ends. -/
lemma lk_family (g M : ℝ × ℝ → ℝ³) (hg : Continuous g) (hM : Continuous M)
    (hg0 : ∀ τ, g (τ, 2 * Real.pi) = g (τ, 0)) (hM0 : ∀ τ, M (τ, 2 * Real.pi) = M (τ, 0))
    (hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc 0 (2 * Real.pi), ∀ b ∈ Icc 0 (2 * Real.pi),
      g (τ, a) ≠ M (τ, b))
    (f₀ f₁ m₀ m₁ : ℝ → ℝ³) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hm₀ : Continuous m₀)
    (hm₁ : Continuous m₁) (e₀ : ∀ t, g (0, t) = f₀ t) (e₁ : ∀ t, g (1, t) = f₁ t)
    (e₂ : ∀ t, M (0, t) = m₀ t) (e₃ : ∀ t, M (1, t) = m₁ t) :
    lk (loopOf f₀ hf₀) (loopOf m₀ hm₀) = lk (loopOf f₁ hf₁) (loopOf m₁ hm₁) := by
  let A : C(I × I, E) := coords.comp ⟨fun p => g (p.1, 2 * Real.pi * p.2), by fun_prop⟩
  let B : C(I × I, E) := coords.comp ⟨fun p => M (p.1, 2 * Real.pi * p.2), by fun_prop⟩
  have hI : ∀ u : I, 2 * Real.pi * u ∈ Icc 0 (2 * Real.pi) := fun u =>
    ⟨mul_nonneg (by positivity) u.2.1, mul_le_of_le_one_right (by positivity) u.2.2⟩
  have key := lk_homotopy A B ?_ ?_ ?_
  · convert key using 2 <;> ext u : 1 <;> simp [A, B, loopOf, e₀, e₁, e₂, e₃]
  · intro t u v h
    exact hne t t.2 _ (hI u) _ (hI v) (coords_injective h)
  · intro t; simp [A, hg0]
  · intro t; simp [B, hM0]

/-- If the push-offs `f + ε ν`, `0 < ε < ε₀`, miss `f`, the push-off at `ε₀ / 2` gives a framing
number. -/
lemma framing_of (f ν : ℝ → ℝ³) (hf : Continuous f) (hν : Continuous ν)
    (hf0 : f (2 * Real.pi) = f 0) (hν0 : ν (2 * Real.pi) = ν 0) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hne : ∀ ε ∈ Ioo 0 ε₀, ∀ a ∈ Icc 0 (2 * Real.pi), ∀ b ∈ Icc 0 (2 * Real.pi),
      f a - f b ≠ ε • ν b) :
    IsFramingNumber f ν hf hν
      (lk (loopOf f hf) (loopOf (fun t => f t + (ε₀ / 2) • ν t) (by fun_prop))) := by
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  refine lk_family (fun p => f p.2) (fun p => f p.2 + (ε + p.1 * (ε₀ / 2 - ε)) • ν p.2)
    (by fun_prop) (by fun_prop) (fun τ => by simp [hf0]) (fun τ => by simp [hf0, hν0]) ?_
    _ _ _ _ _ _ _ _ (fun t => rfl) (fun t => rfl) (fun t => by simp) (fun t => by simp)
  intro τ hτ a ha b hb h
  refine hne (ε + τ * (ε₀ / 2 - ε)) ⟨?_, ?_⟩ a ha b hb (by simp only at h; rw [h]; abel)
  · nlinarith [hτ.1, hτ.2, hε.1, hε.2]
  · nlinarith [hτ.1, hτ.2, hε.1, hε.2]

/-- A framing number is the value of `framingNumber`. -/
lemma framingNumber_eq {f ν : ℝ → ℝ³} {hf : Continuous f} {hν : Continuous ν} {n : ℤ}
    (h : IsFramingNumber f ν hf hν n) : framingNumber f ν hf hν = n := by
  have hex : ∃ n, IsFramingNumber f ν hf hν n := ⟨n, h⟩
  rw [framingNumber, dif_pos hex]
  obtain ⟨ε, h1, h2⟩ := (hex.choose_spec.and h).exists
  exact h1.symm.trans h2

/-- Along a smooth family of framed closed curves, the push-offs along the framing miss the curve,
uniformly for small lengths. -/
lemma family_eps (F : ℝ → FramedCurve)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).f p.2)
    (hfr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).ν p.2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc 0 (2 * Real.pi),
      ∀ b ∈ Icc 0 (2 * Real.pi), (F τ).f a - (F τ).f b ≠
        ε • (F τ).ν b := by
  have hg : ContDiff ℝ 1 fun p : ℝ × ℝ => (F p.1).f p.2 :=
    hc.of_le (by exact_mod_cast le_top)
  refine uniform_ne (fun p => (F p.1).f p.2)
    (fun q => (F q.1).ν q.2.2) hg
    (hfr.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)))
    (fun τ t m => (F τ).f_periodic.int_mul m t)
    (fun _ _ _ _ => rfl) (fun τ _ a b h => (F τ).f_inj _ _ h) (fun τ _ t x y hxy => ?_)
  · rw [← deriv_slice _ hg τ t] at hxy
    have hd := (F τ).deriv_ne_zero t
    have hn := (F τ).ν_ne t
    by_cases hy : y = 0
    · subst hy
      simp only [zero_smul, add_zero, smul_eq_zero] at hxy
      exact ⟨hxy.resolve_right hd, rfl⟩
    · refine absurd ?_ (hn (-x / y))
      have e := eq_neg_of_add_eq_zero_right hxy
      calc _ = y⁻¹ • (y • (F τ).ν t) := by
            rw [smul_smul, inv_mul_cancel₀ hy, one_smul]
        _ = _ := by rw [e, smul_neg, smul_smul, ← neg_smul]; congr 1; ring

/-- The framing number of a curve is the linking number with the push-off at half of a
length `ε₀` below which push-offs miss the curve. -/
lemma framing_eq_lk (C : FramedCurve) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hne : ∀ ε ∈ Ioo 0 ε₀, ∀ a ∈ Icc 0 (2 * Real.pi), ∀ b ∈ Icc 0 (2 * Real.pi),
      C.f a - C.f b ≠ ε • C.ν b) :
    IsFramingNumber (fun t => C.f t) (fun t => C.ν t)
      C.f_contDiff.continuous C.ν_contDiff.continuous
      (lk (loopOf _ C.f_contDiff.continuous) (loopOf
        (fun t => C.f t + (ε₀ / 2) • C.ν t)
        (by have := C.f_contDiff.continuous
            have := C.ν_contDiff.continuous; fun_prop))) :=
  framing_of _ _ _ _ (by simp) (by simp) ε₀ hε₀ hne

/-- The passages of a closed curve over the four sides of a square of curves cancel. -/
lemma lk_square (α : C(I, E)) (hα : α 0 = α 1) (G : C(I × I, E)) (hne : ∀ u p, α u ≠ G p) :
    lk α (G.comp ⟨fun v => (1, v), by fun_prop⟩) - lk α (G.comp ⟨fun v => (0, v), by fun_prop⟩) =
      lk α (G.comp ⟨fun x => (x, 1), by fun_prop⟩) -
        lk α (G.comp ⟨fun x => (x, 0), by fun_prop⟩) := by
  have hc := isCount_theCount
  let H : C(I × I × I, E) := ⟨fun p => α p.2.1 - G (p.1, p.2.2), by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _))
  have e0 : ∀ e : I, face H 0 e = α.comp ContinuousMap.fst -
      (G.comp ⟨fun v => (e, v), by fun_prop⟩).comp ContinuousMap.snd :=
    fun e => ContinuousMap.ext fun p => rfl
  have e1 : theCount (face H 1 1) = theCount (face H 1 0) := by
    congr 1; ext p : 1
    show α 1 - G (p.1, p.2) = α 0 - G (p.1, p.2)
    rw [hα]
  have s : ∀ e : I, theCount (face H 2 e) = -lk α (G.comp ⟨fun x => (x, e), by fun_prop⟩) :=
    fun e => by
      have e2 : face H 2 e = (α.comp ContinuousMap.fst -
          (G.comp ⟨fun x => (x, e), by fun_prop⟩).comp ContinuousMap.snd).comp
          ContinuousMap.prodSwap := ContinuousMap.ext fun p => rfl
      rw [e2]
      exact hc.swap _ (fun p => sub_ne_zero.2 (hne _ _))
  rw [e0 1, e0 0, s 1, s 0] at key
  unfold lk pass at *
  omega

/-- A curve does not pass a point off it. -/
lemma lk_const (α : C(I, E)) (k : E) (h : ∀ u, α u ≠ k) :
    lk α (ContinuousMap.const I k) = 0 :=
  (isCount_theCount.deg ⟨fun u => α u - k, by fun_prop⟩ (fun u => sub_ne_zero.2 (h u))).1

variable (C : FramedCurve)

/-- The velocity of a curve. -/
def fd (t : ℝ) : ℝ³ := deriv (fun t => C.f t) t

/-- The normal `f' × ν` to a curve and its framing. -/
def Wn (t : ℝ) : ℝ³ := cross (fd C t) (C.ν t)

lemma continuous_Wn : Continuous (Wn C) :=
  continuous_cross (C.f_contDiff.continuous_deriv (by exact_mod_cast le_top))
    C.ν_contDiff.continuous

lemma fd_two_pi : fd C (2 * Real.pi) = fd C 0 := by
  have h := deriv_comp_add_const (f := fun t => C.f t) (2 * Real.pi) 0
  rw [show (fun x => C.f (x + 2 * Real.pi)) = fun t => C.f t from funext C.f_periodic,
    zero_add] at h
  exact h.symm

lemma Wn_two_pi : Wn C (2 * Real.pi) = Wn C 0 := by
  simp [Wn, fd_two_pi]

/-- The frame `f', ν, f' × ν` is positive. -/
lemma D3_Wn_pos (t : ℝ) : 0 < D3 (fd C t) (C.ν t) (Wn C t) := by
  have hu : fd C t ≠ 0 := C.deriv_ne_zero t
  have hn : ∀ c : ℝ, C.ν t ≠ c • fd C t := C.ν_ne t
  rw [Wn, D3_cross]
  set u := fd C t
  set v := C.ν t
  by_contra hle
  push Not at hle
  obtain ⟨k0, k1, k2⟩ : u 1 * v 2 - u 2 * v 1 = 0 ∧ u 2 * v 0 - u 0 * v 2 = 0 ∧
      u 0 * v 1 - u 1 * v 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hs : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    by_contra hs
    push Not at hs
    apply hu
    ext j
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  apply hn ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))
  ext j
  fin_cases j <;> simp only [PiLp.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne'] <;> simp
  · linear_combination (-u 1) * k2 + u 2 * k1
  · linear_combination u 0 * k2 - u 2 * k0
  · linear_combination (-u 0) * k1 + u 1 * k0

/-- The velocity and a rotation of the framing towards `f' × ν` are independent. -/
lemma rot_indep (t θ x y : ℝ)
    (h : x • fd C t + y • (Real.cos θ • C.ν t +
      Real.sin θ • Wn C t) = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨h1, h2, h3⟩ := indep3 (D3_Wn_pos C t).ne' (a := x) (b := y * Real.cos θ)
    (c := y * Real.sin θ) (by rw [← h]; module)
  refine ⟨h1, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma continuous_f : Continuous fun t => C.f t :=
  C.f_contDiff.continuous

lemma continuous_ν : Continuous fun t => C.ν t :=
  C.ν_contDiff.continuous

/-- Push-offs along the rotations of the framing towards `f' × ν` miss the curve. -/
lemma rot_eps : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ τ ∈ Icc (0 : ℝ) 1,
    ∀ a ∈ Icc 0 (2 * Real.pi), ∀ b ∈ Icc 0 (2 * Real.pi),
      C.f a - C.f b ≠ ε • (Real.cos (2 * Real.pi * τ) •
        C.ν b + Real.sin (2 * Real.pi * τ) • Wn C b) := by
  have hg : ContDiff ℝ 1 fun p : ℝ × ℝ => C.f p.2 :=
    (C.f_contDiff.comp contDiff_snd).of_le (by exact_mod_cast le_top)
  exact uniform_ne (fun p => C.f p.2) (fun q => Real.cos (2 * Real.pi * q.1) •
    C.ν q.2.2 + Real.sin (2 * Real.pi * q.1) • Wn C q.2.2) hg
    (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => Real.cos (2 * Real.pi * q.1)).smul
      ((continuous_ν C).comp (by fun_prop))).add
      ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => Real.sin (2 * Real.pi * q.1)).smul
      ((continuous_Wn C).comp (by fun_prop))))
    (fun τ t m => C.f_periodic.int_mul m t)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ h => C.f_inj _ _ h)
    (fun τ _ t x y hxy => by
      rw [← deriv_slice _ hg τ t] at hxy
      exact rot_indep C t _ x y hxy)

lemma D3_lin (u v w w' : ℝ³) (s : ℝ) :
    D3 u v ((1 - s) • w + s • w') = (1 - s) * D3 u v w + s * D3 u v w' := by
  simp only [D3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Push-offs along the segment from a full turn `ν'` of the framing to the full turn towards
`f' × ν` miss the curve. -/
lemma lin_eps (ν' w : ℝ → ℝ³) (hν' : Continuous ν')
    (hpos : ∀ t, 0 < D3 (fd C t) (C.ν t) (w t))
    (hturn : ∀ t, ν' t = Real.cos t • C.ν t + Real.sin t • w t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ Icc 0 (2 * Real.pi), ∀ b ∈ Icc 0 (2 * Real.pi),
        C.f a - C.f b ≠ ε • ((1 - τ) • ν' b +
          τ • (Real.cos b • C.ν b + Real.sin b • Wn C b)) := by
  have hg : ContDiff ℝ 1 fun p : ℝ × ℝ => C.f p.2 :=
    (C.f_contDiff.comp contDiff_snd).of_le (by exact_mod_cast le_top)
  refine uniform_ne (fun p => C.f p.2) (fun q => (1 - q.1) • ν' q.2.2 +
    q.1 • (Real.cos q.2.2 • C.ν q.2.2 + Real.sin q.2.2 • Wn C q.2.2))
    hg (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => 1 - q.1).smul
      (hν'.comp (by fun_prop))).add (continuous_fst.smul
      (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => Real.cos q.2.2).smul
      ((continuous_ν C).comp (by fun_prop))).add
      ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => Real.sin q.2.2).smul
      ((continuous_Wn C).comp (by fun_prop))))))
    (fun τ t m => C.f_periodic.int_mul m t)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ h => C.f_inj _ _ h) (fun τ hτ t x y hxy => ?_)
  rw [← deriv_slice _ hg τ t] at hxy
  simp only at hxy
  rw [hturn] at hxy
  have hA := hpos t
  have hB := D3_Wn_pos C t
  have hD : 0 < D3 (fd C t) (C.ν t) ((1 - τ) • w t + τ • Wn C t) := by
    rw [D3_lin]
    rcases eq_or_lt_of_le hτ.1 with h | h
    · subst h; simpa using hA
    · nlinarith [mul_pos h hB, mul_nonneg (sub_nonneg.2 hτ.2) hA.le]
  obtain ⟨h1, h2, h3⟩ := indep3 hD.ne' (a := x) (b := y * Real.cos t) (c := y * Real.sin t)
    (by rw [← hxy]; unfold fd; module)
  refine ⟨h1, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The meridian of radius `e` about `f 0`, turning from `ν 0` towards `f' × ν`. -/
def meridian (e θ : ℝ) : ℝ³ :=
  C.f 0 + e • (Real.cos θ • C.ν 0 +
    Real.sin θ • Wn C 0)

lemma continuous_meridian (e : ℝ) : Continuous (meridian C e) := by
  unfold meridian; fun_prop

/-- A full turn of the framing towards `f' × ν` adds the passages of the curve over a
meridian. -/
lemma turn_diff (e : ℝ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc 0 (2 * Real.pi),
    ∀ b ∈ Icc 0 (2 * Real.pi), C.f a - C.f b ≠
      e • (Real.cos (2 * Real.pi * τ) • C.ν b +
        Real.sin (2 * Real.pi * τ) • Wn C b)) :
    lk (loopOf _ (continuous_f C)) (loopOf (fun t => C.f t +
        e • (Real.cos t • C.ν t + Real.sin t • Wn C t))
        (by have := continuous_f C; have := continuous_ν C; have := continuous_Wn C
            fun_prop)) -
      lk (loopOf _ (continuous_f C)) (loopOf (fun t => C.f t +
        e • C.ν t)
        (by have := continuous_f C; have := continuous_ν C; fun_prop)) =
      lk (loopOf _ (continuous_f C)) (loopOf _ (continuous_meridian C e)) := by
  have := continuous_f C
  have := continuous_ν C
  have := continuous_Wn C
  have hp2 : Continuous fun p : I × I => 2 * Real.pi * (p.2 : ℝ) := by fun_prop
  have c1 : Continuous fun p : I × I => C.f (2 * Real.pi * p.2) :=
    (continuous_f C).comp hp2
  have c2 : Continuous fun p : I × I => C.ν (2 * Real.pi * p.2) :=
    (continuous_ν C).comp hp2
  have c3 : Continuous fun p : I × I => Wn C (2 * Real.pi * p.2) :=
    (continuous_Wn C).comp hp2
  let G : C(I × I, E) := coords.comp ⟨fun p => C.f (2 * Real.pi * p.2) +
    e • (Real.cos (2 * Real.pi * ((p.1 : ℝ) * p.2)) •
      C.ν (2 * Real.pi * p.2) +
      Real.sin (2 * Real.pi * ((p.1 : ℝ) * p.2)) • Wn C (2 * Real.pi * p.2)), by fun_prop⟩
  have hI : ∀ u : I, 2 * Real.pi * u ∈ Icc 0 (2 * Real.pi) := fun u =>
    ⟨mul_nonneg (by positivity) u.2.1, mul_le_of_le_one_right (by positivity) u.2.2⟩
  have hne : ∀ u p, loopOf _ (continuous_f C) u ≠ G p := by
    intro u p h
    refine he _ ⟨mul_nonneg p.1.2.1 p.2.2.1, mul_le_one₀ p.1.2.2 p.2.2.1 p.2.2.2⟩ _ (hI u) _
      (hI p.2) ?_
    have h' := coords_injective h
    simp only [ContinuousMap.coe_mk] at h'
    rw [h', add_sub_cancel_left]
  have key := lk_square _ (by simp [loopOf]) G hne
  have h1 : G.comp ⟨fun v => (1, v), by fun_prop⟩ = loopOf (fun t => C.f t +
        e • (Real.cos t • C.ν t + Real.sin t • Wn C t))
        (by fun_prop) := by
    ext u : 1; simp [G, loopOf]
  have h0 : G.comp ⟨fun v => (0, v), by fun_prop⟩ = loopOf (fun t => C.f t +
        e • C.ν t) (by fun_prop) := by
    ext u : 1; simp [G, loopOf]
  have hx1 : G.comp ⟨fun x => (x, 1), by fun_prop⟩ = loopOf _ (continuous_meridian C e) := by
    ext u : 1; simp [G, loopOf, meridian, Wn_two_pi]
  have hx0 : G.comp ⟨fun x => (x, 0), by fun_prop⟩ =
      ContinuousMap.const I (coords (C.f 0 +
        e • C.ν 0)) := by
    ext u : 1; simp [G]
  rw [h1, h0, hx1, hx0, lk_const] at key
  · omega
  intro u h
  refine he 0 ⟨le_rfl, zero_le_one⟩ _ (hI u) 0 ⟨le_rfl, by positivity⟩ ?_
  have h' := coords_injective h
  simp only [ContinuousMap.coe_mk] at h'
  rw [h']
  simp

section Chart

variable (C : FramedCurve)

/-- The functional `v ↦ det (v, u, w)`. -/
def detL (u w : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  (u 1 * w 2 - u 2 * w 1) • EuclideanSpace.proj 0 + (u 2 * w 0 - u 0 * w 2) • EuclideanSpace.proj 1
    + (u 0 * w 1 - u 1 * w 0) • EuclideanSpace.proj 2

lemma detL_apply (u w v : ℝ³) : detL u w v = D3 v u w := by
  simp [detL, D3_eq]; ring

lemma hasDerivAt_f (t : ℝ) : HasDerivAt (fun t => C.f t) (fd C t) t :=
  ((C.f_contDiff.differentiable (by simp)) t).hasDerivAt

/-- A point of the curve in the plane of the meridian, close to the centre, is the centre. -/
lemma plane_far : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ,
    D3 (C.f s - C.f 0) (C.ν 0)
      (Wn C 0) = 0 →
    C.f s ≠ C.f 0 →
    r ≤ ‖C.f s - C.f 0‖ := by
  set f := fun t => C.f t with hf
  set ν₀ := C.ν 0
  set W₀ := Wn C 0
  have hd : HasDerivAt (fun s => detL ν₀ W₀ (f s - f 0)) (detL ν₀ W₀ (fd C 0)) 0 :=
    (detL ν₀ W₀).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_f C 0).sub_const (f 0))
  have hne := hd.eventually_ne (c := 0) (by rw [detL_apply]; exact (D3_Wn_pos C 0).ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  have hπ := Real.pi_pos
  let K : Set ℝ := Icc (-Real.pi) Real.pi ∩ {s | δ ≤ |s| ∨ Real.pi ≤ |s|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    ((isClosed_le continuous_const continuous_abs).union
      (isClosed_le continuous_const continuous_abs))
  have hKne : K.Nonempty := ⟨Real.pi, ⟨by linarith, le_rfl⟩, Or.inr (le_abs_self _)⟩
  have hcont : ContinuousOn (fun s => ‖f s - f 0‖) K :=
    (((continuous_f C).sub continuous_const).norm).continuousOn
  obtain ⟨s₁, hs₁, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hKf : ∀ s ∈ K, f s ≠ f 0 := by
    intro s hs h
    obtain ⟨m, hm⟩ := C.f_inj _ _ h
    have hs0 : 0 < |s| := by rcases hs.2 with h | h <;> linarith
    have hsπ : |s| ≤ Real.pi := abs_le.2 hs.1
    rw [zero_add] at hm
    rcases lt_trichotomy m 0 with h0 | h0 | h0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      have := hs.1.1
      nlinarith
    · subst h0; simp [hm] at hs0
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      have := hs.1.2
      nlinarith
  refine ⟨‖f s₁ - f 0‖, norm_pos_iff.2 (sub_ne_zero.2 (hKf s₁ hs₁)), fun s h0 hs => ?_⟩
  set s' := toIcoMod Real.two_pi_pos (-Real.pi) s with hs'
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) s
  have hper : f s' = f s := by
    have : s' = s - toIcoDiv Real.two_pi_pos (-Real.pi) s • (2 * Real.pi) :=
      (self_sub_toIcoDiv_zsmul _ _ _).symm
    rw [this]
    simp only [hf, zsmul_eq_mul]
    rw [show s - (toIcoDiv Real.two_pi_pos (-Real.pi) s : ℝ) * (2 * Real.pi) =
      s + ((-toIcoDiv Real.two_pi_pos (-Real.pi) s : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    rw [C.f_periodic.int_mul]
  have h0' : D3 (f s' - f 0) ν₀ W₀ = 0 := by rw [hper]; exact h0
  have hs2 : f s' ≠ f 0 := by rw [hper]; exact hs
  show ‖f s₁ - f 0‖ ≤ ‖f s - f 0‖
  rw [← hper]
  by_cases hsK : δ ≤ |s'|
  · exact hmin ⟨⟨hmem.1, by linarith [hmem.2]⟩, Or.inl hsK⟩
  · exfalso
    push Not at hsK
    have hs0 : s' ≠ 0 := fun h => hs2 (by rw [h])
    exact hball (by rwa [Real.dist_eq, sub_zero]) hs0 (by rw [detL_apply]; exact h0')

/-- Below `ε₁`, a point of the curve at `f 0 + e (x ν₀ + y W₀)` with `|x|, |y| ≤ 1` is
`f 0` itself. -/
lemma core_eps : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ e ∈ Ioo 0 ε₁, ∀ s x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    C.f s = C.f 0 +
      e • (x • C.ν 0 + y • Wn C 0) → x = 0 ∧ y = 0 := by
  obtain ⟨r, hr, hfar⟩ := plane_far C
  set ν₀ := C.ν 0
  set W₀ := Wn C 0
  refine ⟨r / (‖ν₀‖ + ‖W₀‖ + 1), by positivity, fun e he s x y hx hy h => ?_⟩
  have hS : 0 < ‖ν₀‖ + ‖W₀‖ + 1 := by positivity
  have he2 : e * (‖ν₀‖ + ‖W₀‖ + 1) < r := (lt_div_iff₀ hS).1 he.2
  have hsub : C.f s - C.f 0 = e • (x • ν₀ + y • W₀) := by
    rw [h, add_sub_cancel_left]
  have hz : e • (x • ν₀ + y • W₀) = 0 := by
    rw [← hsub, sub_eq_zero]
    by_contra hne
    have h1 := hfar s (by
      rw [hsub, D3_eq]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring) hne
    rw [hsub, norm_smul, Real.norm_of_nonneg he.1.le] at h1
    have h2 : ‖x • ν₀ + y • W₀‖ ≤ ‖ν₀‖ + ‖W₀‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [norm_nonneg ν₀, norm_nonneg W₀, abs_nonneg x, abs_nonneg y]
    nlinarith [he.1]
  have hz' : x • ν₀ + y • W₀ = 0 := (smul_eq_zero.1 hz).resolve_left he.1.ne'
  exact (indep3 (D3_Wn_pos C 0).ne' (a := 0) (b := x) (c := y)
    (by rw [zero_smul, zero_add]; exact hz')).2

/-- The `ν₀`-coefficient of the off-centre polar chart of the unit disk. -/
def px (b c : ℝ) : ℝ := 1 / 2 * (2 / 3 - b) - (1 / 3 + b) * Real.cos (2 * Real.pi * c)

/-- The `W₀`-coefficient of the off-centre polar chart of the unit disk. -/
def py (b c : ℝ) : ℝ := -((1 / 3 + b) * Real.sin (2 * Real.pi * c))

lemma px_sub_half (b c : ℝ) :
    px b (c - 1 / 2) = (2 / 3 - b) / 2 + (1 / 3 + b) * Real.cos (2 * Real.pi * c) := by
  rw [px, show 2 * Real.pi * (c - 1 / 2) = 2 * Real.pi * c - Real.pi by ring, Real.cos_sub_pi]
  ring

lemma py_sub_half (b c : ℝ) : py b (c - 1 / 2) = (1 / 3 + b) * Real.sin (2 * Real.pi * c) := by
  rw [py, show 2 * Real.pi * (c - 1 / 2) = 2 * Real.pi * c - Real.pi by ring, Real.sin_sub_pi]
  ring

lemma abs_px_le {b c : ℝ} (h0 : -1 / 3 ≤ b) (h1 : b ≤ 2 / 3) : |px b c| ≤ 1 := by
  have h2 := Real.neg_one_le_cos (2 * Real.pi * c)
  have h3 := Real.cos_le_one (2 * Real.pi * c)
  rw [px, abs_le]
  constructor <;> nlinarith

lemma abs_py_le {b c : ℝ} (h0 : -1 / 3 ≤ b) (h1 : b ≤ 2 / 3) : |py b c| ≤ 1 := by
  have h2 := Real.neg_one_le_sin (2 * Real.pi * c)
  have h3 := Real.sin_le_one (2 * Real.pi * c)
  rw [py, abs_le]
  constructor <;> nlinarith

/-- The chart reaches the centre of the disk only at `b = c = 0`. -/
lemma pxy_zero {b c : ℝ} (h0 : -1 / 3 ≤ b) (hc : |c| ≤ 1 / 2) (hx : px b c = 0)
    (hy : py b c = 0) : b = 0 ∧ c = 0 := by
  have hπ := Real.pi_pos
  rw [px] at hx
  rw [py] at hy
  have hB : 1 / 3 + b ≠ 0 := by
    intro h
    rw [h] at hx
    linarith
  have hs : Real.sin (2 * Real.pi * c) = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 hy) with h | h
    · exact absurd h hB
    · exact h
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * c)
  rw [hs] at hsq
  have hcos : Real.cos (2 * Real.pi * c) = 1 := by
    have hm : (Real.cos (2 * Real.pi * c) - 1) * (Real.cos (2 * Real.pi * c) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hm with h | h
    · linarith
    · rw [show Real.cos (2 * Real.pi * c) = -1 by linarith] at hx; linarith
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have hθ := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 hcos
  rw [hcos] at hx
  exact ⟨by linarith, by
    rcases mul_eq_zero.1 hθ with h | h
    · linarith
    · exact h⟩

/-- The curve minus the off-centre polar chart of the meridian disk of radius `e`, in
coordinates centred at the only zero. -/
def Psi (e : ℝ) (p : E) : ℝ³ :=
  C.f (2 * Real.pi * p.1) - (C.f 0 +
    e • (px p.2.1 p.2.2 • C.ν 0 + py p.2.1 p.2.2 • Wn C 0))

lemma continuous_Psi (e : ℝ) : Continuous (Psi C e) := by
  have h1 : Continuous fun p : E => C.f (2 * Real.pi * p.1) :=
    (continuous_f C).comp (by fun_prop)
  unfold Psi px py
  fun_prop

/-- In the box of the chart, `Psi` vanishes only at the centre. -/
lemma Psi_zero {e : ℝ}
    (hcore : ∀ s x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → C.f s =
      C.f 0 + e • (x • C.ν 0 + y • Wn C 0) →
      x = 0 ∧ y = 0)
    {p : E} (h1 : |p.1| ≤ 1 / 2) (h2 : -1 / 3 ≤ p.2.1) (h2' : p.2.1 ≤ 2 / 3)
    (h3 : |p.2.2| ≤ 1 / 2) (h : Psi C e p = 0) : p = 0 := by
  have hπ := Real.pi_pos
  have h' := sub_eq_zero.1 h
  obtain ⟨hx, hy⟩ := hcore _ _ _ (abs_px_le h2 h2') (abs_py_le h2 h2') h'
  rw [hx, hy] at h'
  simp only [zero_smul, add_zero, smul_zero] at h'
  obtain ⟨m, hm⟩ := C.f_inj _ _ h'
  obtain ⟨hb, hc⟩ := pxy_zero h2 h3 hx hy
  have hp1 : p.1 = m := by
    have : 2 * Real.pi * (p.1 - m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hm0 : m = 0 := by
    obtain ⟨k1, k2⟩ := abs_le.1 h1
    rw [hp1] at k1 k2
    have k3 : (-1 : ℝ) < m := by linarith
    have k4 : (m : ℝ) < 1 := by linarith
    have k5 : -1 < m := by exact_mod_cast k3
    have k6 : m < 1 := by exact_mod_cast k4
    omega
  rw [hm0] at hp1
  exact Prod.ext (by simpa using hp1) (Prod.ext hb hc)

/-- `coords` as a linear map. -/
def coordsL : ℝ³ →L[ℝ] E :=
  (EuclideanSpace.proj 1).prod ((EuclideanSpace.proj 2).prod (EuclideanSpace.proj 0))

lemma coordsL_apply (v : ℝ³) : coordsL v = coords v := rfl

lemma coords_sub (u v : ℝ³) : coords (u - v) = coords u - coords v := by
  rw [← coordsL_apply, map_sub]; rfl

/-- The derivative of `Psi` at the centre: columns `2π f'`, `(3e/2) ν₀`, `(2πe/3) W₀`. -/
def PsiD (e : ℝ) : E →L[ℝ] ℝ³ :=
  (2 * Real.pi) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (fd C 0) +
    (3 * e / 2) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (C.ν 0) +
    (2 * Real.pi * e / 3) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (Wn C 0)

lemma hasFDerivAt_Psi (e : ℝ) : HasFDerivAt (Psi C e) (PsiD C e) 0 := by
  have hb : HasFDerivAt (fun p : E => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hc : HasFDerivAt (fun p : E => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have ha : HasFDerivAt (fun p : E => 2 * Real.pi * p.1) _ 0 :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).const_mul
      (2 * Real.pi)
  have hf0 : HasDerivAt (fun t => C.f t) (fd C 0)
      (2 * Real.pi * (0 : E).1) := by
    have := hasDerivAt_f C 0
    simpa using this
  have hf1 := hf0.hasFDerivAt.comp (0 : E) ha
  have hcos := (hc.const_mul (2 * Real.pi)).cos
  have hsin := (hc.const_mul (2 * Real.pi)).sin
  have hx := ((hb.const_sub (2 / 3)).const_mul (1 / 2)).sub ((hb.const_add (1 / 3)).mul hcos)
  have hy := ((hb.const_add (1 / 3)).mul hsin).neg
  have key := hf1.sub (((hx.smul_const (C.ν 0)).add
    (hy.smul_const (Wn C 0))).const_smul e |>.const_add (C.f 0))
  refine key.congr_fderiv ?_
  ext v <;> simp [PsiD] <;> ring

lemma coords_zero : coords 0 = 0 := by
  rw [← coordsL_apply, map_zero]

/-- `Psi` in the coordinates of `E`. -/
def Phi (e : ℝ) (p : E) : E := coords (Psi C e p)

lemma continuous_Phi (e : ℝ) : Continuous (Phi C e) :=
  coords.continuous.comp (continuous_Psi C e)

/-- In the box of the chart, `Phi` vanishes only at the centre. -/
lemma Phi_zero {e : ℝ}
    (hcore : ∀ s x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → C.f s =
      C.f 0 + e • (x • C.ν 0 + y • Wn C 0) →
      x = 0 ∧ y = 0)
    {p : E} (h1 : |p.1| ≤ 1 / 2) (h2 : -1 / 3 ≤ p.2.1) (h2' : p.2.1 ≤ 2 / 3)
    (h3 : |p.2.2| ≤ 1 / 2) (h : Phi C e p = 0) : p = 0 :=
  Psi_zero C hcore h1 h2 h2' h3 (coords_injective (h.trans coords_zero.symm))

/-- The matrix of the derivative of `Phi` at the centre. -/
def PhiM (e : ℝ) : Local.Mat :=
  Matrix.of ![![2 * Real.pi * fd C 0 1, 3 * e / 2 * C.ν 0 1,
      2 * Real.pi * e / 3 * Wn C 0 1],
    ![2 * Real.pi * fd C 0 2, 3 * e / 2 * C.ν 0 2,
      2 * Real.pi * e / 3 * Wn C 0 2],
    ![2 * Real.pi * fd C 0 0, 3 * e / 2 * C.ν 0 0,
      2 * Real.pi * e / 3 * Wn C 0 0]]

lemma det_PhiM (e : ℝ) : (PhiM C e).det =
    2 * Real.pi ^ 2 * e ^ 2 * D3 (fd C 0) (C.ν 0) (Wn C 0) := by
  rw [Matrix.det_fin_three, D3_eq]
  simp [PhiM]
  ring

lemma PhiD_toE (e : ℝ) (v : Fin 3 → ℝ) :
    (coordsL.comp (PsiD C e)) (Local.toE v) = Local.toE ((PhiM C e).mulVec v) := by
  ext <;> simp [coordsL, PsiD, Local.toE, PhiM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring

/-- The centre of the chart in the unit cube. -/
def qc : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 2]

lemma inner_qc : Local.Inner qc := fun j => by fin_cases j <;> norm_num [qc]

lemma toE_vec_qc (p : I × I × I) : Local.toE (Local.vec qc p) =
    ((p.1 : ℝ) - 1 / 2, (p.2.1 : ℝ) - 1 / 3, (p.2.2 : ℝ) - 1 / 2) := by
  simp [Local.toE, Local.vec, qc]

lemma Psi_cube (e a b c : ℝ) : Psi C e (a - 1 / 2, b - 1 / 3, c - 1 / 2) =
    C.f (2 * Real.pi * a - Real.pi) - (C.f 0 +
      e • ((1 / 2 * (1 - b) + b * Real.cos (2 * Real.pi * c)) • C.ν 0 +
        (b * Real.sin (2 * Real.pi * c)) • Wn C 0)) := by
  simp only [Psi]
  rw [px_sub_half, py_sub_half, show 2 * Real.pi * (a - 1 / 2) = 2 * Real.pi * a - Real.pi by ring,
    show (2 / 3 - (b - 1 / 3)) / 2 = 1 / 2 * (1 - b) by ring,
    show 1 / 3 + (b - 1 / 3) = b by ring]

/-- The chart cube: `Phi` on the unit cube, with the zero at `qc`. -/
lemma cube_apply (e : ℝ) (p : I × I × I) :
    Local.cubeMap (Phi C e) (continuous_Phi C e) 0 1 qc p =
      coords (Psi C e ((p.1 : ℝ) - 1 / 2, (p.2.1 : ℝ) - 1 / 3, (p.2.2 : ℝ) - 1 / 2)) := by
  simp [Local.cubeMap, toE_vec_qc, Phi]

/-- The boundary count of the chart cube is `-1`. -/
lemma bd_cube {e : ℝ} (he : 0 < e)
    (hcore : ∀ s x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → C.f s =
      C.f 0 + e • (x • C.ν 0 + y • Wn C 0) →
      x = 0 ∧ y = 0) :
    Local.bd theCount (Local.cubeMap (Phi C e) (continuous_Phi C e) 0 1 qc) = -1 := by
  have hc := isCount_theCount
  have hΦ := continuous_Phi C e
  have hdet : 0 < (PhiM C e).det := by
    rw [det_PhiM]
    have := D3_Wn_pos C 0
    have := Real.pi_pos
    positivity
  have hd : HasFDerivAt (Phi C e) (coordsL.comp (PsiD C e)) 0 :=
    coordsL.hasFDerivAt.comp 0 (hasFDerivAt_Psi C e)
  have h0 : Phi C e 0 = 0 := by
    have hx : px 0 0 = 0 := by simp [px]; norm_num
    have hy : py 0 0 = 0 := by simp [py]
    show coords (C.f (2 * Real.pi * 0) - (C.f 0 +
      e • (px 0 0 • C.ν 0 + py 0 0 • Wn C 0))) = 0
    rw [hx, hy, ← coords_zero]
    simp
  obtain ⟨ρ, hρ, hloc⟩ := bd_local hc (Phi C e) hΦ _ (PhiM C e) (PhiD_toE C e) hdet.ne'
    0 hd h0
  set ε := min ρ 1 / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hερ : ε < ρ := by have := min_le_left ρ 1; linarith
  have hε1 : ε < 1 := by have := min_le_right ρ 1; linarith
  have hbd := hloc ε hε0 hερ qc inner_qc
  let G : C(I × I × I × I, E) := ⟨fun x => Phi C e
      (0 + ((1 - (x.1 : ℝ)) + x.1 * ε) • Local.toE (Local.vec qc x.2)),
    hΦ.comp (continuous_const.add ((by fun_prop : Continuous fun x : I × I × I × I =>
      (1 - (x.1 : ℝ)) + x.1 * ε).smul ((Local.continuous_w qc).comp continuous_snd)))⟩
  have hG : ∀ τ p, Local.OnBd p → G (τ, p) ≠ 0 := by
    rintro ⟨τ, hτ0, hτ1⟩ ⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩, ⟨c, hc0, hc1⟩⟩ hp h
    have hl0 : 0 < 1 - τ + τ * ε := by nlinarith
    have hl1 : 1 - τ + τ * ε ≤ 1 := by nlinarith
    simp only [G, ContinuousMap.coe_mk, toE_vec_qc, zero_add] at h
    have hz := Phi_zero C hcore (p := (1 - τ + τ * ε) • ((a - 1 / 2, b - 1 / 3, c - 1 / 2) : E))
      (by simp only [Prod.smul_fst, smul_eq_mul]; rw [abs_le]; constructor <;> nlinarith)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith)
      (by simp only [Prod.smul_snd, smul_eq_mul]; rw [abs_le]; constructor <;> nlinarith) h
    have hw := (smul_eq_zero.1 hz).resolve_left hl0.ne'
    simp only [Prod.mk_eq_zero] at hw
    obtain ⟨k1, k2, k3⟩ := hw
    rcases hp with (h | h) | (h | h) | (h | h) <;>
      · have := congrArg Subtype.val h
        simp only [Icc.coe_zero, Icc.coe_one] at this
        linarith
  have hsh := Local.bd_homotopy hc G hG
  have s0 : Local.slice G 0 = Local.cubeMap (Phi C e) hΦ 0 1 qc := by
    ext p : 1; simp [Local.slice, G, Local.cubeMap]
  have s1 : Local.slice G 1 = Local.cubeMap (Phi C e) hΦ 0 ε qc := by
    ext p : 1; simp [Local.slice, G, Local.cubeMap]
  rw [s0, s1, hbd, sign_pos hdet] at hsh
  simpa using hsh

lemma continuous_f_shift : Continuous fun t => C.f (t - Real.pi) :=
  (continuous_f C).comp (by fun_prop)

/-- The boundary count of the chart cube is minus the passages of the curve, started at
`-π`, over the meridian. -/
lemma bd_cube_eq {e : ℝ}
    (hcore : ∀ s x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → C.f s =
      C.f 0 + e • (x • C.ν 0 + y • Wn C 0) →
      x = 0 ∧ y = 0) :
    Local.bd theCount (Local.cubeMap (Phi C e) (continuous_Phi C e) 0 1 qc) =
      -lk (loopOf _ (continuous_f_shift C)) (loopOf _ (continuous_meridian C e)) := by
  have hc := isCount_theCount
  set H := Local.cubeMap (Phi C e) (continuous_Phi C e) 0 1 qc with hH
  have F0 : face H 0 1 = face H 0 0 := by
    ext p : 1
    show H (1, p.1, p.2) = H (0, p.1, p.2)
    rw [hH, cube_apply, cube_apply]
    simp only [Icc.coe_one, Icc.coe_zero]
    rw [Psi_cube, Psi_cube, show 2 * Real.pi * 1 - Real.pi = 2 * Real.pi * 0 - Real.pi +
      2 * Real.pi by ring, C.f_periodic]
  have F2 : face H 2 1 = face H 2 0 := by
    ext p : 1
    show H (p.1, p.2, 1) = H (p.1, p.2, 0)
    rw [hH, cube_apply, cube_apply]
    simp only [Icc.coe_one, Icc.coe_zero]
    rw [Psi_cube, Psi_cube]
    simp
  let γ : C(I, E) := ⟨fun a => Phi C e ((a : ℝ) - 1 / 2, 0 - 1 / 3, 0 - 1 / 2),
    (continuous_Phi C e).comp (by fun_prop)⟩
  have hγ : ∀ a, γ a ≠ 0 := by
    rintro ⟨a, ha0, ha1⟩ h
    have hz := Phi_zero C hcore (p := (a - 1 / 2, 0 - 1 / 3, 0 - 1 / 2))
      (by simp only; rw [abs_le]; constructor <;> linarith) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) h
    have := congrArg (fun p : E => p.2.1) hz
    norm_num at this
  have F10 : face H 1 0 = γ.comp ContinuousMap.fst := by
    ext p : 1
    show H (p.1, 0, p.2) = Phi C e ((p.1 : ℝ) - 1 / 2, 0 - 1 / 3, 0 - 1 / 2)
    rw [hH, cube_apply, Phi]
    simp only [Icc.coe_zero]
    rw [Psi_cube, Psi_cube]
    simp
  have F11 : face H 1 1 = (loopOf _ (continuous_f_shift C)).comp ContinuousMap.fst -
      (loopOf _ (continuous_meridian C e)).comp ContinuousMap.snd := by
    ext p : 1
    show H (p.1, 1, p.2) = coords (C.f (2 * Real.pi * p.1 - Real.pi)) -
      coords (meridian C e (2 * Real.pi * p.2))
    rw [hH, cube_apply, ← coords_sub]
    simp only [Icc.coe_one]
    rw [Psi_cube]
    simp [meridian]
  unfold Local.bd
  rw [F0, F2, F10, F11, (hc.deg γ hγ).1]
  unfold lk pass
  ring

/-- A meridian of radius `e` below the bound of `core_eps` has linking number `1` with the
curve. -/
theorem meridian_lk_eq {e : ℝ} (he : 0 < e)
    (hcore : ∀ s x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → C.f s =
      C.f 0 + e • (x • C.ν 0 + y • Wn C 0) →
      x = 0 ∧ y = 0) :
    lk (loopOf _ (continuous_f C)) (loopOf _ (continuous_meridian C e)) = 1 := by
  have h1 := bd_cube C he hcore
  rw [bd_cube_eq C hcore] at h1
  have hsh := lk_family (g := fun p => C.f (p.2 - Real.pi * p.1))
    (M := fun p => meridian C e p.2) ((continuous_f C).comp (by fun_prop))
    ((continuous_meridian C e).comp continuous_snd)
    (fun τ => by
      simp only
      rw [show 2 * Real.pi - Real.pi * τ = 0 - Real.pi * τ + 2 * Real.pi by ring,
        C.f_periodic])
    (fun τ => by simp [meridian]) ?_
    _ _ _ _ (continuous_f C) (continuous_f_shift C) (continuous_meridian C e)
    (continuous_meridian C e) (fun t => by simp) (fun t => by simp) (fun t => rfl)
    (fun t => rfl)
  · rw [hsh]; linarith
  · intro τ _ a _ b _ h
    obtain ⟨hx, hy⟩ := hcore _ _ _ (Real.abs_cos_le_one b) (Real.abs_sin_le_one b) h
    have := Real.sin_sq_add_cos_sq b
    rw [hx, hy] at this
    norm_num at this

end Chart

/-- A small meridian circle around the core links it: their linking number is not `0`. -/
theorem meridian_lk_ne (C : FramedCurve) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ e ∈ Ioo 0 ε₁,
      lk (loopOf _ (continuous_f C)) (loopOf _ (continuous_meridian C e)) ≠ 0 := by
  obtain ⟨ε₁, h₁, hcore⟩ := core_eps C
  refine ⟨ε₁, h₁, fun e he => ?_⟩
  rw [meridian_lk_eq C he.1 (hcore e he)]
  exact one_ne_zero

namespace FramedCurve

/-- The framing number of a framed closed curve: the linking number of the curve with its
push-off along the framing. -/
def framing (C : FramedCurve) : ℤ :=
  framingNumber (fun t => C.f t) (fun t => C.ν t) C.f_contDiff.continuous C.ν_contDiff.continuous

/-- The push-offs of a framed closed curve settle: the framing number exists. -/
theorem exists_isFramingNumber (C : FramedCurve) :
    ∃ n, IsFramingNumber (fun t => C.f t) (fun t => C.ν t) C.f_contDiff.continuous
      C.ν_contDiff.continuous n := by
  obtain ⟨ε₀, hε₀, hne⟩ := family_eps (fun _ => C)
    (C.f_contDiff.comp contDiff_snd) (C.ν_contDiff.comp contDiff_snd)
  exact ⟨_, framing_eq_lk C ε₀ hε₀ fun ε hε a ha b hb =>
    hne ε hε 0 ⟨le_rfl, zero_le_one⟩ a ha b hb⟩

/-- The ends of a smooth family of framed closed curves have the same framing numbers. -/
theorem framing_eq_of_family (F : ℝ → FramedCurve)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).f p.2)
    (hfr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).ν p.2) : (F 0).framing = (F 1).framing := by
  obtain ⟨ε₀, hε₀, hne⟩ := family_eps F hc hfr
  unfold framing
  rw [framingNumber_eq (framing_eq_lk (F 0) ε₀ hε₀ fun ε hε a ha b hb =>
      hne ε hε 0 ⟨le_rfl, zero_le_one⟩ a ha b hb),
    framingNumber_eq (framing_eq_lk (F 1) ε₀ hε₀ fun ε hε a ha b hb =>
      hne ε hε 1 ⟨zero_le_one, le_rfl⟩ a ha b hb)]
  refine lk_family (fun p => (F p.1).f p.2)
    (fun p => (F p.1).f p.2 + (ε₀ / 2) • (F p.1).ν p.2)
    hc.continuous (by have := hc.continuous; have := hfr.continuous; fun_prop)
    (fun τ => by simp) (fun τ => by simp) ?_ _ _ _ _ _ _ _ _ (fun t => rfl) (fun t => rfl)
    (fun t => rfl) (fun t => rfl)
  intro τ hτ a ha b hb e
  exact hne (ε₀ / 2) ⟨by positivity, by linarith⟩ τ hτ a ha b hb (by simp only at e; rw [e]; abel)

/-- One full turn of the framing about the curve changes the framing number. -/
theorem framing_ne_of_fullTurn (C C' : FramedCurve) (w : ℝ → ℝ³) (hf : C'.f = C.f)
    (hpos : ∀ t, 0 < D3 (deriv C.f t) (C.ν t) (w t))
    (hturn : ∀ t : ℝ, C'.ν t = Real.cos t • C.ν t + Real.sin t • w t) :
    C'.framing ≠ C.framing := by
  have cf := continuous_f C
  have cν := continuous_ν C
  have cW := continuous_Wn C
  have cν' := continuous_ν C'
  obtain ⟨ε₁, h₁, hL⟩ := family_eps (fun _ => C)
    (C.f_contDiff.comp contDiff_snd) (C.ν_contDiff.comp contDiff_snd)
  obtain ⟨ε₂, h₂, hL'⟩ := family_eps (fun _ => C')
    (C'.f_contDiff.comp contDiff_snd) (C'.ν_contDiff.comp contDiff_snd)
  obtain ⟨ε₃, h₃, hr⟩ := rot_eps C
  obtain ⟨ε₄, h₄, hl⟩ := lin_eps C (fun t => C'.ν t) w cν' hpos hturn
  obtain ⟨ε₅, h₅, hm⟩ := meridian_lk_ne C
  set ε₀ := min (min (min ε₁ ε₂) (min ε₃ ε₄)) ε₅ with hε₀_def
  have hε₀ : 0 < ε₀ := by simp [ε₀, h₁, h₂, h₃, h₄, h₅]
  have mem : ∀ {δ : ℝ}, ε₀ ≤ δ → ∀ ε ∈ Ioo 0 ε₀, ε ∈ Ioo 0 δ :=
    fun hδ ε hε => ⟨hε.1, hε.2.trans_le hδ⟩
  have he : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨by positivity, by linarith⟩
  have F1 := framingNumber_eq (framing_eq_lk C ε₀ hε₀ fun ε hε a ha b hb =>
    hL ε (mem (by simp [ε₀]) ε hε) 0 ⟨le_rfl, zero_le_one⟩ a ha b hb)
  have F2 := framingNumber_eq (framing_eq_lk C' ε₀ hε₀ fun ε hε a ha b hb =>
    hL' ε (mem (by simp [ε₀]) ε hε) 0 ⟨le_rfl, zero_le_one⟩ a ha b hb)
  have c2 : Continuous fun p : ℝ × ℝ => C.f p.2 := cf.comp continuous_snd
  have c3 : Continuous fun p : ℝ × ℝ => C.ν p.2 := cν.comp continuous_snd
  have c4 : Continuous fun p : ℝ × ℝ => C'.ν p.2 := cν'.comp continuous_snd
  have c5 : Continuous fun p : ℝ × ℝ => Wn C p.2 := cW.comp continuous_snd
  have cf' := continuous_f C'
  have F3 := lk_family (g := fun p => C.f p.2)
    (M := fun p => C.f p.2 + (ε₀ / 2) • ((1 - p.1) • C'.ν p.2 +
      p.1 • (Real.cos p.2 • C.ν p.2 + Real.sin p.2 • Wn C p.2)))
    (f₀ := fun t => C'.f t) (f₁ := fun t => C.f t)
    (m₀ := fun t => C'.f t + (ε₀ / 2) • C'.ν t)
    (m₁ := fun t => C.f t + (ε₀ / 2) • (Real.cos t • C.ν t + Real.sin t • Wn C t))
    c2 (by fun_prop) (fun τ => by simp)
    (fun τ => by simp [Wn_two_pi]) ?_
    cf' cf (by fun_prop) (by fun_prop)
    (fun t => by simp [hf]) (fun t => rfl) (fun t => by simp [hf]) (fun t => by simp)
  · have F4 := turn_diff C (ε₀ / 2) fun τ hτ a ha b hb =>
      hr (ε₀ / 2) (mem (by simp [ε₀]) _ he) τ hτ a ha b hb
    have F5 := hm (ε₀ / 2) (mem (by simp [ε₀]) _ he)
    unfold framing
    rw [F1, F2, F3]
    intro h
    apply F5
    rw [← F4, h, sub_self]
  · intro τ hτ a ha b hb h
    refine hl (ε₀ / 2) (mem (by simp [ε₀]) _ he) τ hτ a ha b hb ?_
    simp only at h
    rw [h, add_sub_cancel_left]

end FramedCurve

end Linking.Framing
