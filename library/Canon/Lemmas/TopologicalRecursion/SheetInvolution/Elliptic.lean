/-
Finite parts at the branchpoints of an elliptic curve.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.Links2.Hyperelliptic.Differential
import Canon.Lemmas.RiemannSurface.DegreeOne
import Canon.Lemmas.TopologicalRecursion.Expansion
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.EllipticPrimitive
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.OddPrimitive

/-!
# Base points at the branchpoints of an elliptic curve

Let the functions `x = m²` and `y` make the curve the smooth model of `y² = P(x)`, for a palindromic
polynomial `P` of degree four without multiple roots, and let the involution be
`ι (x, y) = (1 / x, y / x²)`.  The branchpoints lie over the roots of `P`.  For a root `a` the
integrals of the Weierstrass form with its double pole over `a`, from `o` to `p` and from `ι(o)` to
`ι(p)`, have the sum

`y (1 / a - a) / (2 (x - a) (x - 1 / a)) + C`

at `p`, with a constant `C` that depends on `o` and `a`.  If `o` is a branchpoint, and the integrals
are taken as their finite parts in `√(u - u(o))`, where `u = log m`, then `C = 0` for all roots.

## Main results

* `TopologicalRecursion.PalindromicCurve.exists_hasFinitePart_form`: the constants vanish.
* `TopologicalRecursion.PalindromicCurve.integralAlong_add_integralAlong_comp`: the constants of the
  other base points.
* `TopologicalRecursion.PalindromicCurve.integralAlong_add_integralAlong_comp_of_mem_ramification`:
  the branchpoints from which the integrals converge.
-/

noncomputable section

open Polynomial Filter Set FurtherTheory Published2.Hyperelliptic
open FurtherTheory.RiemannRelations Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion.PalindromicCurve

/-- On the curve `y² = P(x)` the coefficient of the Weierstrass form is the derivative of
`-y / (2 (x - a))` with respect to `dx / y`, up to `P''(x) / 24`. -/
theorem coefficient_eq {P : ℂ[X]} {a s : ℂ} (hP : P.Monic) (h4 : P.natDegree = 4)
    (hr : P.reverse = P) (ha : P.eval a = 0) (hs : s ≠ a) : coefficient P a s =
      P.eval s / (2 * (s - a) ^ 2) - P.derivative.eval s / (4 * (s - a)) +
        P.derivative.derivative.eval s / 24 := by
  obtain ⟨b, c, rfl⟩ := exists_eq_of_reverse hP h4 hr
  have h1 : a ^ 4 + b * a ^ 3 + c * a ^ 2 + b * a + 1 = 0 := by simpa using ha
  have h2 : s - a ≠ 0 := sub_ne_zero.2 hs
  rw [coefficient]
  simp
  field_simp
  linear_combination (-96) * h1

/-- The inverse of a root of a palindromic polynomial is a root. -/
theorem eval_inv_eq_zero {P : ℂ[X]} {a : ℂ} (hr : P.reverse = P) (ha : P.eval a = 0) :
    P.eval a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]
    rwa [h0] at ha
  have : Invertible a := invertibleOfNonzero h0
  have h1 := (eval₂_reverse_eq_zero_iff (RingHom.id ℂ) a P).2 ha
  rwa [hr, invOf_eq_inv] at h1

/-- A holomorphic function has a holomorphic square root where it is not zero. -/
theorem exists_analyticAt_sq_eq {H : ℂ → ℂ} {a : ℂ} (hH : AnalyticAt ℂ H a) (h0 : H a ≠ 0) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k a ∧ ∀ᶠ w in 𝓝 a, k w ^ 2 = H w := by
  obtain ⟨r, hr⟩ : ∃ r, r ^ 2 = H a := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have h1 : AnalyticAt ℂ (fun w => H w / H a) a := hH.div_const
  refine ⟨fun w => r * Complex.exp (Complex.log (H w / H a) / 2),
    analyticAt_const.fun_mul ((h1.clog (by simp [h0])).div_const.cexp), ?_⟩
  filter_upwards [hH.continuousAt.eventually_ne h0] with w hw
  rw [mul_pow, hr, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (div_ne_zero hw h0), mul_div_cancel₀ _ h0]

/-- Let `b` be a simple root of the polynomial `P`.  A continuous function `Y` with `Y² = P(X)`,
where `X = b exp (2 z²)` and `z` tends to `0`, is an odd function of `z`. -/
theorem exists_eq_mul_sq {P : ℂ[X]} {b : ℂ} (hb : P.eval b = 0) (hb' : P.derivative.eval b ≠ 0)
    (hb0 : b ≠ 0) {z Y : ℝ → ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (hzc : ContinuousOn z (Ioc 0 1))
    (hY : ContinuousOn Y (Ioc 0 1))
    (hYX : ∀ s ∈ Ioc (0 : ℝ) 1, Y s ^ 2 = P.eval (b * Complex.exp (2 * z s ^ 2))) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ᶠ s in 𝓝[>] 0, Y s = z s * k (z s ^ 2) := by
  set f : ℂ → ℂ := fun w => P.eval (b * Complex.exp (2 * w)) with hf
  have hf0 : f 0 = 0 := by simp [hf, hb]
  have hfa : AnalyticAt ℂ f 0 :=
    (P.differentiable.analyticAt _).fun_comp (f := fun w => b * Complex.exp (2 * w)) (by fun_prop)
  have hfd : deriv f 0 = P.derivative.eval b * (2 * b) := by
    have h := (P.hasDerivAt (b * Complex.exp (2 * 0))).comp (0 : ℂ)
      ((((hasDerivAt_id (0 : ℂ)).const_mul 2).cexp).const_mul b)
    rw [show f = (fun w => P.eval w) ∘ fun w => b * Complex.exp (2 * id w) from rfl, h.deriv]
    simp [mul_comm]
  have hD := analyticAt_dslope_self hfa
  have hD0 : dslope f 0 0 ≠ 0 := by
    rw [dslope_same, hfd]
    exact mul_ne_zero hb' (mul_ne_zero two_ne_zero hb0)
  have hD1 : ∀ w, w * dslope f 0 w = f w := fun w => by
    have h := sub_smul_dslope f 0 w
    rwa [sub_zero, smul_eq_mul, hf0, sub_zero] at h
  obtain ⟨k, hk, hk2⟩ := exists_analyticAt_sq_eq hD hD0
  have hk0 : k 0 ≠ 0 := fun h => hD0 (by rw [← hk2.self_of_nhds, h, zero_pow two_ne_zero])
  have hz2 : Tendsto (fun s => z s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hz.mono_right nhdsWithin_le_nhds).pow 2
  obtain ⟨ε, hε : 0 < ε, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hz2.eventually (hk2.and (hk.eventually_analyticAt.and
      (hk.continuousAt.eventually_ne hk0)))).and
        ((hz.eventually self_mem_nhdsWithin).and (Ioc_mem_nhdsGT zero_lt_one)))
  have h4 : Ioo 0 ε ⊆ Ioc (0 : ℝ) 1 := fun s hs => (h3 hs).2.2
  have h5 : ∀ s ∈ Ioo 0 ε, z s ≠ 0 := fun s hs => (h3 hs).2.1
  have h6 : ContinuousOn (fun s => Y s / z s) (Ioo 0 ε) := (hY.mono h4).div (hzc.mono h4) h5
  have h7 : ContinuousOn (fun s => k (z s ^ 2)) (Ioo 0 ε) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := k) (f := fun s => z s ^ 2)
      (h3 hs).1.2.1.continuousAt (((hzc.mono h4).pow 2) s hs)
  have h8 : EqOn ((fun s => Y s / z s) ^ 2) ((fun s => k (z s ^ 2)) ^ 2) (Ioo 0 ε) := fun s hs => by
    simp only [Pi.pow_apply]
    rw [(h3 hs).1.1, div_pow, hYX s (h4 hs), show P.eval (b * Complex.exp (2 * z s ^ 2)) =
      z s ^ 2 * dslope f 0 (z s ^ 2) from (hD1 (z s ^ 2)).symm,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (h5 s hs))]
  rcases isPreconnected_Ioo.eq_or_eq_neg_of_sq_eq h6 h7 h8 (fun hs => (h3 hs).1.2.2) with h9 | h9
  · refine ⟨k, hk, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    have h10 : Y s / z s = k (z s ^ 2) := h9 hs
    rw [← h10, mul_div_cancel₀ _ (h5 s hs)]
  · refine ⟨fun w => -k w, hk.fun_neg, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    have h10 : Y s / z s = -k (z s ^ 2) := h9 hs
    rw [← h10, mul_div_cancel₀ _ (h5 s hs)]

/-- **The finite part with an odd primitive.**  If the primitive is an odd function of the
coordinate near the other end point, then the finite part is its value. -/
theorem hasFinitePart_of_hasDerivAt_of_odd {z f F : ℝ → ℂ} {G : ℂ → ℂ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (hf : ContinuousOn f (Ioc 0 1))
    (hF : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (f t) t) (hG : MeromorphicAt G 0)
    (hodd : ∀ w, G (-w) = -G w) (h : ∀ᶠ s in 𝓝[>] 0, F s = G (z s)) : HasFinitePart z f (F 1) := by
  have hI : ∀ s ∈ Ioc (0 : ℝ) 1, uIcc s 1 ⊆ Ioc 0 1 := fun s hs =>
    ordConnected_Ioc.uIcc_subset hs (right_mem_Ioc.2 zero_lt_one)
  have h1 := hasFinitePart_of_odd hz (fun s hs => (hf.mono (hI s hs)).intervalIntegrable) hG
    (k := 0) (d := F 1) (Eventually.of_forall fun w => by rw [hodd, add_neg_cancel]) (by
      filter_upwards [h, Ioc_mem_nhdsGT zero_lt_one] with s hs h2
      rw [← hs]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t (hI s h2 ht))
        (hf.mono (hI s h2)).intervalIntegrable)
  simpa using h1

/-- A function whose logarithmic derivative is `u`. -/
theorem eq_mul_exp_integral {u φ : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ t * u t) t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    φ s = φ 0 * Complex.exp (∫ t in (0 : ℝ)..s, u t) := by
  set v : ℝ → ℂ := IccExtend zero_le_one (domRestrict (Icc 0 1) u)
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.1 hu).Icc_extend'
  have hvu : ∀ t ∈ Icc (0 : ℝ) 1, v t = u t := fun t ht => IccExtend_of_mem _ _ ht
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => Complex.exp (-∫ s in (0 : ℝ)..t, v s) * φ t) 0 t := fun t ht => by
    refine ((hv.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.cexp.mul (hφ t ht)).congr_deriv ?_
    rw [hvu t ht]
    ring
  have h2 := constant_of_has_deriv_right_zero
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) s hs
  rw [← intervalIntegral.integral_congr (f := v) fun t ht => hvu t (by
    rw [uIcc_of_le hs.1] at ht
    exact ⟨ht.1, ht.2.trans hs.2⟩)]
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul,
    Complex.exp_neg] at h2
  rw [← h2]
  field_simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ[X]}
  {U : Set X} {x ℓ y f : X → ℂ} {σ : X → X} {γ : ℝ → X} {t : ℝ} {a : ℂ}

/-- A holomorphic function along a path. -/
theorem hasDerivAt_comp (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ t)) :
    HasDerivAt (f ∘ γ) (deriv (f ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) * velocity γ t)
      t := by
  have h1 : DifferentiableAt ℂ (f ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) :=
    differentiableAt_comp_symm (mem_chart_target ℂ (γ t)) (by
      rwa [(chartAt ℂ (γ t)).left_inv (mem_chart_source ℂ (γ t))])
  have h2 := ((contDiffAt_chart hγ t).differentiableAt one_ne_zero).hasDerivAt
  have h3 := (h1.hasDerivAt.scomp t h2).congr_of_eventuallyEq
    (FurtherNotions.InversionForms.comp_eventuallyEq hγ.continuous.continuousAt)
  rwa [smul_eq_mul, mul_comm] at h3

/-- The coordinates of the curve `y² = P(x)` along a path: `dx = y dz` and `2 dy = P'(x) dz`. -/
theorem hasDerivAt_affinePiece (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ U) :
    HasDerivAt (x ∘ γ) (y (γ t) * formAlong (pieceCoeff P 1 x y) γ t) t ∧
      HasDerivAt (y ∘ γ) (P.derivative.eval (x (γ t)) * formAlong (pieceCoeff P 1 x y) γ t / 2)
        t := by
  obtain ⟨h1, h2⟩ := h.pieceCoeff_mul 1 ht
  rw [eval_one] at h1 h2
  refine ⟨(hasDerivAt_comp hγ ((h.mdifferentiableOn_x _ ht).mdifferentiableAt
    (h.isOpen.mem_nhds ht))).congr_deriv ?_, (hasDerivAt_comp hγ
      ((h.mdifferentiableOn_y _ ht).mdifferentiableAt (h.isOpen.mem_nhds ht))).congr_deriv ?_⟩
  · rw [formAlong]
    linear_combination (-velocity γ t) * h1
  · rw [formAlong]
    linear_combination (-velocity γ t / 2) * h2

/-- A function of `x`, times the holomorphic form `dx / y`, is continuous along a path. -/
theorem continuousAt_comp_mul (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ U) {u : ℂ → ℂ} (hu : ContinuousAt u (x (γ t))) :
    ContinuousAt (fun t => u (x (γ t)) * formAlong (pieceCoeff P 1 x y) γ t) t :=
  (ContinuousAt.comp (f := x ∘ γ) hu (hasDerivAt_affinePiece h hγ ht).1.continuousAt).mul
    (continuousAt_formAlong hγ (h.analyticAt_chartCoeff 1 ht))

/-- The Weierstrass form along a path and along its image under the involution. -/
theorem formAlong_form (h : IsAffinePiece (curvePolynomial P) U x y) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (ht : γ t ∈ U) (h0 : x (γ t) ≠ 0) (h1 : y (γ t) ≠ 0) :
    formAlong (form P a x y) γ t =
        coefficient P a (x (γ t)) * formAlong (pieceCoeff P 1 x y) γ t ∧
      formAlong (form P a x y) (σ ∘ γ) t =
        -(coefficient P a (x (γ t))⁻¹ * formAlong (pieceCoeff P 1 x y) γ t) := by
  have : IsManifold 𝓘(ℂ) 1 X := .of_le (n := ω) (by simp)
  have h2 := (RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen h.mdifferentiableOn_x (γ t)
    (mem_chart_target ℂ (γ t)) (mem_of_eq_of_mem ((chartAt ℂ (γ t)).left_inv
      (mem_chart_source ℂ (γ t))) ht)).differentiableAt
  have h3 := (contDiffAt_chart hγ t).differentiableAt one_ne_zero
  have hf (δ : ℝ → X) : formAlong (form P a x y) δ t =
      coefficient P a (x (δ t)) * x (δ t) / y (δ t) * formAlong (dlog x) δ t := mul_assoc _ _ _
  rw [hf, hf, FurtherNotions.InversionForms.formAlong_dlog_comp hσ h2 h0 hγ.continuous.continuousAt h3,
    FurtherNotions.InversionForms.formAlong_dlog h2 hγ.continuous.continuousAt h3, logDeriv_apply,
    (hasDerivAt_affinePiece h hγ ht).1.deriv, Function.comp_apply, Function.comp_apply, hσ.map_x,
    hσy _ ht h0]
  constructor <;> field_simp

/-- The derivative of `y (1 / a - a) / (2 (x - a) (x - 1 / a))` along a path. -/
theorem hasDerivAt_primitive_comp (hP : P.Monic) (h4 : P.natDegree = 4) (hr : P.reverse = P)
    (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ U) (h0 : x (γ t) ≠ 0) (h1 : x (γ t) ≠ a)
    (h2 : x (γ t) ≠ a⁻¹) (h3 : y (γ t) ≠ 0) :
    HasDerivAt (fun s => primitive a (x (γ s)) (y (γ s)))
      ((coefficient P a (x (γ t)) - coefficient P a (x (γ t))⁻¹) *
        formAlong (pieceCoeff P 1 x y) γ t) t := by
  obtain ⟨h5, h6⟩ := hasDerivAt_affinePiece h hγ ht
  refine (hasDerivAt_primitive hP h4 hr ha h5 h6 ?_ h0 h1 h2 h3).congr_deriv ?_
  · filter_upwards [hγ.continuous.continuousAt.eventually_mem (h.isOpen.mem_nhds ht)] with s hs
      using h.mem _ hs
  · simp only [Function.comp_apply]
    field_simp

/-- The coefficient of the form, less that at the image under the involution, is continuous. -/
theorem continuousAt_coefficient_sub {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ a) (h2 : s ≠ a⁻¹) :
    ContinuousAt (fun s => coefficient P a s - coefficient P a s⁻¹) s :=
  (continuousAt_coefficient h1).sub ((continuousAt_coefficient fun h3 =>
    h2 (inv_eq_iff_eq_inv.1 h3)).comp (continuousAt_inv₀ h0))

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The ramification points at which `m` is finite and not zero are the points with `y = 0`. -/
theorem mem_ramification_iff_eq_zero (h : IsAffinePiece (curvePolynomial P) U x y) {p : X}
    (hp : p ∈ U) (h0 : x p ≠ 0) : p ∈ S.ramification ↔ y p = 0 := by
  have hpp : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have : IsManifold 𝓘(ℂ) 1 X := .of_le (n := ω) (by simp)
  have h1 : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) :=
    RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen h.mdifferentiableOn_x p
      (mem_chart_target ℂ p) (mem_of_eq_of_mem hpp hp)
  have h2 : p ∈ S.ramification ↔ S.du p = 0 := by
    rw [S.mem_ramification]
    refine (EynardOrantin.meromorphicOrderAt_pos_iff (analyticAt_du (S := S) h1 h0)).trans ?_
    rw [chartCoeff_self]
  have h3 : S.du p = 0 ↔ deriv (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = 0 := by
    have h4 : S.du p = deriv (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) / x p / (2 : ℕ) := by
      rw [EynardOrantin.SpectralCurve.du, dlog, logDeriv_apply, Function.comp_apply,
        extChartAt_to_inv]
      rfl
    rw [h4, div_eq_zero_iff, div_eq_zero_iff]
    simp [h0]
  rw [h2, h3]
  refine ⟨fun h4 => not_not.1 fun h5 => h.deriv_ne_zero hp (i := 1) (j := 0) (by simp) (by
    rw [eval_pderiv_curvePolynomial]
    exact mul_ne_zero two_ne_zero h5) h4, fun h4 => ?_⟩
  have h5 := (h.pieceCoeff_mul 1 hp).1
  rw [h4, mul_zero, eval_one, one_mul] at h5
  exact h5.symm

variable {z : ℝ → ℂ}

/-- Along a path from a ramification point `m²` is `m(o)² exp (2 z²)`, where `z = √(u - u(o))`. -/
theorem eq_mul_exp_of_mem_ramification (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : x (γ s) = x (γ 0) * Complex.exp (2 * z s ^ 2) := by
  have : IsManifold 𝓘(ℂ) 1 X := .of_le (n := ω) (by simp)
  have hdu := continuousOn_formAlong hγ fun s hs => analyticAt_du (S := S)
    (RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen h.mdifferentiableOn_x (γ s)
      (mem_chart_target ℂ (γ s)) (mem_of_eq_of_mem
        ((chartAt ℂ (γ s)).left_inv (mem_chart_source ℂ (γ s))) (hγU s hs).1)) (hγU s hs).2
  rw [hz2 s hs, ← intervalIntegral.integral_const_mul]
  refine eq_mul_exp_integral (φ := x ∘ γ) (continuousOn_const.mul hdu) (fun t ht => ?_) hs
  refine (hasDerivAt_comp hγ ((h.mdifferentiableOn_x _ (hγU t ht).1).mdifferentiableAt
    (h.isOpen.mem_nhds (hγU t ht).1))).congr_deriv ?_
  change _ = x (γ t) * (2 * (dlog x (γ t) / (2 : ℕ) * velocity γ t))
  rw [dlog, logDeriv_apply, Function.comp_apply, extChartAt_to_inv]
  have := (hγU t ht).2
  push_cast
  field_simp
  exact mul_comm _ _

/-- The coordinate `√(u - u(o))` along a path from the ramification point `o` tends to `0` and is
not zero. -/
theorem tendsto_of_mem_ramification (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    Tendsto z (𝓝[>] 0) (𝓝[≠] 0) := by
  have h2 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h3 := (hz 0 h2).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    rwa [show z 0 = 0 by simpa using hz2 0 h2] at h3
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs (h3 : z s = 0)
    have hs' := Ioc_subset_Icc_self hs
    have h4 := eq_mul_exp_of_mem_ramification S h hγ hγU hz2 hs'
    rw [h3, zero_pow two_ne_zero, mul_zero, Complex.exp_zero, mul_one] at h4
    have h5 : y (γ s) ^ 2 = P.eval (x (γ s)) := h.mem _ (hγU s hs').1
    have h6 : y (γ 0) ^ 2 = P.eval (x (γ 0)) := h.mem _ (hγU 0 h2).1
    rw [h4, ← h6, (mem_ramification_iff_eq_zero S h (hγU 0 h2).1 (hγU 0 h2).2).1 h0,
      zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at h5
    exact h1 s hs ((mem_ramification_iff_eq_zero S h (hγU s hs').1 (hγU s hs').2).2 h5)

/-- **Functions that are odd in `y`.**  Let the path `γ` lead from a ramification point `o` to `p`,
and let the function `F(x, y)` change its sign with `y`.  Then the finite part of the integral of
`dF` over `γ`, in the coordinate `√(u - u(o))`, is the value of `F` at `p`, without a constant. -/
theorem hasFinitePart_of_neg (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    {F : ℂ → ℂ → ℂ} (hF : ∀ u v : ℂ → ℂ, AnalyticAt ℂ u 0 → AnalyticAt ℂ v 0 →
      MeromorphicAt (fun w => F (u w) (v w)) 0) (hodd : ∀ u v, F u (-v) = -F u v) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioc 0 1))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun s => F (x (γ s)) (y (γ s))) (f t) t) :
    HasFinitePart z f (F (x (γ 1)) (y (γ 1))) := by
  have hI : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have h2 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hy2 : ∀ s ∈ Icc (0 : ℝ) 1, y (γ s) ^ 2 = P.eval (x (γ s)) := fun s hs =>
    h.mem _ (hγU s hs).1
  have h5 : P.eval (x (γ 0)) = 0 := by
    rw [← hy2 0 h2, (mem_ramification_iff_eq_zero S h (hγU 0 h2).1 (hγU 0 h2).2).1 h0,
      zero_pow two_ne_zero]
  have hexp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := eq_mul_exp_of_mem_ramification S h hγ hγU hz2 hs
  have hz0 := tendsto_of_mem_ramification S h hγ hγU h0 h1 hz hz2
  obtain ⟨k, hk, hk1⟩ := exists_eq_mul_sq h5
    ((separable_iff.1 h.separable _).resolve_left (not_not.2 h5)) (hγU 0 h2).2 hz0 (hz.mono hI)
    (Y := fun s => y (γ s)) (fun s hs => (hasDerivAt_affinePiece h hγ
      (hγU s (hI hs)).1).2.continuousAt.continuousWithinAt) fun s hs => by
        rw [hy2 s (hI hs), hexp (hI hs)]
  refine hasFinitePart_of_hasDerivAt_of_odd hz0 hf hd
    (hF (fun w => x (γ 0) * Complex.exp (2 * w ^ 2)) (fun w => w * k (w ^ 2)) (by fun_prop)
      (analyticAt_id.fun_mul (AnalyticAt.fun_comp (g := k) (f := fun w => w ^ 2) (by simpa using hk)
        (by fun_prop)))) (fun w => by rw [neg_sq, neg_mul, hodd]) ?_
  filter_upwards [hk1, Ioc_mem_nhdsGT zero_lt_one] with s hs h6
  rw [← hs, ← hexp (hI h6)]

/-- The finite part of the integral of `-d(y / (2 (x - a)))`. -/
theorem hasFinitePart_quotient (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    (ha : ∀ s ∈ Ioc (0 : ℝ) 1, x (γ s) ≠ a) :
    HasFinitePart z (fun t => (P.eval (x (γ t)) / (2 * (x (γ t) - a) ^ 2) -
      P.derivative.eval (x (γ t)) / (4 * (x (γ t) - a))) * formAlong (pieceCoeff P 1 x y) γ t)
      (-(y (γ 1) / (2 * (x (γ 1) - a)))) := by
  have hF (u v : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
      MeromorphicAt (fun w => -(v w / (2 * (u w - a)))) 0 :=
    (hv.meromorphicAt.fun_div (analyticAt_const.fun_mul
      (hu.fun_sub analyticAt_const)).meromorphicAt).fun_neg
  refine hasFinitePart_of_neg S h hγ hγU h0 h1 hz hz2 (F := fun u v => -(v / (2 * (u - a)))) hF
    (fun u v => congrArg _ (neg_div _ _)) (fun t ht => ?_) fun t ht => ?_
  all_goals
    have ht' := (hγU t (Ioc_subset_Icc_self ht)).1
    have h2 := sub_ne_zero.2 (ha t ht)
  · have h3 : 2 * (x (γ t) - a) ^ 2 ≠ 0 := by simpa
    have h4 : 4 * (x (γ t) - a) ≠ 0 := by simpa
    exact (continuousAt_comp_mul h hγ ht' (u := fun s => P.eval s / (2 * (s - a) ^ 2) -
      P.derivative.eval s / (4 * (s - a))) (by fun_prop (disch := assumption))).continuousWithinAt
  · obtain ⟨h3, h4⟩ := hasDerivAt_affinePiece h hγ ht'
    have h5 : y (γ t) ^ 2 = P.eval (x (γ t)) := h.mem _ ht'
    refine ((h4.fun_div ((h3.sub_const a).const_mul 2)
      (mul_ne_zero two_ne_zero h2)).fun_neg).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [← h5]
    field_simp
    ring

/-- The finite part of the integral of `d(y (1 / a - a) / (2 (x - a) (x - 1 / a)))`. -/
theorem hasFinitePart_primitive (hP : P.Monic) (h4 : P.natDegree = 4) (hr : P.reverse = P)
    (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    (hy : ∀ s ∈ Ioc (0 : ℝ) 1, x (γ s) ≠ a ∧ x (γ s) ≠ a⁻¹ ∧ y (γ s) ≠ 0) :
    HasFinitePart z (fun t => (coefficient P a (x (γ t)) - coefficient P a (x (γ t))⁻¹) *
      formAlong (pieceCoeff P 1 x y) γ t) (primitive a (x (γ 1)) (y (γ 1))) := by
  refine hasFinitePart_of_neg S h hγ hγU h0 h1 hz hz2 (fun u v hu hv => ?_)
    (fun u v => by rw [primitive, primitive]; ring) (fun t ht => ?_) fun t ht => ?_
  · exact (hv.fun_mul analyticAt_const).meromorphicAt.fun_div ((analyticAt_const.fun_mul
      (hu.fun_sub analyticAt_const)).fun_mul (hu.fun_sub analyticAt_const)).meromorphicAt
  all_goals
    obtain ⟨h2, h3⟩ := hγU t (Ioc_subset_Icc_self ht)
    obtain ⟨h5, h6, h7⟩ := hy t ht
  · exact (continuousAt_comp_mul h hγ h2 (continuousAt_coefficient_sub h3 h5 h6)).continuousWithinAt
  · exact hasDerivAt_primitive_comp hP h4 hr ha h hγ h2 h3 h5 h6 h7

/-- At the points of the curve that are not ramification points `y ≠ 0`, so that `x` is no root. -/
theorem ne_of_notMem_ramification (hr : P.reverse = P) (ha : P.eval a = 0)
    (h : IsAffinePiece (curvePolynomial P) U x y) {p : X} (hp : p ∈ U) (h0 : x p ≠ 0)
    (h1 : p ∉ S.ramification) : x p ≠ a ∧ x p ≠ a⁻¹ ∧ y p ≠ 0 := by
  have h2 : y p ≠ 0 := fun h3 => h1 ((mem_ramification_iff_eq_zero S h hp h0).2 h3)
  have h3 : P.eval (x p) ≠ 0 := fun h4 =>
    h2 ((pow_eq_zero_iff two_ne_zero).1 ((h.mem _ hp).trans h4))
  exact ⟨fun h4 => h3 (h4 ▸ ha), fun h4 => h3 (h4 ▸ eval_inv_eq_zero hr ha), h2⟩

/-- **The constants vanish.**  On the curve `y² = P(x)`, where `x = m²`, with the involution
`ι (x, y) = (1 / x, y / x²)`, let the path `γ` lead from any ramification point `o` to `p`.  For
each root `a` of `P` the finite parts of the integrals of the Weierstrass form with its double pole
over `a`, from `o` to `p` and from `ι(o)` to `ι(p)`, in the coordinate `√(u - u(o))`, have the sum
`y (1 / a - a) / (2 (x - a) (x - 1 / a))` at `p`. -/
theorem exists_hasFinitePart_form (hP : P.Monic) (h4 : P.natDegree = 4) (hr : P.reverse = P)
    (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    ∃ c₁ c₂, HasFinitePart z (formAlong (form P a x y) γ) c₁ ∧
      HasFinitePart z (formAlong (form P a x y) (σ ∘ γ)) c₂ ∧
      c₁ + c₂ = primitive a (x (γ 1)) (y (γ 1)) := by
  have hI : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hy (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    ne_of_notMem_ramification S hr ha h (hγU t (hI ht)).1 (hγU t (hI ht)).2 (h1 t ht)
  have hf (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    formAlong_form (a := a) h hσ hσy hγ (hγU t (hI ht)).1 (hγU t (hI ht)).2 (hy t ht).2.2
  have hz0 := tendsto_of_mem_ramification S h hγ hγU h0 h1 hz hz2
  have hadd {f g : ℝ → ℂ} {c d : ℂ} (r s : ℂ) (hf : HasFinitePart z f c)
      (hg : HasFinitePart z g d) :
      HasFinitePart z (fun t => r * f t + s * g t) (r * c + s * d) := by
    simpa using hasFinitePart_sum ![r, s] hz0 (f := ![f, g]) (c := ![c, d])
      (Fin.forall_fin_two.2 ⟨hf, hg⟩)
  have h2 : IntervalIntegrable (fun t => P.derivative.derivative.eval (x (γ t)) *
      formAlong (pieceCoeff P 1 x y) γ t) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact (continuousAt_comp_mul h hγ (hγU t ht).1
        P.derivative.derivative.continuous.continuousAt).continuousWithinAt
  have e1 := (hadd 1 (1 / 24) (hasFinitePart_quotient S h hγ hγU h0 h1 hz hz2 fun t ht =>
    (hy t ht).1) (hasFinitePart_of_intervalIntegrable hz0 h2)).congr
      (h := formAlong (form P a x y) γ) fun t ht => by
        rw [(hf t ht).1, coefficient_eq hP h4 hr ha (hy t ht).1]
        ring
  refine ⟨_, _, e1, (hadd 1 (-1) (hasFinitePart_primitive S hP h4 hr ha h hγ hγU h0 h1 hz hz2 hy)
    e1).congr fun t ht => ?_, by ring⟩
  beta_reduce
  rw [(hf t ht).1, (hf t ht).2]
  ring

/-- **The constants of other base points.**  If the base point `o` does not lie over `a` or `1 / a`,
then these integrals converge.  Their sum is the value of this function at `p`, less that at `o`. -/
theorem integralAlong_add_integralAlong_comp (hP : P.Monic)
    (h4 : P.natDegree = 4) (hr : P.reverse = P) (ha : P.eval a = 0)
    (h : IsAffinePiece (curvePolynomial P) U x y) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (h2 : x (γ 0) ≠ a) (h3 : x (γ 0) ≠ a⁻¹) :
    IntervalIntegrable (formAlong (form P a x y) γ) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (formAlong (form P a x y) (σ ∘ γ)) MeasureTheory.volume 0 1 ∧
      integralAlong (form P a x y) γ + integralAlong (form P a x y) (σ ∘ γ) =
        primitive a (x (γ 1)) (y (γ 1)) - primitive a (x (γ 0)) (y (γ 0)) := by
  have hI : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hy (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    ne_of_notMem_ramification S hr ha h (hγU t (hI ht)).1 (hγU t (hI ht)).2 (h1 t ht)
  have hf (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    formAlong_form (a := a) h hσ hσy hγ (hγU t (hI ht)).1 (hγU t (hI ht)).2 (hy t ht).2.2
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x (γ t) ≠ a ∧ x (γ t) ≠ a⁻¹ := by
    rcases ht.1.eq_or_lt with rfl | h5
    · exact ⟨h2, h3⟩
    · exact ⟨(hy t ⟨h5, ht.2⟩).1, (hy t ⟨h5, ht.2⟩).2.1⟩
  have hi {u : ℂ → ℂ} (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt u (x (γ t))) :
      IntervalIntegrable (fun t => u (x (γ t)) * formAlong (pieceCoeff P 1 x y) γ t)
        MeasureTheory.volume 0 1 := ContinuousOn.intervalIntegrable fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact (continuousAt_comp_mul h hγ (hγU t ht).1 (hu t ht)).continuousWithinAt
  have i1 := hi (u := coefficient P a) fun t ht => continuousAt_coefficient (hx t ht).1
  have i2 := hi (u := fun s => coefficient P a s⁻¹) fun t ht => (continuousAt_coefficient fun h5 =>
    (hx t ht).2 (inv_eq_iff_eq_inv.1 h5)).comp (continuousAt_inv₀ (hγU t ht).2)
  have e1 : IntervalIntegrable (formAlong (form P a x y) γ) MeasureTheory.volume 0 1 :=
    i1.congr fun t ht => (hf t (by rwa [uIoc_of_le zero_le_one] at ht)).1.symm
  have e2 : IntervalIntegrable (formAlong (form P a x y) (σ ∘ γ)) MeasureTheory.volume 0 1 :=
    i2.neg.congr fun t ht => (hf t (by rwa [uIoc_of_le zero_le_one] at ht)).2.symm
  have e3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t => primitive a (x (γ t)) (y (γ t))) (fun t ht => by
      obtain ⟨h5, h6⟩ := hasDerivAt_affinePiece h hγ (hγU t ht).1
      have h7 : 2 * (x (γ t) - a) * (x (γ t) - 1 / a) ≠ 0 := mul_ne_zero
        (mul_ne_zero two_ne_zero (sub_ne_zero.2 (hx t ht).1))
        (sub_ne_zero.2 (by rw [one_div]; exact (hx t ht).2))
      exact ((h6.continuousAt.mul continuousAt_const).div ((continuousAt_const.mul
        (h5.continuousAt.sub continuousAt_const)).mul (h5.continuousAt.sub continuousAt_const))
          h7).continuousWithinAt) (fun t ht => by
      have ht' := Ioo_subset_Ioc_self ht
      exact hasDerivAt_primitive_comp hP h4 hr ha h hγ (hγU t (hI ht')).1 (hγU t (hI ht')).2
        (hy t ht').1 (hy t ht').2.1 (hy t ht').2.2) (by simpa only [sub_mul] using i1.sub i2)
  refine ⟨e1, e2, ((intervalIntegral.integral_add e1 e2).symm.trans
    (intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_))).trans e3⟩
  rw [uIoc_of_le zero_le_one] at ht
  rw [(hf t ht).1, (hf t ht).2]
  ring

/-- **Base points at another branchpoint.**  If the ramification point `o` does not lie over `a` or
`1 / a`, then these integrals converge, and they have this sum. -/
theorem integralAlong_add_integralAlong_comp_of_mem_ramification (hP : P.Monic)
    (h4 : P.natDegree = 4) (hr : P.reverse = P) (ha : P.eval a = 0)
    (h : IsAffinePiece (curvePolynomial P) U x y) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (h2 : x (γ 0) ≠ a) (h3 : x (γ 0) ≠ a⁻¹) :
    IntervalIntegrable (formAlong (form P a x y) γ) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (formAlong (form P a x y) (σ ∘ γ)) MeasureTheory.volume 0 1 ∧
      integralAlong (form P a x y) γ + integralAlong (form P a x y) (σ ∘ γ) =
        primitive a (x (γ 1)) (y (γ 1)) := by
  have h5 := hγU 0 (left_mem_Icc.2 zero_le_one)
  have h6 := integralAlong_add_integralAlong_comp S hP h4 hr ha h hσ hσy hγ hγU h1 h2 h3
  have h7 : primitive a (x (γ 0)) (y (γ 0)) = 0 := by
    rw [(mem_ramification_iff_eq_zero S h h5.1 h5.2).1 h0, primitive, zero_mul, zero_div]
  rwa [h7, sub_zero] at h6

end TopologicalRecursion.PalindromicCurve
