/-
Sums of a holomorphic function over the roots of a monic polynomial are analytic functions of
its coefficients.
-/
import Canon.Lemmas.SymmetricProduct.RootsOpen
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Units

/-!
# Sums over the roots are analytic in the coefficients

For a holomorphic function `g` on an open set of complex numbers, the sum of the values of `g`
at the roots of the monic polynomial `P_e = X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` is an analytic
function of the tuple `e` of lower coefficients, as long as the roots stay in the domain of `g`.
The roots themselves are not even differentiable functions of `e` where they collide; their
symmetric functions are.

The proof writes the sum, near a given `e₀`, as a sum of integrals of `g P_e' / P_e` over small
circles about the roots of `P_{e₀}` (the Cauchy integral formula), and shows that each integral
is analytic in `e` by passing through the Banach algebra of the continuous functions on the
circle, where inversion is analytic at the units.

## Main results

* `SymmetricProductSpace.analyticAt_circleIntegral_logDeriv`: the integral of `g P_e' / P_e`
  over a circle without roots of `P_{e₀}` is analytic in `e` at `e₀`.
* `SymmetricProductSpace.sum_circleIntegral_logDeriv`: the integrals of `g P' / P` over the
  boundaries of disjoint discs that contain all roots of `P` add up to `2 π i` times the sum of
  the values of `g` at the roots.
* `SymmetricProductSpace.analyticAt_sum_roots`: the sum of the values of `g` at the roots of
  `P_e` is analytic in `e`.
-/

open Polynomial Topology Metric Real

namespace SymmetricProductSpace

variable {d : ℕ}

/-! ### Analytic dependence on the coefficients -/

/-- The image of the monic polynomial with the lower coefficients `e` under a linear map into
a normed space is an analytic function of `e`. -/
theorem analyticAt_linearMap_monicPolynomial {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (T : ℂ[X] →ₗ[ℂ] A) (e₀ : Fin d → ℂ) :
    AnalyticAt ℂ (fun e : Fin d → ℂ => T (monicPolynomial e)) e₀ := by
  have h : (fun e : Fin d → ℂ => T (monicPolynomial e)) =
      fun e => T (X ^ d) + ∑ i : Fin d, e i • T (X ^ (i : ℕ)) := by
    funext e
    simp [monicPolynomial, C_mul', map_sum]
  rw [h]
  refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt e₀).smul
    analyticAt_const

/-- The ring inverse of a continuous complex function without zeros is its pointwise inverse. -/
theorem ringInverse_apply_of_isUnit {K : Type*} [TopologicalSpace K] {f : C(K, ℂ)}
    (hf : IsUnit f) (x : K) : (Ring.inverse f) x = (f x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hf
  rw [Ring.inverse_unit]
  have h : (u : C(K, ℂ)) x * (↑u⁻¹ : C(K, ℂ)) x = 1 := by
    rw [← ContinuousMap.mul_apply, u.mul_inv, ContinuousMap.one_apply]
  exact eq_inv_of_mul_eq_one_right h

/-- Integration over an interval against a continuous weight, along a continuous path in a
compact space, is a continuous linear functional on the continuous functions on this space. -/
theorem exists_continuousLinearMap_intervalIntegral {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {κ : ℝ → K} (hκ : Continuous κ) {w : ℝ → ℂ} (hw : Continuous w) (a b : ℝ) :
    ∃ L : C(K, ℂ) →L[ℂ] ℂ, ∀ h : C(K, ℂ), L h = ∫ θ in a..b, w θ * h (κ θ) := by
  have hc : ∀ h : C(K, ℂ), Continuous fun θ => w θ * h (κ θ) := fun h =>
    hw.mul (h.continuous.comp hκ)
  obtain ⟨B, hB⟩ :=
    isCompact_uIcc.exists_bound_of_continuousOn (hw.continuousOn (s := Set.uIcc a b))
  refine ⟨LinearMap.mkContinuousOfExistsBound
    { toFun := fun h => ∫ θ in a..b, w θ * h (κ θ)
      map_add' := fun h h' => ?_
      map_smul' := fun r h => ?_ } ⟨B * |b - a|, fun h => ?_⟩, fun h => rfl⟩
  · simp only [ContinuousMap.add_apply, mul_add]
    exact intervalIntegral.integral_add ((hc h).intervalIntegrable a b)
      ((hc h').intervalIntegrable a b)
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r]
    exact intervalIntegral.integral_const_mul r _
  · have hle : ∀ θ ∈ Set.uIoc a b, ‖w θ * h (κ θ)‖ ≤ B * ‖h‖ := fun θ hθ => by
      rw [norm_mul]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB θ (Set.uIoc_subset_uIcc hθ))
      exact mul_le_mul (hB θ (Set.uIoc_subset_uIcc hθ)) (h.norm_coe_le_norm _) (norm_nonneg _) hB0
    calc ‖∫ θ in a..b, w θ * h (κ θ)‖ ≤ B * ‖h‖ * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = B * |b - a| * ‖h‖ := by ring

/-- The integral of `g z * (P_e'(z) / P_e(z))` over a circle on which the monic polynomial
`P_{e₀}` has no zero is an analytic function of the lower coefficients `e` near `e₀`. -/
theorem analyticAt_circleIntegral_logDeriv {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere c ρ)) {e₀ : Fin d → ℂ}
    (h₀ : ∀ z ∈ sphere c ρ, (monicPolynomial e₀).eval z ≠ 0) :
    AnalyticAt ℂ (fun e : Fin d → ℂ => ∮ z in C(c, ρ),
      g z * ((monicPolynomial e).derivative.eval z / (monicPolynomial e).eval z)) e₀ := by
  let φ : ℂ[X] →ₐ[ℂ] C(sphere c ρ, ℂ) := toContinuousMapOnAlgHom (sphere c ρ)
  have hΦ : AnalyticAt ℂ (fun e : Fin d → ℂ => φ (monicPolynomial e)) e₀ :=
    analyticAt_linearMap_monicPolynomial φ.toLinearMap e₀
  have hΨ : AnalyticAt ℂ (fun e : Fin d → ℂ => φ (derivative (monicPolynomial e))) e₀ :=
    analyticAt_linearMap_monicPolynomial (φ.toLinearMap ∘ₗ derivative) e₀
  have hφ : ∀ (p : ℂ[X]) (x : sphere c ρ), φ p x = p.eval (x : ℂ) := fun p x => rfl
  have hu : IsUnit (φ (monicPolynomial e₀)) := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    exact fun x => h₀ x x.2
  have hinv : AnalyticAt ℂ (fun e : Fin d → ℂ => Ring.inverse (φ (monicPolynomial e))) e₀ := by
    have h := analyticAt_inverse (𝕜 := ℂ) hu.unit
    rw [hu.unit_spec] at h
    exact AnalyticAt.fun_comp (g := Ring.inverse)
      (f := fun e : Fin d → ℂ => φ (monicPolynomial e)) h hΦ
  let κ : ℝ → sphere c ρ := fun θ => ⟨circleMap c ρ θ, circleMap_mem_sphere c hρ θ⟩
  have hκ : Continuous κ := (continuous_circleMap c ρ).subtype_mk _
  have hw : Continuous fun θ => deriv (circleMap c ρ) θ * g (circleMap c ρ θ) := by
    have h1 : Continuous fun θ => g (circleMap c ρ θ) :=
      hg.comp_continuous (continuous_circleMap c ρ) (circleMap_mem_sphere c hρ)
    have h2 : Continuous (deriv (circleMap c ρ)) := by
      rw [funext (deriv_circleMap c ρ)]
      exact (continuous_circleMap 0 ρ).mul continuous_const
    exact h2.mul h1
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_intervalIntegral hκ hw 0 (2 * π)
  have hF : AnalyticAt ℂ (fun e : Fin d → ℂ =>
      L (φ (derivative (monicPolynomial e)) * Ring.inverse (φ (monicPolynomial e)))) e₀ :=
    (L.analyticAt _).fun_comp (hΨ.mul hinv)
  refine hF.congr ?_
  have hopen : ∀ᶠ e in 𝓝 e₀, IsUnit (φ (monicPolynomial e)) :=
    hΦ.continuousAt.eventually (Units.isOpen.mem_nhds hu)
  filter_upwards [hopen] with e he
  rw [hL]
  simp only [circleIntegral, ContinuousMap.mul_apply, ringInverse_apply_of_isUnit he, hφ,
    smul_eq_mul, κ]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [div_eq_mul_inv]
  ring

/-! ### The Cauchy integral formula for sums of simple poles -/

/-- A function of the form `g z / (z - w)`, with `g` differentiable on a closed disc and `w` off
its boundary circle, is integrable on this circle. -/
theorem circleIntegrable_mul_one_div_sub {c w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall c ρ)) (hw : w ∉ sphere c ρ) :
    CircleIntegrable (fun z => g z * (1 / (z - w))) c ρ := by
  refine ContinuousOn.circleIntegrable hρ ((hg.continuousOn.mono sphere_subset_closedBall).mul
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_))
  exact sub_ne_zero.2 (by rintro rfl; exact hw hz)

/-- The Cauchy integral formula: the integral of `g z / (z - w)` over a circle around a point
`w` of the open disc is `2 π i g(w)`, for `g` differentiable on the closed disc. -/
theorem circleIntegral_mul_one_div_sub_of_mem_ball {c w : ℂ} {ρ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall c ρ)) (hw : w ∈ ball c ρ) :
    ∮ z in C(c, ρ), g z * (1 / (z - w)) = 2 * π * Complex.I * g w := by
  have h := hg.circleIntegral_sub_inv_smul hw
  simp only [smul_eq_mul] at h
  simp only [one_div, mul_comm (g _)]
  exact h

/-- The Cauchy integral theorem: the integral of `g z / (z - w)` over a circle is zero when `w`
lies outside the closed disc, for `g` differentiable on the closed disc. -/
theorem circleIntegral_mul_one_div_sub_of_notMem_closedBall {c w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall c ρ)) (hw : w ∉ closedBall c ρ) :
    ∮ z in C(c, ρ), g z * (1 / (z - w)) = 0 := by
  refine DiffContOnCl.circleIntegral_eq_zero hρ (DifferentiableOn.diffContOnCl ?_)
  refine DifferentiableOn.mono ?_ closure_ball_subset_closedBall
  exact hg.mul ((differentiableOn_const 1).div (differentiableOn_id.sub (differentiableOn_const w))
    fun z hz => sub_ne_zero.2 (by rintro rfl; exact hw hz))

/-- A point of the open disc of radius `ρ` about `b` lies outside the closed disc of radius
`ρ` about `a`, when the distance of `a` and `b` exceeds `2 ρ`. -/
theorem notMem_closedBall_of_mem_ball {a b w : ℂ} {ρ : ℝ} (hab : 2 * ρ < dist a b)
    (hw : w ∈ ball b ρ) : w ∉ closedBall a ρ := by
  intro h
  have h1 := dist_triangle_left a b w
  have h2 := mem_ball.1 hw
  have h3 := mem_closedBall.1 h
  linarith

/-- For finitely many centres at mutual distances greater than `2 ρ`, a function `g`
differentiable on the closed discs of radius `ρ` about them, and a multiset `m` of points of the
open discs: the integrals of `g z * ∑ 1 / (z - w)`, the sum over the points `w` of `m`, over the
circles of radius `ρ` about the centres add up to `2 π i` times the sum of the values of `g`
at the points of `m`. -/
theorem sum_circleIntegral_sum_one_div_sub {T : Finset ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : ∀ a ∈ T, DifferentiableOn ℂ g (closedBall a ρ))
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ρ < dist a b) (m : Multiset ℂ)
    (hm : ∀ w ∈ m, ∃ a ∈ T, w ∈ ball a ρ) :
    (∀ a ∈ T, CircleIntegrable (fun z => g z * (m.map fun w => 1 / (z - w)).sum) a ρ) ∧
      ∑ a ∈ T, ∮ z in C(a, ρ), g z * (m.map fun w => 1 / (z - w)).sum =
        2 * π * Complex.I * (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨fun a _ => ?_, ?_⟩
    · simp
    · simp [circleIntegral]
  | cons w m ih =>
    obtain ⟨hint, hsum⟩ := ih fun v hv => hm v (Multiset.mem_cons_of_mem hv)
    obtain ⟨a₀, ha₀, hwa₀⟩ := hm w (Multiset.mem_cons_self w m)
    have hout : ∀ a ∈ T, a ≠ a₀ → w ∉ closedBall a ρ := fun a ha hne =>
      notMem_closedBall_of_mem_ball (hT a ha a₀ ha₀ hne) hwa₀
    have hsph : ∀ a ∈ T, w ∉ sphere a ρ := fun a ha hw => by
      by_cases hne : a = a₀
      · subst hne
        exact (ne_of_lt (mem_ball.1 hwa₀)) (mem_sphere.1 hw)
      · exact hout a ha hne (sphere_subset_closedBall hw)
    have hw1 : ∀ a ∈ T, CircleIntegrable (fun z => g z * (1 / (z - w))) a ρ := fun a ha =>
      circleIntegrable_mul_one_div_sub hρ.le (hg a ha) (hsph a ha)
    have hfun : ∀ z : ℂ, g z * ((w ::ₘ m).map fun v => 1 / (z - v)).sum =
        g z * (1 / (z - w)) + g z * (m.map fun v => 1 / (z - v)).sum := fun z => by
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add]
    simp only [hfun]
    refine ⟨fun a ha => (hw1 a ha).add (hint a ha), ?_⟩
    have hadd : ∀ a ∈ T, ∮ z in C(a, ρ), (g z * (1 / (z - w)) +
        g z * (m.map fun v => 1 / (z - v)).sum) =
        (∮ z in C(a, ρ), g z * (1 / (z - w))) +
          ∮ z in C(a, ρ), g z * (m.map fun v => 1 / (z - v)).sum := fun a ha =>
      circleIntegral.integral_add (hw1 a ha) (hint a ha)
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, hsum, Multiset.map_cons,
      Multiset.sum_cons, mul_add]
    congr 1
    rw [Finset.sum_eq_single_of_mem a₀ ha₀ fun a ha hne =>
      circleIntegral_mul_one_div_sub_of_notMem_closedBall hρ.le (hg a ha) (hout a ha hne)]
    exact circleIntegral_mul_one_div_sub_of_mem_ball (hg a₀ ha₀) hwa₀

/-- The argument principle for a monic polynomial all of whose roots lie in disjoint discs:
the integrals of `g z * (P'(z) / P(z))` over the boundary circles of the discs add up to
`2 π i` times the sum of the values of `g` at the roots of `P`, for `g` differentiable on the
closed discs. -/
theorem sum_circleIntegral_logDeriv {T : Finset ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : ∀ a ∈ T, DifferentiableOn ℂ g (closedBall a ρ))
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ρ < dist a b) {e : Fin d → ℂ}
    (he : ∀ w ∈ (monicPolynomial e).roots, ∃ a ∈ T, w ∈ ball a ρ) :
    ∑ a ∈ T, ∮ z in C(a, ρ),
        g z * ((monicPolynomial e).derivative.eval z / (monicPolynomial e).eval z) =
      2 * π * Complex.I * ((monicPolynomial e).roots.map g).sum := by
  rw [← (sum_circleIntegral_sum_one_div_sub hρ hg hT _ he).2]
  refine Finset.sum_congr rfl fun a ha => circleIntegral.integral_congr hρ.le fun z hz => ?_
  have hne : (monicPolynomial e).eval z ≠ 0 := fun h0 => by
    obtain ⟨b, hb, hzb⟩ := he z (mem_roots_monicPolynomial.2 h0)
    by_cases hab : a = b
    · subst hab
      exact (ne_of_lt (mem_ball.1 hzb)) (mem_sphere.1 hz)
    · exact notMem_closedBall_of_mem_ball (hT a ha b hb hab) hzb (sphere_subset_closedBall hz)
  rw [(IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hne]

/-! ### The theorem -/

/-- **Sums over the roots are analytic in the coefficients.**  For a function `g` holomorphic
on an open set `Ω` of complex numbers, the sum of the values of `g` at the roots, counted with
multiplicity, of the monic polynomial `X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` is an analytic
function of the coefficients `e` near every `e₀` whose polynomial has all its roots in `Ω`. -/
theorem analyticAt_sum_roots {Ω : Set ℂ} (hΩ : IsOpen Ω) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g Ω) {e₀ : Fin d → ℂ}
    (h₀ : ∀ z ∈ (monicPolynomial e₀).roots, z ∈ Ω) :
    AnalyticAt ℂ (fun e : Fin d → ℂ => ((monicPolynomial e).roots.map g).sum) e₀ := by
  classical
  set T : Finset ℂ := (monicPolynomial e₀).roots.toFinset with hTdef
  obtain ⟨ρ, hρ, hΩρ, hTρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (∀ a ∈ T, closedBall a ρ ⊆ Ω) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ρ < dist a b := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a ∈ T, closedBall a ρ ⊆ Ω := by
      rw [Filter.eventually_all_finset]
      intro a ha
      obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (hΩ.mem_nhds (h₀ a (Multiset.mem_toFinset.1 ha)))
      filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hε)] with ρ hρ
      exact (closedBall_subset_closedBall hρ).trans hsub
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ρ < dist a b := by
      rw [Filter.eventually_all_finset]
      intro a ha
      rw [Filter.eventually_all_finset]
      intro b hb
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun ρ h => absurd hab h
      · have hc : ContinuousAt (fun ρ : ℝ => 2 * ρ) 0 :=
          (continuous_const.mul continuous_id).continuousAt
        have hlt : (2 : ℝ) * 0 < dist a b := by simpa using dist_pos.2 hab
        filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const hlt)] with ρ hρ _
        exact hρ
    have h3 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := eventually_mem_nhdsWithin
    exact (h3.and (h1.and h2)).exists
  have hg' : ∀ a ∈ T, DifferentiableOn ℂ g (closedBall a ρ) := fun a ha => hg.mono (hΩρ a ha)
  have hA : AnalyticAt ℂ (fun e : Fin d → ℂ => (2 * π * Complex.I)⁻¹ * ∑ a ∈ T,
      ∮ z in C(a, ρ),
        g z * ((monicPolynomial e).derivative.eval z / (monicPolynomial e).eval z)) e₀ := by
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a ha =>
      analyticAt_circleIntegral_logDeriv hρ.le
        ((hg' a ha).continuousOn.mono sphere_subset_closedBall) fun z hz h0 => ?_)
    have hzT : z ∈ T := Multiset.mem_toFinset.2 (mem_roots_monicPolynomial.2 h0)
    have hza : dist z a = ρ := mem_sphere.1 hz
    by_cases hne : z = a
    · rw [hne, dist_self] at hza
      exact hρ.ne hza
    · have := hTρ z hzT a ha hne
      linarith
  refine hA.congr ?_
  have hW : IsOpen (⋃ a ∈ T, ball a ρ) := isOpen_biUnion fun a _ => isOpen_ball
  have hmem : e₀ ∈ {e : Fin d → ℂ | ∀ z ∈ (monicPolynomial e).roots, z ∈ ⋃ a ∈ T, ball a ρ} :=
    fun z hz => Set.mem_biUnion (Multiset.mem_toFinset.2 hz) (mem_ball_self hρ)
  filter_upwards [(isOpen_setOf_roots_subset hW).mem_nhds hmem] with e he
  have he' : ∀ w ∈ (monicPolynomial e).roots, ∃ a ∈ T, w ∈ ball a ρ := fun w hw => by
    simpa using he w hw
  rw [sum_circleIntegral_logDeriv hρ hg' hTρ he', inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

end SymmetricProductSpace
