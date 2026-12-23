/-
The integrals from the branchpoints of an elliptic curve.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Iterated
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Elliptic

/-!
# Integrals from the branchpoints of an elliptic curve

Let the functions `x = m²` and `y` make the curve the smooth model of `y² = P(x)`, for a palindromic
polynomial `P` of degree four without multiple roots, and let the involution be
`ι (x, y) = (1 / x, y / x²)`.  For every root `a` of `P` the integrals of the Weierstrass form with
its double pole over `a`, from `o` to `p` and from `ι(o)` to `ι(p)`, have the sum

`y (1 / a - a) / (2 (x - a) (x - 1 / a)) + C`

at `p`, with a constant `C`.  If `o` is a branchpoint, and the integrals are the values of the
primitives that change their sign with the sheets, then `C = 0` for every root, also for the root
below `o`, where the form has its pole.

## Main results

* `TopologicalRecursion.PalindromicCurve.exists_hasBranchIntegral_form`: the constants vanish.
* `TopologicalRecursion.PalindromicCurve.branchIntegral_add_branchIntegral_comp`: the same formula
  for the integrals as functions of the path and the form.
-/

noncomputable section

open Polynomial Filter Set Published2.Hyperelliptic MeasureTheory
open FurtherTheory.RiemannRelations Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion.PalindromicCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {P : ℂ[X]} {U : Set X} {x ℓ y : X → ℂ} {σ : X → X} {γ : ℝ → X} {a : ℂ} {g : ℕ}
  {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- **The exchange of the sheets** at a branchpoint keeps `x` and changes the sign of `y`. -/
theorem eventually_conj (h : IsAffinePiece (curvePolynomial P) U x y) {p : X} (hp : p ∈ U)
    (h0 : x p ≠ 0) (hr : p ∈ S.ramification) : ∀ᶠ w in 𝓝 (chartAt ℂ p p),
      x ((chartAt ℂ p).symm (S.conj p w)) = x ((chartAt ℂ p).symm w) ∧
        y ((chartAt ℂ p).symm (S.conj p w)) = -y ((chartAt ℂ p).symm w) := by
  set ψ := (chartAt ℂ p).symm
  set e := chartAt ℂ p p
  have hpe : ψ e = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hte : e ∈ (chartAt ℂ p).target := mem_chart_target ℂ p
  have hy0 : y p = 0 := (mem_ramification_iff_eq_zero S h hp h0).1 hr
  obtain ⟨c0, ca, cd, cdu, -⟩ := S.isDeckInvolution_conj p hr
  change S.conj p e = e at c0
  change AnalyticAt ℂ (S.conj p) e at ca
  change deriv (S.conj p) e = -1 at cd
  have hx : AnalyticAt ℂ (x ∘ ψ) e := RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen
    h.mdifferentiableOn_x p hte (mem_of_eq_of_mem hpe hp)
  have hy : AnalyticAt ℂ (y ∘ ψ) e := RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen
    h.mdifferentiableOn_y p hte (mem_of_eq_of_mem hpe hp)
  have hc : Tendsto (S.conj p) (𝓝 e) (𝓝 e) := by simpa only [c0] using ca.continuousAt.tendsto
  have hU : ∀ᶠ w in 𝓝 e, ψ w ∈ U ∧ (x ∘ ψ) w ≠ 0 :=
    (((chartAt ℂ p).continuousAt_symm hte).eventually_mem
      (h.isOpen.mem_nhds (mem_of_eq_of_mem hpe hp))).and
        (hx.continuousAt.eventually_ne (by rwa [Function.comp_apply, hpe]))
  have h1 : ∀ᶠ w in 𝓝 e, HasDerivAt (fun w => (x ∘ ψ) (S.conj p w) / (x ∘ ψ) w) 0 w := by
    have h2 := EynardOrantin.chartCoeff_du x p (c := (2 : ℕ))
    filter_upwards [hU, hc.eventually hU, cdu, h2, hc.eventually h2, ca.eventually_analyticAt,
      hx.eventually_analyticAt, hc.eventually hx.eventually_analyticAt]
      with w e1 e2 e3 e4 e5 e6 e7 e8
    refine ((e8.differentiableAt.hasDerivAt.comp w e6.differentiableAt.hasDerivAt).fun_div
      e7.differentiableAt.hasDerivAt e1.2).congr_deriv ?_
    rw [e4, e5] at e3
    change logDeriv (x ∘ ψ) (S.conj p w) / _ * _ = logDeriv (x ∘ ψ) w / _ at e3
    rw [logDeriv_apply, logDeriv_apply] at e3
    have e9 := e1.2
    have e10 := e2.2
    field_simp at e3
    rw [e3]
    exact div_eq_zero_iff.2 (.inl (sub_self _))
  obtain ⟨k, hk⟩ := exists_eventually_eq_of_hasDerivAt_zero (h1.filter_mono nhdsWithin_le_nhds)
  have hk1 : k = 1 := by
    have h2 := h1.self_of_nhds.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {e}ᶜ))
    have h3 := tendsto_nhds_unique (h2.congr' hk) tendsto_const_nhds
    rw [← h3, c0, div_self hU.self_of_nhds.2]
  have h2 : HasDerivAt (fun w => ((y ∘ ψ) ∘ S.conj p) w - (y ∘ ψ) w)
      (deriv (y ∘ ψ) e * -1 - deriv (y ∘ ψ) e) e := by
    refine (HasDerivAt.comp e ?_ (cd ▸ ca.differentiableAt.hasDerivAt)).fun_sub
      hy.differentiableAt.hasDerivAt
    rw [c0]
    exact hy.differentiableAt.hasDerivAt
  have h3 : deriv (y ∘ ψ) e * -1 - deriv (y ∘ ψ) e ≠ 0 := by
    have h4 : deriv (y ∘ ψ) e ≠ 0 := h.deriv_ne_zero hp (i := 0) (j := 1) (by simp) (by
      have h5 : P.derivative.eval (x p) ≠ 0 :=
        (separable_iff.1 h.separable _).resolve_left fun h6 =>
          h6 ((h.mem _ hp).symm.trans (by rw [hy0, zero_pow two_ne_zero]))
      simpa [curvePolynomial, Derivation.map_aeval, eval_aeval_X] using h5)
    intro h5
    exact h4 (by linear_combination (-1 / 2) * h5)
  have h4 : ∀ᶠ w in 𝓝[≠] e, x (ψ (S.conj p w)) = x (ψ w) ∧ y (ψ (S.conj p w)) = -y (ψ w) := by
    filter_upwards [hk, h2.eventually_ne (c := 0) h3, hU.filter_mono nhdsWithin_le_nhds,
      (hc.eventually hU).filter_mono nhdsWithin_le_nhds] with w e1 e2 e3 e4
    have e5 : x (ψ (S.conj p w)) = x (ψ w) := by
      rwa [hk1, div_eq_one_iff_eq e3.2] at e1
    refine ⟨e5, ?_⟩
    have e6 : y (ψ (S.conj p w)) ^ 2 = P.eval (x (ψ (S.conj p w))) := h.mem _ e4.1
    have e7 : y (ψ w) ^ 2 = P.eval (x (ψ w)) := h.mem _ e3.1
    rw [e5, ← e7] at e6
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 e6).resolve_left fun e8 => e2 (sub_eq_zero.2 e8)
  refine eventually_nhdsWithin_iff.1 h4 |>.mono fun w hw => ?_
  rcases eq_or_ne w e with rfl | hwe
  · simp [c0, hpe, hy0]
  · exact hw hwe

/-- **The primitive of the Weierstrass form at a branchpoint** changes its sign with the sheets, and
it is `-y / (2 (x - a))` up to something that tends to zero. -/
theorem exists_primitive_form (hP : P.Monic) (h4 : P.natDegree = 4) (hr : P.reverse = P)
    (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y) {p : X} (hp : p ∈ U)
    (h0 : x p ≠ 0) (hS : p ∈ S.ramification) : ∃ Q : ℂ → ℂ,
      (∀ᶠ w in 𝓝[≠] (chartAt ℂ p p), HasDerivAt Q (chartCoeff (form P a x y) p w) w) ∧
      Tendsto (fun w => Q w + Q (S.conj p w)) (𝓝[≠] (chartAt ℂ p p)) (𝓝 0) ∧
      Tendsto (fun w => Q w + y ((chartAt ℂ p).symm w) / (2 * (x ((chartAt ℂ p).symm w) - a)))
        (𝓝[≠] (chartAt ℂ p p)) (𝓝 0) := by
  set ψ := (chartAt ℂ p).symm
  set e := chartAt ℂ p p
  have hpe : ψ e = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hte : e ∈ (chartAt ℂ p).target := mem_chart_target ℂ p
  have hx : AnalyticAt ℂ (x ∘ ψ) e := RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen
    h.mdifferentiableOn_x p hte (mem_of_eq_of_mem hpe hp)
  have hy : AnalyticAt ℂ (y ∘ ψ) e := RiemannSurface.DegreeOne.analyticAt_comp_symm h.isOpen
    h.mdifferentiableOn_y p hte (mem_of_eq_of_mem hpe hp)
  have hU : ∀ᶠ w in 𝓝 e, w ∈ (chartAt ℂ p).target ∧ ψ w ∈ U ∧ (x ∘ ψ) w ≠ 0 :=
    ((chartAt ℂ p).open_target.eventually_mem hte).and
      ((((chartAt ℂ p).continuousAt_symm hte).eventually_mem
        (h.isOpen.mem_nhds (mem_of_eq_of_mem hpe hp))).and
          (hx.continuousAt.eventually_ne (by rwa [Function.comp_apply, hpe])))
  obtain ⟨G, hG, hG', -⟩ := exists_valueDiff_eq_sub
    (h.analyticAt_chartCoeff (C (1 / 24) * P.derivative.derivative) hp)
  change AnalyticAt ℂ G e at hG
  have hG0 : Tendsto (fun w => G w - G e) (𝓝 e) (𝓝 0) := by
    simpa only [sub_self] using hG.continuousAt.tendsto.sub_const (G e)
  refine ⟨fun w => G w - G e - y (ψ w) / (2 * (x (ψ w) - a)), ?_, ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hU, mem_nhdsWithin_of_mem_nhds hG',
      mem_nhdsWithin_of_mem_nhds hG.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds hx.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds hy.eventually_analyticAt,
      eventually_symm_notMem S.ramification p,
      mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p)]
      with w e1 e2 e3 e4 e5 e6 e0
    obtain ⟨e7, e8, e9⟩ := ne_of_notMem_ramification S hr ha h e1.2.1 e1.2.2 e6
    have e10 := sub_ne_zero.2 e7
    refine ((e3.differentiableAt.hasDerivAt.sub_const (G e)).fun_sub
      (e5.differentiableAt.hasDerivAt.fun_div
        ((e4.differentiableAt.hasDerivAt.sub_const a).const_mul 2)
          (mul_ne_zero two_ne_zero e10))).congr_deriv ?_
    have e11 : 2 * y (ψ w) * deriv (y ∘ ψ) w = P.derivative.eval (x (ψ w)) * deriv (x ∘ ψ) w :=
      h.two_mul_deriv e1.1 e1.2.1
    have e12 : deriv G w = (C (1 / 24) * P.derivative.derivative).eval (x (ψ w)) / y (ψ w) *
        deriv (x ∘ ψ) w := e2.trans (h.chartCoeff_pieceCoeff _ e1.1 e1.2.1 e9)
    have e13 : chartCoeff (form P a x y) p w =
        coefficient P a (x (ψ w)) * x (ψ w) / y (ψ w) * logDeriv (x ∘ ψ) w :=
      (mul_assoc _ _ _).trans (congrArg _ (chartCoeff_dlog x e0))
    have e14 : y (ψ w) ^ 2 = P.eval (x (ψ w)) := h.mem _ e1.2.1
    rw [e12, e13, coefficient_eq hP h4 hr ha e7, logDeriv_apply, ← e14]
    have e15 := e1.2.2
    simp only [Function.comp_apply, eval_mul, eval_C] at e15 ⊢
    field_simp
    linear_combination (-48 * (x (ψ w) - a)) * e11
  · obtain ⟨c0, ca, -⟩ := S.isDeckInvolution_conj p hS
    change S.conj p e = e at c0
    change AnalyticAt ℂ (S.conj p) e at ca
    have hc : Tendsto (S.conj p) (𝓝 e) (𝓝 e) := by simpa only [c0] using ca.continuousAt.tendsto
    have h5 := hG0.add (hG0.comp hc)
    rw [add_zero] at h5
    refine (h5.congr' ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [eventually_conj S h hp h0 hS] with w e1
    rw [e1.1, e1.2, Function.comp_apply]
    ring
  · exact (hG0.mono_left nhdsWithin_le_nhds).congr fun w => by ring

/-- The integral of the Weierstrass form along a path from a branchpoint. -/
theorem exists_hasBranchIntegral_and_tendsto (hP : P.Monic) (h4 : P.natDegree = 4)
    (hr : P.reverse = P) (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hU : γ 0 ∈ U) (hx : x (γ 0) ≠ 0) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hφ : ContinuousOn (formAlong (form P a x y) γ) (Ioc 0 1)) :
    ∃ c, HasBranchIntegral S (form P a x y) γ c ∧
      Tendsto (fun s => c - (∫ t in s..1, formAlong (form P a x y) γ t) +
        y (γ s) / (2 * (x (γ s) - a))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_primitive_form S hP h4 hr ha h hU hx h0
  obtain ⟨c, hc, hc1⟩ := exists_hasBranchIntegral hγ h0 h1 hφ hQ hQ0
  have h3 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  refine ⟨c, hc, (hQ1.comp (tendsto_chart_nhdsNE hγ h3)).congr' ?_⟩
  filter_upwards [hc1, mem_nhdsWithin_of_mem_nhds (hγ.continuous.continuousAt.eventually_mem
    ((chartAt ℂ (γ 0)).open_source.mem_nhds (mem_chart_source ℂ (γ 0))))] with s e1 e2
  rw [Function.comp_apply, (chartAt ℂ (γ 0)).left_inv e2, ← e1]
  ring

/-- The sum of the three functions that are the primitives of the forms. -/
theorem primitive_eq {s t : ℂ} (ha : a ≠ 0) (h0 : s ≠ 0) (h1 : s ≠ a) (h2 : s ≠ a⁻¹) :
    primitive a s t = t / (2 * s) - t / (2 * (s - a)) - t / s ^ 2 / (2 * (s⁻¹ - a)) := by
  have h3 : s - a ≠ 0 := sub_ne_zero.2 h1
  have h4 : a * s - 1 ≠ 0 := fun h5 => h2 (eq_inv_of_mul_eq_one_right (sub_eq_zero.1 h5))
  have h5 : 1 - a * s ≠ 0 := fun h6 => h4 (by linear_combination -h6)
  have h6 : s⁻¹ - a = (1 - a * s) / s := by field_simp
  have h7 : s - 1 / a = (a * s - 1) / a := by field_simp
  rw [primitive, h6, h7]
  field_simp
  ring

/-- **The constants vanish.**  On the curve `y² = P(x)`, where `x = m²`, with the involution
`ι (x, y) = (1 / x, y / x²)`, let the path `γ` lead from any branchpoint `o` to `p`.  For each root
`a` of `P` the integrals of the Weierstrass form with its double pole over `a`, from `o` to `p` and
from `ι(o)` to `ι(p)`, as the values of the primitives that change their sign with the sheets, have
the sum `y (1 / a - a) / (2 (x - a) (x - 1 / a))` at `p`. -/
theorem exists_hasBranchIntegral_form (hP : P.Monic) (h4 : P.natDegree = 4) (hr : P.reverse = P)
    (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → σ p ∈ U ∧ y (σ p) = y p / x p ^ 2)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) :
    ∃ c₁ c₂, HasBranchIntegral S (form P a x y) γ c₁ ∧
      HasBranchIntegral S (form P a x y) (σ ∘ γ) c₂ ∧
      c₁ + c₂ = primitive a (x (γ 1)) (y (γ 1)) := by
  have hI : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  obtain ⟨hU, hx⟩ := hγU 0 (left_mem_Icc.2 zero_le_one)
  have hy (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    ne_of_notMem_ramification S hr ha h (hγU t (hI ht)).1 (hγU t (hI ht)).2 (h1 t ht)
  have hf (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    formAlong_form (a := a) h hσ (fun p hp hp0 => (hσy p hp hp0).2) hγ (hγU t (hI ht)).1
      (hγU t (hI ht)).2 (hy t ht).2.2
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨b, c, h2⟩ := exists_eq_of_reverse hP h4 hr
    simp [h2] at ha
  have i1 : ContinuousOn (formAlong (form P a x y) γ) (Ioc 0 1) := by
    refine ContinuousOn.congr (fun t ht => ?_) fun t ht => (hf t ht).1
    exact (continuousAt_comp_mul h hγ (hγU t (hI ht)).1
      (continuousAt_coefficient (hy t ht).1)).continuousWithinAt
  have i2 : ContinuousOn (formAlong (form P a x y) (σ ∘ γ)) (Ioc 0 1) := by
    refine ContinuousOn.congr (fun t ht => ?_) fun t ht => (hf t ht).2
    exact (continuousAt_comp_mul h hγ (hγU t (hI ht)).1 (u := fun s => coefficient P a s⁻¹)
      ((continuousAt_coefficient fun h5 => (hy t ht).2.1 (inv_eq_iff_eq_inv.1 h5)).comp
        (continuousAt_inv₀ (hγU t (hI ht)).2))).neg.continuousWithinAt
  obtain ⟨c₁, hc₁, e1⟩ := exists_hasBranchIntegral_and_tendsto S hP h4 hr ha h hγ hU hx h0 h1 i1
  obtain ⟨c₂, hc₂, e2⟩ := exists_hasBranchIntegral_and_tendsto S hP h4 hr ha h (γ := σ ∘ γ)
    (((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ) (hσy _ hU hx).1
      (hσ.map_x _ ▸ inv_ne_zero hx) ((involution_mem_ramification hσ).2 h0)
        (fun s hs => (involution_mem_ramification hσ).not.2 (h1 s hs)) i2
  refine ⟨c₁, c₂, hc₁, hc₂, sub_eq_zero.1 ?_⟩
  have h2 : Tendsto (fun s => y (γ s) / (2 * x (γ s))) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨h3, h5⟩ := hasDerivAt_affinePiece h hγ hU
    have h6 := (h5.continuousAt.tendsto.div (h3.continuousAt.tendsto.const_mul 2)
      (mul_ne_zero two_ne_zero hx)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Function.comp_apply, (mem_ramification_iff_eq_zero S h hU hx).1 h0, zero_div] at h6
  have h3 := (e1.add e2).sub h2
  rw [add_zero, sub_zero] at h3
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have hs1 : uIcc s 1 ⊆ Ioc 0 1 := ordConnected_Ioc.uIcc_subset hs (right_mem_Ioc.2 zero_lt_one)
  have h5 := intervalIntegral.integral_add (μ := volume) (i1.mono hs1).intervalIntegrable
    (i2.mono hs1).intervalIntegrable
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := 1)
    (f := fun t => primitive a (x (γ t)) (y (γ t))) (fun t ht => by
      have ht' := hs1 ht
      refine (hasDerivAt_primitive_comp hP h4 hr ha h hγ (hγU t (hI ht')).1 (hγU t (hI ht')).2
        (hy t ht').1 (hy t ht').2.1 (hy t ht').2.2).congr_deriv ?_
      rw [Pi.add_apply, (hf t ht').1, (hf t ht').2]
      ring) ((i1.add i2).mono hs1).intervalIntegrable
  have h7 := hγU s (hI hs)
  have h8 := primitive_eq (t := y (γ s)) ha0 h7.2 (hy s hs).1 (hy s hs).2.1
  rw [Function.comp_apply, hσ.map_x, (hσy _ h7.1 h7.2).2]
  linear_combination h5.symm.trans h6 - h8

/-- The integrals of the Weierstrass form from the branchpoints `o` and `ι(o)`. -/
theorem branchIntegral_add_branchIntegral_comp (hP : P.Monic) (h4 : P.natDegree = 4)
    (hr : P.reverse = P) (ha : P.eval a = 0) (h : IsAffinePiece (curvePolynomial P) U x y)
    (hσ : IsInversion x ℓ σ) (hσy : ∀ p ∈ U, x p ≠ 0 → σ p ∈ U ∧ y (σ p) = y p / x p ^ 2)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ x (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) :
    branchIntegral S γ (form P a x y) + branchIntegral S (σ ∘ γ) (form P a x y) =
      primitive a (x (γ 1)) (y (γ 1)) := by
  obtain ⟨c₁, c₂, h2, h3, h5⟩ :=
    exists_hasBranchIntegral_form S hP h4 hr ha h hσ hσy hγ hγU h0 h1
  rw [← h5, h2.branchIntegral_eq hγ h1, h3.branchIntegral_eq
    (((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ) fun s hs =>
      (involution_mem_ramification hσ).not.2 (h1 s hs)]

end TopologicalRecursion.PalindromicCurve

end
