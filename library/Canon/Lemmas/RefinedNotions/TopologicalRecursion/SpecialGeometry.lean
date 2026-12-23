/-
Special geometry for the Bergman kernel.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.ChainIntegral
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.Flow
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.SumOfResidues
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists

/-!
# Special geometry for the Bergman kernel

The functions `u = log x` and `v = log ℓ` of a spectral curve change with a parameter, with the
velocities `u̇` and `v̇`.  If the form `v̇ du - u̇ dv` is the integral of the Bergman kernel over a
chain, then the Bergman kernel, at fixed values of `u`, has minus the integral of `ω^0_3` over this
chain for its derivative.  The sign is that of the factor `-1/2` in the recursion kernel.

## Main results

* `RefinedNotions.TopologicalRecursion.sum_ramification_eq`: the variation of the Bergman kernel as a
  sum over the ramification points.
* `RefinedNotions.TopologicalRecursion.hasDerivAt_bergman`: it is minus the integral of `ω^0_3`.
-/

noncomputable section

open Filter EynardOrantin TopologicalRecursion
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

/-- The derivative in the first variable is holomorphic in the second. -/
theorem analyticAt_deriv_fst {φ : ℂ × ℂ → ℂ} {a : ℂ} (hφ : AnalyticAt ℂ φ (0, a)) :
    AnalyticAt ℂ (fun z => deriv (fun t => φ (t, z)) 0) a := by
  have h1 : (fun z => deriv (fun t => φ (t, z)) 0) =ᶠ[𝓝 a] fun z => fderiv ℂ φ (0, z) (1, 0) :=
    ((show ContinuousAt (fun z : ℂ => ((0 : ℂ), z)) a by fun_prop).eventually
      hφ.eventually_analyticAt).mono fun z hz =>
        (hasDerivAt_fst hz.differentiableAt.hasFDerivAt).deriv
  refine AnalyticAt.congr ?_ h1.symm
  exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
    (AnalyticAt.comp (g := fderiv ℂ φ) (f := fun z : ℂ => ((0 : ℂ), z)) hφ.fderiv
      (analyticAt_const.prod analyticAt_id))

/-- The residue at a double pole. -/
theorem hasCircleResidue_doublePole {f g h : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a)
    (hh : AnalyticAt ℂ h a) (he : ∀ᶠ z in 𝓝[≠] a, f z = g z * (1 / (z - a) ^ 2 + h z)) :
    HasCircleResidue f a (deriv g a) := by
  have h1 := (hasCircleResidue_div_pow hg 1).add (hasCircleResidue_analytic (hg.mul hh))
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, add_zero] at h1
  refine h1.congr ?_
  filter_upwards [he] with z hz
  rw [hz, mul_add, mul_one_div]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}
  (S : SpectralCurve x ℓ A B d)

/-- The one-form that is the product of the Bergman kernels at `p` and `q` and the vector field
`f / du`. -/
def variationForm (f : X → ℂ) (p q r : X) : ℂ :=
  f r * S.bergman p r * S.bergman q r / S.du r

/-- Its coefficient in a chart. -/
theorem chartCoeff_variationForm (f : X → ℂ) (p q a : X) (z : ℂ) :
    chartCoeff (variationForm S f p q) a z = f ((extChartAt 𝓘(ℂ) a).symm z) *
      chartCoeff (S.bergman p) a z * chartCoeff (S.bergman q) a z / chartCoeff S.du a z := by
  simp only [chartCoeff, variationForm]
  generalize deriv (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) a).symm z) ∘ (extChartAt 𝓘(ℂ) a).symm) z = J
  rcases eq_or_ne J 0 with rfl | hJ
  · simp
  · field_simp

/-- **The variation of the Bergman kernel** as a sum over the ramification points.  The function `f`
is the velocity of `u`.  The points with fixed values of `u` move along the vector field `-f / du`,
which is `-w` and has poles only at the ramification points.  The Lie derivative of the Bergman
kernel at `(p, q)` along this field is the sum of the products of `f` and the Bergman kernels there,
divided by `u''`.  This is the theorem of the residues. -/
theorem sum_ramification_eq {f : X → ℂ} {w : X → ℂ → ℂ}
    (hf : ∀ a ∈ S.ramification, AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hw : ∀ r ∉ S.ramification, AnalyticAt ℂ (w r) (extChartAt 𝓘(ℂ) r r))
    (hfw : ∀ r ∉ S.ramification, ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) r r),
      f ((extChartAt 𝓘(ℂ) r).symm z) = w r z * chartCoeff S.du r z)
    {p q : X} (hpq : p ≠ q) (hp : p ∉ S.ramification) (hq : q ∉ S.ramification) :
    ∑ a ∈ S.ramification, f a * S.bergman p a * S.bergman q a /
        deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) =
      -(deriv (fun z => w p z * chartCoeff (S.bergman q) p z) (extChartAt 𝓘(ℂ) p p) +
        deriv (fun z => w q z * chartCoeff (S.bergman p) q z) (extChartAt 𝓘(ℂ) q q)) := by
  classical
  set η := variationForm S f p q
  -- off the ramification points
  have h1 : ∀ r ∉ S.ramification, ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) r r), chartCoeff η r z =
      w r z * chartCoeff (S.bergman p) r z * chartCoeff (S.bergman q) r z := fun r hr => by
    have h2 : MeromorphicAt (chartCoeff S.du r) (extChartAt 𝓘(ℂ) r r) :=
      meromorphicAt_du (S.meromorphic r).1
    have h3 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h2).1 fun h => hr
      ((S.mem_ramification r).2 (h.symm ▸ WithTop.coe_lt_top 0))
    filter_upwards [hfw r hr, h3] with z hz hz'
    rw [chartCoeff_variationForm, hz]
    field_simp
  have hB : ∀ r s, r ≠ s → AnalyticAt ℂ (chartCoeff (S.bergman s) r) (extChartAt 𝓘(ℂ) r r) :=
    fun r s h => S.isNormalised.analyticAt r s h
  -- the residues
  have hr1 : ∀ r ∉ S.ramification, r ≠ p → r ≠ q →
      HasCircleResidue (chartCoeff η r) (extChartAt 𝓘(ℂ) r r) 0 := fun r hr hrp hrq =>
    (hasCircleResidue_analytic (((hw r hr).mul (hB r p hrp)).mul (hB r q hrq))).congr (h1 r hr)
  have hr2 : HasCircleResidue (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)
      (deriv (fun z => w p z * chartCoeff (S.bergman q) p z) (extChartAt 𝓘(ℂ) p p)) := by
    obtain ⟨h, hh, he⟩ := S.isNormalised.diagonal p
    refine hasCircleResidue_doublePole ((hw p hp).mul (hB p q hpq)) hh ?_
    filter_upwards [h1 p hp, he] with z hz hz'
    rw [hz, hz']
    ring
  have hr3 : HasCircleResidue (chartCoeff η q) (extChartAt 𝓘(ℂ) q q)
      (deriv (fun z => w q z * chartCoeff (S.bergman p) q z) (extChartAt 𝓘(ℂ) q q)) := by
    obtain ⟨h, hh, he⟩ := S.isNormalised.diagonal q
    refine hasCircleResidue_doublePole ((hw q hq).mul (hB q p hpq.symm)) hh ?_
    filter_upwards [h1 q hq, he] with z hz hz'
    rw [hz, hz']
  have hr4 : ∀ a ∈ S.ramification, HasCircleResidue (chartCoeff η a) (extChartAt 𝓘(ℂ) a a)
      (f a * S.bergman p a * S.bergman q a /
        deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a)) := fun a ha => by
    obtain ⟨-, -, -, -, hdx, hdx0, hdx1⟩ := S.isDeckInvolution_conj a ha
    have hD : AnalyticAt ℂ (dslope (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a))
        (extChartAt 𝓘(ℂ) a a) := by
      obtain ⟨s, hs⟩ := hdx
      exact hs.has_fpower_series_dslope_fslope.analyticAt
    have h2 := hasCircleResidue_simplePole (f := chartCoeff η a) ((((hf a ha).mul
      (hB a p (fun e => hp (e ▸ ha)))).mul (hB a q (fun e => hq (e ▸ ha)))).div hD
        (by rwa [dslope_same])) ?_
    · refine (congrArg (HasCircleResidue (chartCoeff η a) _) ?_).mp h2
      simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, dslope_same]
      rw [chartCoeff_self, chartCoeff_self, extChartAt_to_inv]
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ extChartAt 𝓘(ℂ) a a)
      rw [chartCoeff_variationForm]
      simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
      have h3 : chartCoeff S.du a (extChartAt 𝓘(ℂ) a a) = 0 := hdx0
      have := sub_ne_zero.2 hz
      rw [dslope_of_ne _ hz, slope_def_field, h3, sub_zero]
      field_simp
  have hB' : ∀ r s, MeromorphicAt (chartCoeff (S.bergman s) r) (extChartAt 𝓘(ℂ) r r) :=
    fun r s => by
      rcases eq_or_ne r s with rfl | h
      · obtain ⟨h, hh, he⟩ := S.isNormalised.diagonal r
        refine MeromorphicAt.congr ?_ (he.mono fun z hz => hz.symm)
        exact ((MeromorphicAt.const 1 _).div (by fun_prop)).add hh.meromorphicAt
      · exact (hB r s h).meromorphicAt
  have hη : IsMeromorphicForm η := fun r => by
    by_cases hr : r ∈ S.ramification
    · exact (((hf r hr).meromorphicAt.mul (hB' r p)).mul (hB' r q)).div
        (meromorphicAt_du (S.meromorphic r).1) |>.congr
          (.of_forall fun z => (chartCoeff_variationForm S f p q r z).symm)
    · exact (((hw r hr).meromorphicAt.mul (hB' r p)).mul (hB' r q)).congr
        ((h1 r hr).mono fun z hz => hz.symm)
  have h3 := sum_residue_eq_zero_of_isMeromorphicForm hη
    (P := insert p (insert q S.ramification)) fun r hr => by
      simp only [Finset.mem_insert, not_or] at hr
      exact (hr1 r hr.2.2 hr.1 hr.2.1).residue_eq
  rw [Finset.sum_insert (by simp [hpq, hp]), Finset.sum_insert hq, hr2.residue_eq, hr3.residue_eq,
    Finset.sum_congr rfl fun a ha => (hr4 a ha).residue_eq] at h3
  linear_combination h3

/-- **Special geometry for the Bergman kernel.**  The functions `u = (log x) / d` and `v = log ℓ` of
a spectral curve change with `t`, and away from the ramification points there are flows that keep
the values of `u`.  At the ramification points the form `v̇ du - u̇ dv` is the integral of the
Bergman kernel over the chain of the paths `γ k`.  Then the Bergman kernel at two points with fixed
values of `u` has at `t = 0` the derivative `-∫ ω^0_3`, the integral over this chain. -/
theorem hasDerivAt_bergman {x ℓ : ℂ → X → ℂ} (S : SpectralCurve (x 0) (ℓ 0) A B d)
    (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
    (hu : ∀ a ∈ S.ramification, AnalyticAt ℂ (x 0 ∘ (extChartAt 𝓘(ℂ) a).symm)
      (extChartAt 𝓘(ℂ) a a) ∧ x 0 a ≠ 0)
    (hx : IsFamily x) (h : ∀ r ∉ S.ramification, ∃ φ, IsFlow x r φ)
    {n : ℕ} {γ : Fin n → ℝ → X} (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hγ' : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ k t ∉ S.ramification)
    (hΩ : ∀ a ∈ S.ramification, logDeriv (fun t => ℓ t a) 0 * S.du a -
      logDeriv (fun t => x t a) 0 / d * S.dv a = ∑ k, integralAlong (S.bergman a) (γ k))
    {p q : X} (hpq : p ≠ q) (hp : p ∉ S.ramification) (hq : q ∉ S.ramification)
    {φ ψ : ℂ × ℂ → ℂ} (hφ : IsFlow x p φ) (hψ : IsFlow x q ψ) :
    HasDerivAt (fun t => chartCoeff (fun r => chartCoeff (S.bergman r) q
        (ψ (t, extChartAt 𝓘(ℂ) q q))) p (φ (t, extChartAt 𝓘(ℂ) p p)) *
        deriv (fun z => φ (t, z)) (extChartAt 𝓘(ℂ) p p) *
        deriv (fun z => ψ (t, z)) (extChartAt 𝓘(ℂ) q q))
      (-∑ k, integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k)) 0 := by
  have h0 : ∀ r, ∃ w : ℂ × ℂ → ℂ, (r ∉ S.ramification → IsFlow x r w) ∧ (r = p → w = φ) ∧
      (r = q → w = ψ) := fun r => by
    rcases eq_or_ne r p with rfl | hrp
    · exact ⟨φ, fun _ => hφ, fun _ => rfl, fun e => (hpq e).elim⟩
    rcases eq_or_ne r q with rfl | hrq
    · exact ⟨ψ, fun _ => hψ, fun e => (hrp e).elim, fun _ => rfl⟩
    by_cases hr : r ∈ S.ramification
    · exact ⟨φ, fun h => (h hr).elim, fun e => (hrp e).elim, fun e => (hrq e).elim⟩
    · exact (h r hr).imp fun w hw => ⟨fun _ => hw, fun e => (hrp e).elim, fun e => (hrq e).elim⟩
  choose Φ hΦ hΦp hΦq using h0
  have h1 := sum_ramification_eq S (f := fun r => logDeriv (fun t => x t r) 0 / d)
    (w := fun r z => -deriv (fun t => Φ r (t, z)) 0) (fun a ha => ?_)
    (fun r hr => (analyticAt_deriv_fst (hΦ r hr).analyticAt).neg) (fun r hr => ?_) hpq hp hq
  · refine (hasDerivAt_pullBack (analyticAt_bergmanCoeff S hpq) hφ.analyticAt hφ.map_zero
      hψ.analyticAt hψ.map_zero).congr_deriv ?_
    rw [sum_integralAlong_form_zero_three S hv hγ hγ' hp hq, ← Finset.sum_neg_distrib]
    simp only [hΦp p rfl, hΦq q rfl, neg_mul, deriv.fun_neg, chartCoeff_self] at h1 ⊢
    have h2 : ∀ s, (fun r => S.bergman r s) = S.bergman s := fun s =>
      funext fun r => S.isNormalised.symm r s
    rw [h2]
    refine Eq.trans ?_ (h1.symm.trans (Finset.sum_congr rfl fun a ha => ?_))
    · ring
    · have hdu : S.du a = 0 := by
        obtain ⟨-, -, -, -, -, h3, -⟩ := S.isDeckInvolution_conj a ha
        exact (chartCoeff_self S.du a).symm.trans h3
      rw [← hΩ a ha, hdu]
      have := hv a ha
      field_simp
      ring
  · have h2 := hx a (hu a ha).1
    refine ((analyticAt_deriv_fst h2).div (hu a ha).1 ?_).div_const
    rw [Function.comp_apply, extChartAt_to_inv]
    exact (hu a ha).2
  · filter_upwards [(hΦ r hr).eventually_logDeriv hx (S.meromorphic r).1] with z hz
    rw [hz]
    simp only [chartCoeff, SpectralCurve.du]
    ring

end RefinedNotions.TopologicalRecursion

end
