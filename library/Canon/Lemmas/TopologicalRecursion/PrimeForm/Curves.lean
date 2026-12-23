/-
Theta functions along curves on a compact Riemann surface.
-/
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Nonvanishing

/-!
# Theta functions along curves

A curve on the surface has a lift by the Abel map, whose coordinates are the integrals of the
normalised forms.  Along it the logarithmic derivative of a theta function is a primitive of the
Bergman kernel.

## Main definition

* `TopologicalRecursion.abelLift η a γ`: the lift of the curve `γ`.

## Main result

* `TopologicalRecursion.IsAbelMap.hasDerivAt_logDeriv`: the logarithmic derivative.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations
open RiemannSurface (thetaWithCharacteristic)
open Checks.RiemannTheta (differentiable_thetaWithCharacteristic)
open scoped Topology Manifold Real ComplexConjugate

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ} {A B : Fin g → ℝ → X}
  {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {a : X → Fin g → ℂ} {μ ν : Fin g → ℂ}
  {γ δ : ℝ → X}

/-- The lift of the curve `γ` by the Abel map `a`. -/
def abelLift (η : Fin g → X → ℂ) (a : X → Fin g → ℂ) (γ : ℝ → X) (s : ℝ) : Fin g → ℂ :=
  a (γ 0) + fun k => ∫ r in (0 : ℝ)..s, formAlong (η k) γ r

variable [RiemannSurface X]

/-- Its derivative. -/
theorem hasDerivAt_abelLift (hη : ∀ k, IsHolomorphicForm (η k)) (a : X → Fin g → ℂ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (s : ℝ) :
    HasDerivAt (abelLift η a γ) (fun k => formAlong (η k) γ s) s :=
  (hasDerivAt_pi.2 fun k => ((continuous_iff_continuousAt.2 fun t =>
    continuousAt_formAlong hγ (hη k (γ t))).integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _

variable [CompactSpace X] [ConnectedSpace X]

omit [CompactSpace X] [ConnectedSpace X] in
/-- It lifts the curve. -/
theorem IsAbelMap.sub_abelLift_mem (ha : IsAbelMap η τ a) (hη : ∀ k, IsHolomorphicForm (η k))
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (s : ℝ) : a (γ s) - abelLift η a γ s ∈ periodLattice τ := by
  rw [abelLift, ← sub_sub]
  exact ha.sub_sub_integral_mem hη hγ 0 s

/-- At a point where the derivative of the theta function does not vanish, its differences do not
vanish identically. -/
theorem IsAbelMap.exists_ne_zero (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a) {q : X}
    (hq : fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k q) ≠ 0) :
    ∃ p, thetaWithCharacteristic τ μ ν (a p - a q) ≠ 0 := by
  by_contra! h0
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  obtain ⟨H, hH⟩ := ha q
  have hqH := hH.self_of_nhds.2
  rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at hqH
  have h1 : HasDerivAt (fun z => (fun k => H k z) - fun k => H k (chartAt ℂ q q))
      (fun k => η k q) (chartAt ℂ q q) := by
    refine (hasDerivAt_pi.2 fun k => ?_).sub_const _
    refine (hH.self_of_nhds.1 k).congr_deriv ?_
    exact (formOf_eq_chartCoeff _ (mem_chart_target ℂ q)).symm.trans (formOf_self _ _)
  have h2 : HasFDerivAt (thetaWithCharacteristic τ μ ν)
      (fderiv ℂ (thetaWithCharacteristic τ μ ν) 0)
      ((fun k => H k (chartAt ℂ q q)) - fun k => H k (chartAt ℂ q q)) := by
    rw [sub_self]
    exact (differentiable_thetaWithCharacteristic hτ' μ ν 0).hasFDerivAt
  refine hq ((h2.comp_hasDerivAt _ h1).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_))
  filter_upwards [hH] with z hz
  exact (theta_sub_eq_zero_iff hτ hz.2 hqH).1 (h0 _)

/-- The linear function of the imaginary part along a curve. -/
theorem hasDerivAt_latticeForm (h : IsPeriodData A B η τ) (q : X) {w : ℝ → Fin g → ℂ}
    {w' : Fin g → ℂ} {s : ℝ} (hw : ∀ k, HasDerivAt (fun s => w s k) (w' k) s) :
    HasDerivAt (fun s => latticeForm τ (fun k => η k q) (w s))
      (latticeForm τ (fun k => η k q) w') s := by
  simp only [latticeForm_eq_sum h]
  exact HasDerivAt.fun_sum fun k _ => ((hw k).sub (hw k).star).const_mul _

/-- **The logarithmic derivative of a theta function along a curve** is a primitive of the Bergman
kernel. -/
theorem IsAbelMap.hasDerivAt_logDeriv (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    {K : X → X → ℂ} (hK : IsNormalised h.isMarking K) (h0 : thetaWithCharacteristic τ μ ν 0 = 0)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {q : X}
    (hq : fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k q) ≠ 0) {w : Fin g → ℂ}
    (hw : a q - w ∈ periodLattice τ) {s : ℝ} (hs : γ s ≠ q)
    (hne : thetaWithCharacteristic τ μ ν (abelLift η a γ s - w) ≠ 0) :
    HasDerivAt (fun s => fderiv ℂ (thetaWithCharacteristic τ μ ν) (abelLift η a γ s - w)
      (fun k => η k q) / thetaWithCharacteristic τ μ ν (abelLift η a γ s - w))
        (-formAlong (K q) γ s) s := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  obtain ⟨v, hv, hv'⟩ := exists_logDeriv_eq h ha hK h0 (ha.exists_ne_zero h hq)
  obtain ⟨hs1, hs2⟩ := (eventually_chart hγ s).self_of_nhds
  have hα := hasDerivAt_abelLift h.holomorphic a hγ
  set y := γ s with hy
  set e := chartAt ℂ y
  have he : ∀ k, formAlong (η k) γ s = chartCoeff (η k) y (e y) * deriv (fun s => e (γ s)) s :=
    fun k => by
      rw [formAlong_eq_formOf (η k) hγ.continuous hs1 hs2,
        formOf_eq_chartCoeff _ (mem_chart_target ℂ y)]
  set H : Fin g → ℂ → ℂ := fun k z =>
    (abelLift η a γ s - w) k + chartCoeff (η k) y (e y) * (z - e y)
  have hH : ∀ k, HasDerivAt (H k) (chartCoeff (η k) y (e y)) (e y) := fun k =>
    ((((hasDerivAt_id _).sub_const _).const_mul _).const_add _).congr_deriv (mul_one _)
  have h1 := (hv' y H (e y) (mem_chart_target ℂ y)
    (((chartAt ℂ y).left_inv (mem_chart_source ℂ y)).trans_ne hs) hH).scomp s hs2.hasDerivAt
  have h2 := hasDerivAt_latticeForm h q (w := fun t k => H k (e (γ t)))
    (w' := fun k => formAlong (η k) γ s) (s := s) fun k =>
      (HasDerivAt.scomp (g₁ := H k) s (hH k) hs2.hasDerivAt).congr_deriv
        ((mul_comm _ _).trans (he k).symm)
  have h3 := hasDerivAt_latticeForm h q (w := fun t => abelLift η a γ t - w)
    (w' := fun k => formAlong (η k) γ s) (s := s) fun k => (hasDerivAt_pi.1 (hα s) k).sub_const _
  refine ((h1.add (h2.sub h3)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · have h4 : ContinuousAt (fun s => thetaWithCharacteristic τ μ ν (abelLift η a γ s - w)) s :=
      (differentiable_thetaWithCharacteristic hτ' μ ν).continuous.continuousAt.comp
        ((hα s).continuousAt.sub continuousAt_const)
    filter_upwards [h4.eventually_ne hne, eventually_chart hγ s] with t ht ht'
    have hm := ha.sub_abelLift_mem h.holomorphic hγ t
    have h5 := hv (γ t) fun h5 => ht ((theta_sub_eq_zero_iff hτ hm hw).1 h5)
    have h6 : a (γ t) - a q = abelLift η a γ t - w + (a (γ t) - abelLift η a γ t - (a q - w)) := by
      abel
    rw [h6, periodicLog_add hτ hτ' _ (sub_mem hm hw) ht, periodicLog] at h5
    refine Eq.trans ?_ (congrArg (fun p => v p - latticeForm τ (fun k => η k q)
      (fun k => H k (e (γ t))) + (latticeForm τ (fun k => η k q) (fun k => H k (e (γ t))) -
        latticeForm τ (fun k => η k q) (abelLift η a γ t - w))) (e.left_inv ht'.1)).symm
    rw [← h5]
    ring
  · rw [sub_self, add_zero, smul_neg, smul_eq_mul, formAlong_eq_formOf (K q) hγ.continuous hs1 hs2,
        formOf_eq_chartCoeff _ (mem_chart_target ℂ y), mul_comm]

end TopologicalRecursion

end
