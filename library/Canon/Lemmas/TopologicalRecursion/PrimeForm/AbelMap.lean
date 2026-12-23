/-
The Abel map of a compact Riemann surface with a symplectic basis of cycles.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.AbelJacobi
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.TopologicalRecursion.PrimeForm.PeriodLattice

/-!
# The Abel map

The integrals of the normalised holomorphic forms from a base point are defined modulo the lattice
of periods.  A choice of values is a function on the surface which next to each point differs from
primitives of the forms by vectors of the lattice.

## Main definition

* `TopologicalRecursion.IsAbelMap η τ a`: such a function.

## Main results

* `TopologicalRecursion.exists_isAbelMap`: it exists.
* `TopologicalRecursion.IsAbelMap.sub_sub_integral_mem`: its change along a curve.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli RiemannSurface CurveField.Complex
open FurtherTheory.RiemannRelations Supplements.RamifiedRoot
open scoped Topology Manifold ComplexConjugate Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}

/-- The function `a` takes the values of the Abel map: next to each point it is, modulo the lattice
of periods, a vector of primitives `H k` of the forms `η k`. -/
def IsAbelMap (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (a : X → Fin g → ℂ) : Prop :=
  ∀ y : X, ∃ H : Fin g → ℂ → ℂ, ∀ᶠ z in 𝓝 (chartAt ℂ y y),
    (∀ k, HasDerivAt (H k) (chartCoeff (η k) y z) z) ∧
      (a ((chartAt ℂ y).symm z) - fun k => H k z) ∈ periodLattice τ

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {A B : Fin g → ℝ → X}
  {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- **The Abel map exists.** -/
theorem exists_isAbelMap (h : IsPeriodData A B η τ) : ∃ a, IsAbelMap η τ a := by
  obtain ⟨o⟩ : Nonempty X := inferInstance
  choose f σ hf using fun p : X => exists_isWeakSolution_single_sub p o
  have hη : ∀ k, formOf (η k) ∈ holomorphicOneForms X := fun k => formOf_mem (h.holomorphic k)
  refine ⟨fun p k => (π : ℂ)⁻¹ * formPairing (σ p).1 (formOf (η k)), fun y => ?_⟩
  set c := chartAt ℂ y y with hc
  have hcy : (chartMem y).1.symm c = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y))
  set r := ε / 12 with hr
  have hr0 : 0 < r := by positivity
  rw [← mul_div_cancel₀ ε (by norm_num : (12 : ℝ) ≠ 0), ← hr] at hball
  have h5 : ball c (5 * r) ⊆ (chartAt ℂ y).target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  choose G hG using fun k => ((hη k (chartMem y) (chartMem y)).1.mono h5).isExactOn_ball
  refine ⟨fun k z => G k z - G k c + (π : ℂ)⁻¹ * formPairing (σ y).1 (formOf (η k)), ?_⟩
  filter_upwards [ball_mem_nhds c hr0] with z hz
  refine ⟨fun k => ?_, ?_⟩
  · have hz5 : z ∈ ball c (5 * r) := ball_subset_ball (by linarith) hz
    rw [← formOf_eq_chartCoeff (η k) (h5 hz5)]
    exact ((hG k z hz5).sub_const _).add_const _
  · obtain ⟨f', σ', hf', hσ'⟩ := exists_dipole (chartMem y) hr0 hball hz (mem_ball_self hr0)
    rw [hcy] at hf'
    set p := (chartAt ℂ y).symm z
    have h0 := ((hf p).mul (hf y).inv).mul hf'.inv
    rw [show (Finsupp.single p 1 - Finsupp.single o 1 + -(Finsupp.single y 1 - Finsupp.single o 1) +
      -(Finsupp.single ((chartMem y).1.symm z) 1 - Finsupp.single y 1) : X →₀ ℤ) = 0 from by
        change Finsupp.single p 1 - Finsupp.single o 1 + -(Finsupp.single y 1 -
          Finsupp.single o 1) + -(Finsupp.single p 1 - Finsupp.single y 1) = 0
        abel] at h0
    obtain ⟨w, hw, hwk⟩ := exists_mem_periodLattice h h0
    convert hw using 1
    ext k
    have h1 := hwk k
    rw [formPairing_add_left (add_mem (σ p).2 (neg_mem (σ y).2)) (neg_mem hf'.mem) (hη k),
      formPairing_add_left (σ p).2 (neg_mem (σ y).2) (hη k), formPairing_neg_left (σ y).2 (hη k),
      formPairing_neg_left hf'.mem (hη k), hσ' _ (hη k) (G k) (hG k)] at h1
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    refine mul_left_cancel₀ hπ ?_
    rw [← h1]
    simp only [Pi.sub_apply]
    field_simp
    ring

omit [CompactSpace X] [ConnectedSpace X] in
/-- **Integrals along curves.** Along a curve the Abel map changes by the integrals of the forms,
modulo the lattice. -/
theorem IsAbelMap.sub_sub_integral_mem {a : X → Fin g → ℂ} (ha : IsAbelMap η τ a)
    (hη : ∀ k, IsHolomorphicForm (η k)) {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (s t : ℝ) :
    (a (γ t) - a (γ s) - fun k => ∫ r in s..t, formAlong (η k) γ r) ∈ periodLattice τ := by
  have hi : ∀ k (s t : ℝ), IntervalIntegrable (formAlong (η k) γ) MeasureTheory.volume s t :=
    fun k s t => (continuous_iff_continuousAt.2 fun t =>
      continuousAt_formAlong hγ (hη k (γ t))).intervalIntegrable s t
  set D : ℝ → Fin g → ℂ := fun t => a (γ t) - a (γ s) - fun k => ∫ r in s..t, formAlong (η k) γ r
  have key : ∀ t₀, ∀ᶠ t in 𝓝 t₀, D t - D t₀ ∈ periodLattice τ := fun t₀ => by
    obtain ⟨H, hH⟩ := ha (γ t₀)
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_chart hγ t₀).and
      ((contDiffAt_chart hγ t₀).continuousAt.eventually hH))
    filter_upwards [ball_mem_nhds t₀ hε] with t ht
    have h2 : ∀ r ∈ ball t₀ ε, (chartAt ℂ (γ t₀)).symm (chartAt ℂ (γ t₀) (γ r)) = γ r :=
      fun r hr => (chartAt ℂ (γ t₀)).left_inv (h1 r hr).1.1
    have h3 : ∀ k, ∫ r in t₀..t, formAlong (η k) γ r =
        H k (chartAt ℂ (γ t₀) (γ t)) - H k (chartAt ℂ (γ t₀) (γ t₀)) := fun k => by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => H k (chartAt ℂ (γ t₀) (γ r))) (fun r hr => ?_) (hi k _ _)
      have hr' : r ∈ ball t₀ ε :=
        (convex_ball t₀ ε).ordConnected.uIcc_subset (mem_ball_self hε) ht hr
      obtain ⟨⟨h4, h5⟩, h6, -⟩ := h1 r hr'
      rw [formAlong_eq_formOf (η k) hγ.continuous h4 h5,
        formOf_eq_chartCoeff (η k) ((chartAt ℂ (γ t₀)).map_source h4)]
      exact ((h6 k).scomp r h5.hasDerivAt).congr_deriv (mul_comm _ _)
    have h4 := (periodLattice τ).sub_mem (h1 t ht).2.2 (h1 t₀ (mem_ball_self hε)).2.2
    refine cast (congrArg (· ∈ periodLattice τ) ?_) h4
    rw [h2 t ht, h2 t₀ (mem_ball_self hε)]
    ext k
    have h5 := h3 k
    rw [← intervalIntegral.integral_interval_sub_left (hi k s t) (hi k s t₀)] at h5
    simp only [D, Pi.sub_apply]
    linear_combination h5
  have hloc : IsLocallyConstant fun t => D t ∈ periodLattice τ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => (key t₀).mono fun t ht => by
      have h := add_mem_cancel_left (y := D t₀) ht
      rw [sub_add_cancel] at h
      exact propext h
  have h0 : D s = 0 := by
    ext k
    simp [D]
  exact (hloc.apply_eq_of_preconnectedSpace t s).mpr (h0 ▸ zero_mem _)

end TopologicalRecursion

end
