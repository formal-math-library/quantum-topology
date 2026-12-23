/-
The Bergman kernel in square root coordinates at the ramification points.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Structure
import Canon.Lemmas.TopologicalRecursion.Symmetry.KernelGerm

/-!
# Square root coordinates at the ramification points

At every ramification point there is a coordinate `ζ` with `du = κ ζ dζ`.  The even Taylor
coefficients of the Bergman kernel in it are one-forms, and their own even Taylor coefficients are
symmetric.

## Main definitions

* `TopologicalRecursion.Symmetry.rootParam`: the inverse of the coordinate.
* `TopologicalRecursion.Symmetry.rootCoeff`: the coefficient of a one-form.
* `TopologicalRecursion.Symmetry.evenForm`: the even Taylor coefficients of the Bergman kernel.
* `TopologicalRecursion.Symmetry.regularCoeff`: the even Taylor coefficients of these one-forms.

## Main results

* `TopologicalRecursion.Symmetry.IsRegularPart.eventually_evenForm`: the one-forms at the
  ramification points.
* `TopologicalRecursion.Symmetry.regularCoeff_comm`: the symmetry of their coefficients.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open Filter Set Metric EynardOrantin Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}
  (S : EynardOrantin.SpectralCurve x ℓ A B d) (a b : S.ramification)

/-! ### The coordinate -/

/-- At a ramification point there is a coordinate `ζ` with `du = κ ζ dζ`, in which the conjugation
is the change of sign. -/
theorem exists_rootParam : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧
    ψ 0 = extChartAt 𝓘(ℂ) a.1 a.1 ∧ deriv ψ 0 = 1 ∧ (∀ᶠ ζ in 𝓝 0, S.conj a (ψ ζ) = ψ (-ζ)) ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, chartCoeff S.du a (ψ ζ) * deriv ψ ζ = κ * ζ := by
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a.1 a.1) (S.conj a) :=
    S.isDeckInvolution_conj a a.2
  obtain ⟨τ, hτ, h0, h1, h2⟩ :=
    exists_squareRootCoordinate hσ.2.2.2.2.1 hσ.2.2.2.2.2.1 hσ.2.2.2.2.2.2
  obtain ⟨ψ, hψ, h3, h4, h5, h6⟩ := exists_localInverse hτ (h1 ▸ one_ne_zero)
  rw [h0] at hψ h3 h4 h6
  have h7 := hσ.eventually_coordinate hτ h0 h1 hσ.2.2.2.2.2.2 h2
  have hlim : Tendsto ψ (𝓝 0) (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) := h3 ▸ hψ.continuousAt.tendsto
  have hlim' : Tendsto (S.conj a) (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  refine ⟨ψ, hψ, h3, by rw [h4, h1, inv_one], ?_, _, hσ.2.2.2.2.2.2, ?_⟩
  · filter_upwards [h6, hlim.eventually h7, (hlim'.comp hlim).eventually h5] with ζ e1 e2 e3
    rw [Function.comp_apply, e2, e1] at e3
    exact e3.symm
  · filter_upwards [h6.eventually_nhds, hlim.eventually h2, hψ.eventually_analyticAt,
      hlim.eventually hτ.eventually_analyticAt] with ζ e1 e2 e3 e4
    have h8 := ((e4.differentiableAt.hasDerivAt.comp ζ
      e3.differentiableAt.hasDerivAt).congr_of_eventuallyEq (EventuallyEq.symm e1)).unique
        (hasDerivAt_id ζ)
    rw [e2, e1.self_of_nhds, mul_assoc, h8, mul_one]

/-- The inverse of a square root coordinate at a ramification point. -/
def rootParam : ℂ → ℂ :=
  (exists_rootParam S a).choose

/-- The coefficient of a one-form in the square root coordinate. -/
def rootCoeff (φ : X → ℂ) (ζ : ℂ) : ℂ :=
  chartCoeff φ a (rootParam S a ζ) * deriv (rootParam S a) ζ

theorem analyticAt_rootParam : AnalyticAt ℂ (rootParam S a) 0 :=
  (exists_rootParam S a).choose_spec.1

theorem rootParam_zero : rootParam S a 0 = extChartAt 𝓘(ℂ) a.1 a.1 :=
  (exists_rootParam S a).choose_spec.2.1

theorem deriv_rootParam_zero : deriv (rootParam S a) 0 = 1 :=
  (exists_rootParam S a).choose_spec.2.2.1

theorem eventually_conj_rootParam : ∀ᶠ ζ in 𝓝 0, S.conj a (rootParam S a ζ) = rootParam S a (-ζ) :=
  (exists_rootParam S a).choose_spec.2.2.2.1

theorem exists_rootCoeff_du : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, rootCoeff S a S.du ζ = κ * ζ :=
  (exists_rootParam S a).choose_spec.2.2.2.2

theorem tendsto_rootParam : Tendsto (rootParam S a) (𝓝 0) (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) :=
  rootParam_zero S a ▸ (analyticAt_rootParam S a).continuousAt.tendsto

/-- Near a ramification point, but not there, the points are not ramification points. -/
theorem eventually_rootParam_notMem :
    ∀ᶠ ζ in 𝓝[≠] 0, (extChartAt 𝓘(ℂ) a.1).symm (rootParam S a ζ) ∉ S.ramification := by
  have h := (analyticAt_rootParam S a).differentiableAt.hasDerivAt.tendsto_nhdsNE
    (deriv_rootParam_zero S a ▸ one_ne_zero)
  rw [rootParam_zero] at h
  exact h.eventually (eventually_symm_notMem S.ramification a.1)

variable {S a b}

/-- Where a one-form is holomorphic its coefficient is. -/
theorem analyticAt_rootCoeff {φ : X → ℂ}
    (h : AnalyticAt ℂ (chartCoeff φ a) (extChartAt 𝓘(ℂ) a.1 a.1)) :
    AnalyticAt ℂ (rootCoeff S a φ) 0 :=
  AnalyticAt.fun_mul (AnalyticAt.fun_comp (rootParam_zero S a ▸ h) (analyticAt_rootParam S a))
    (analyticAt_rootParam S a).deriv

/-- The coefficient of the Bergman kernel. -/
theorem analyticAt_rootCoeff_bergman {p : X} (hp : p ∉ S.ramification) :
    AnalyticAt ℂ (rootCoeff S a (S.bergman p)) 0 :=
  analyticAt_rootCoeff (S.isNormalised.analyticAt a p fun h => hp (h ▸ a.2))

/-! ### The Bergman kernel at two ramification points -/

variable (S a b)

/-- The Bergman kernel in the coordinates at two ramification points. -/
def rootKernel (ζ ξ : ℂ) : ℂ :=
  kernelCoeff S.bergman (chartMem b.1) (chartMem a.1) (rootParam S b ζ) (rootParam S a ξ) *
    (deriv (rootParam S b) ζ * deriv (rootParam S a) ξ)

open Classical in
/-- The function `E` is the regular part of the Bergman kernel at two ramification points. -/
def IsRegularPart (ρ : ℝ) (E : ℂ → ℂ → ℂ) : Prop :=
  0 < ρ ∧ (∀ ξ ∈ ball (0 : ℂ) ρ, DifferentiableOn ℂ (fun ζ => E ζ ξ) (ball 0 ρ)) ∧
    (∀ ζ ∈ ball (0 : ℂ) ρ, DifferentiableOn ℂ (E ζ) (ball 0 ρ)) ∧
      ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ ξ ∈ ball (0 : ℂ) ρ, (a = b → ζ ≠ ξ) →
        rootKernel S a b ζ ξ = (if a = b then 1 / (ζ - ξ) ^ 2 else 0) + E ζ ξ

theorem exists_isRegularPart : ∃ ρ E, IsRegularPart S a b ρ E := by
  obtain ⟨U, V, hU, hV, hb, ha, E, h1, h2, h3⟩ :=
    exists_kernelCoeff_eq S.isNormalised b.1 a.1
  obtain ⟨r, hr, d1, i1, n1, m1⟩ := exists_ball_injOn (analyticAt_rootParam S b)
    (deriv_rootParam_zero S b ▸ one_ne_zero) (hU.mem_nhds (rootParam_zero S b ▸ hb))
  obtain ⟨r', hr', d2, i2, n2, m2⟩ := exists_ball_injOn (analyticAt_rootParam S a)
    (deriv_rootParam_zero S a ▸ one_ne_zero) (hV.mem_nhds (rootParam_zero S a ▸ ha))
  have hr1 : ball (0 : ℂ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left r r')
  have hr2 : ball (0 : ℂ) (min r r') ⊆ ball 0 r' := ball_subset_ball (min_le_right r r')
  obtain ⟨D, h4, h5, h6⟩ := exists_differentiableOn_doublePole isOpen_ball (d1.mono hr1)
    (i1.mono hr1) fun z hz => n1 z (hr1 hz)
  have d3 := d1.deriv isOpen_ball
  have d4 := d2.deriv isOpen_ball
  classical
  refine ⟨min r r', fun ζ ξ => E (rootParam S b ζ) (rootParam S a ξ) * (deriv (rootParam S b) ζ *
    deriv (rootParam S a) ξ) + if a = b then D ζ ξ else 0, lt_min hr hr', fun ξ hξ => ?_,
    fun ζ hζ => ?_, fun ζ hζ ξ hξ h => ?_⟩
  · refine DifferentiableOn.fun_add (((h1 _ (m2 (hr2 hξ))).comp (d1.mono hr1)
      (m1.mono_left hr1)).fun_mul ((d3.mono hr1).mul_const _)) ?_
    split_ifs
    exacts [h4 ξ hξ, differentiableOn_const 0]
  · refine DifferentiableOn.fun_add (((h2 _ (m1 (hr1 hζ))).comp (d2.mono hr2)
      (m2.mono_left hr2)).fun_mul ((d4.mono hr2).const_mul _)) ?_
    split_ifs
    exacts [h5 ζ hζ, differentiableOn_const 0]
  · beta_reduce
    rcases eq_or_ne a b with rfl | hab
    · rw [rootKernel, h3 _ (m1 (hr1 hζ)) _ (m2 (hr2 hξ)) fun _ => i1.ne (hr1 hζ) (hr1 hξ) (h rfl),
        if_pos rfl, if_pos rfl, if_pos rfl]
      linear_combination h6 ζ hζ ξ hξ (h rfl)
    · have hba : b.1 ≠ a.1 := fun e => hab (Subtype.ext e.symm)
      rw [rootKernel, h3 _ (m1 (hr1 hζ)) _ (m2 (hr2 hξ)) fun e => absurd e hba, if_neg hba,
        if_neg hab, if_neg hab]
      ring

/-- The symmetry of the Bergman kernel. -/
theorem rootKernel_comm (ζ ξ : ℂ) : rootKernel S a b ζ ξ = rootKernel S b a ξ ζ := by
  rw [rootKernel, kernelCoeff_comm S.isNormalised.symm, rootKernel, mul_comm (deriv _ ζ)]

variable {S a b}

theorem IsRegularPart.analyticAt {ρ : ℝ} {E : ℂ → ℂ → ℂ} (hE : IsRegularPart S a b ρ E) (k : ℕ) :
    AnalyticAt ℂ (fun ζ => taylorCoeff 0 k (E ζ)) 0 :=
  analyticAt_taylorCoeff isOpen_ball isOpen_ball hE.2.1 hE.2.2.1 (mem_ball_self hE.1)
    (mem_ball_self hE.1) k

theorem IsRegularPart.swap {ρ : ℝ} {E : ℂ → ℂ → ℂ} (hE : IsRegularPart S a b ρ E) :
    IsRegularPart S b a ρ fun ξ ζ => E ζ ξ :=
  ⟨hE.1, hE.2.2.1, hE.2.1, fun ξ hξ ζ hζ h => by
    rw [rootKernel_comm, hE.2.2.2 ζ hζ ξ hξ fun e => (h e.symm).symm, ← neg_sub ξ, neg_sq]
    classical exact congrArg (· + _) (if_congr eq_comm rfl rfl)⟩

/-- The regular part at conjugate points. -/
theorem IsRegularPart.analyticAt_neg {ρ : ℝ} {E : ℂ → ℂ → ℂ} (hE : IsRegularPart S a b ρ E) :
    AnalyticAt ℂ (fun ζ => E ζ (-ζ)) 0 := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hE.1)] with ζ hζ
  have hζ' : -ζ ∈ ball (0 : ℂ) ρ := by simpa using hζ
  exact ((Supplements.SeveralVariables.differentiableOn_uncurry isOpen_ball isOpen_ball hE.2.1
    hE.2.2.1).differentiableAt (prod_mem_nhds (isOpen_ball.mem_nhds hζ)
      (isOpen_ball.mem_nhds hζ'))).comp (f := fun ζ => (ζ, -ζ)) ζ (by fun_prop)

/-- **The Bergman kernel at conjugate points.** -/
theorem IsRegularPart.eventually_chartCoeff₂ {ρ : ℝ} {E : ℂ → ℂ → ℂ}
    (hE : IsRegularPart S a a ρ E) :
    ∀ᶠ ζ in 𝓝[≠] 0, chartCoeff₂ S.bergman a (rootParam S a ζ) (rootParam S a (-ζ)) *
      (deriv (rootParam S a) ζ * deriv (rootParam S a) (-ζ)) =
        1 / 4 * (ζ ^ 2)⁻¹ + E ζ (-ζ) := by
  have h1 := (tendsto_rootParam S a).eventually ((chartAt ℂ a.1).open_target.mem_nhds
    (mem_chart_target ℂ a.1))
  have h2 : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := Continuous.tendsto' continuous_neg _ _ neg_zero
  have h3 := ball_mem_nhds (0 : ℂ) hE.1
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds (h2.eventually h1),
    mem_nhdsWithin_of_mem_nhds h3, mem_nhdsWithin_of_mem_nhds (h2.eventually h3),
    self_mem_nhdsWithin] with ζ e1 e2 e3 e4 (hζ : ζ ≠ 0)
  have h4 : kernelCoeff S.bergman (chartMem a.1) (chartMem a.1) (rootParam S a ζ)
      (rootParam S a (-ζ)) = chartCoeff₂ S.bergman a (rootParam S a ζ) (rootParam S a (-ζ)) := by
    rw [kernelCoeff, formOf_eq_chartCoeff _ e1]
    exact congrArg (chartCoeff · a.1 _) (funext fun p => formOf_eq_chartCoeff _ e2)
  rw [← h4, ← rootKernel, hE.2.2.2 ζ e3 _ e4 fun _ => (neg_ne_self.2 hζ).symm, if_pos rfl]
  ring

variable (S)

/-- The Taylor coefficient of order `2 m` of the Bergman kernel in the second point at `a`, for
`i = (a, m)`, as a one-form in the first point. -/
def evenForm (i : S.ramification × ℕ) (p : X) : ℂ :=
  PowerSeries.coeff (2 * i.2) (taylorSeries (rootCoeff S i.1 (S.bergman p)))

variable {S}

/-- The one-forms are the Taylor coefficients of the Bergman kernel at two ramification points. -/
theorem eventually_rootCoeff_evenForm (a b : S.ramification) (m : ℕ) :
    ∀ᶠ ζ in 𝓝[≠] 0, rootCoeff S b (evenForm S (a, m)) ζ =
      taylorCoeff 0 (2 * m) (rootKernel S a b ζ) := by
  filter_upwards [eventually_rootParam_notMem S b, mem_nhdsWithin_of_mem_nhds
    ((tendsto_rootParam S b).eventually ((chartAt ℂ b.1).open_target.mem_nhds
      (mem_chart_target ℂ b.1)))] with ζ h1 h2
  set q := (extChartAt 𝓘(ℂ) b.1).symm (rootParam S b ζ) with hq
  have h3 : rootKernel S a b ζ =ᶠ[𝓝 0] fun ξ => deriv (extChartAt 𝓘(ℂ) q ∘
      (extChartAt 𝓘(ℂ) b.1).symm) (rootParam S b ζ) * deriv (rootParam S b) ζ *
        rootCoeff S a (S.bergman q) ξ := by
    filter_upwards [(tendsto_rootParam S a).eventually ((chartAt ℂ a.1).open_target.mem_nhds
      (mem_chart_target ℂ a.1))] with ξ h3
    have h4 : kernelCoeff S.bergman (chartMem b.1) (chartMem a.1) (rootParam S b ζ)
        (rootParam S a ξ) = chartCoeff (S.bergman q) a (rootParam S a ξ) *
          deriv (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) b.1).symm) (rootParam S b ζ) := by
      rw [kernelCoeff, formOf_apply _ (chartMem b.1) h2, formOf_eq_chartCoeff _ h3]
      rfl
    rw [rootKernel, h4, rootCoeff]
    ring
  have h4 : evenForm S (a, m) q = taylorCoeff 0 (2 * m) (rootCoeff S a (S.bergman q)) :=
    PowerSeries.coeff_mk _ _
  rw [taylorCoeff_congr h3, taylorCoeff_const_mul (analyticAt_rootCoeff_bergman h1), rootCoeff,
    chartCoeff, ← hq, h4]
  ring

open Classical in
/-- **The one-forms at the ramification points.** -/
theorem IsRegularPart.eventually_evenForm {ρ : ℝ} {E : ℂ → ℂ → ℂ} (hE : IsRegularPart S a b ρ E)
    (m : ℕ) : ∀ᶠ ζ in 𝓝[≠] 0, rootCoeff S b (evenForm S (a, m)) ζ =
      (if a = b then (2 * (m : ℂ) + 1) * (ζ ^ (2 * (m + 1)))⁻¹ else 0) +
        taylorCoeff 0 (2 * m) (E ζ) := by
  filter_upwards [eventually_rootCoeff_evenForm a b m, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hE.1)] with ζ h1 (h2 : ζ ≠ 0) h3
  have h4 : AnalyticAt ℂ (E ζ) 0 :=
    (hE.2.2.1 ζ h3).analyticAt (ball_mem_nhds 0 hE.1)
  rw [h1]
  split_ifs with hab
  · have h5 : rootKernel S a b ζ =ᶠ[𝓝 0] deriv (pointTest ζ) + E ζ := by
      filter_upwards [ball_mem_nhds 0 hE.1, isOpen_ne.mem_nhds h2.symm] with ξ h5 h6
      rw [hE.2.2.2 ζ h3 ξ h5 fun _ => h6.symm, if_pos hab, Pi.add_apply, deriv_pointTest, one_div]
    have h6 : AnalyticAt ℂ (deriv (pointTest ζ)) 0 := (analyticAt_pointTest h2).deriv
    rw [taylorCoeff_congr h5, taylorCoeff, iteratedDeriv_add h6.contDiffAt h4.contDiffAt, add_div]
    refine congrArg (· + _) ((taylorCoeff_deriv _ 0 (2 * m)).trans ?_)
    rw [taylorCoeff_pointTest h2, sub_zero]
    push_cast
    ring
  · rw [zero_add]
    refine taylorCoeff_congr ?_ _
    filter_upwards [ball_mem_nhds 0 hE.1] with ξ h5
    rw [hE.2.2.2 ζ h3 ξ h5 fun h => absurd h hab, if_neg hab, zero_add]

variable (S)

/-- The even Taylor coefficients of the regular part of the Bergman kernel. -/
def regularCoeff (i j : S.ramification × ℕ) : ℂ :=
  residue (fun ζ => rootCoeff S j.1 (evenForm S i) ζ / ζ ^ (2 * j.2 + 1)) 0

variable {S}

theorem IsRegularPart.regularCoeff_eq {ρ : ℝ} {E : ℂ → ℂ → ℂ} (hE : IsRegularPart S a b ρ E)
    (m n : ℕ) : regularCoeff S (a, m) (b, n) =
      taylorCoeff 0 (2 * n) fun ζ => taylorCoeff 0 (2 * m) (E ζ) := by
  classical
  have h2 := ((hasCircleResidue_pow_inv 0 (2 * (m + 1) + (2 * n + 1))).const_mul
    (if a = b then 2 * (m : ℂ) + 1 else 0)).add
      (hasCircleResidue_div_pow (hE.analyticAt (2 * m)) (2 * n))
  rw [if_neg (show ¬2 * (m + 1) + (2 * n + 1) = 1 by omega), mul_zero, zero_add] at h2
  refine (h2.congr ?_).residue_eq
  filter_upwards [hE.eventually_evenForm m] with ζ h3
  rw [h3, sub_zero, add_div]
  split_ifs
  · rw [pow_add ζ (2 * (m + 1)), mul_inv, div_eq_mul_inv, mul_assoc]
  · rw [zero_div, zero_mul]

/-- **The symmetry of the coefficients** of the one-forms at the ramification points. -/
theorem regularCoeff_comm (i j : S.ramification × ℕ) : regularCoeff S i j = regularCoeff S j i := by
  obtain ⟨a, m⟩ := i
  obtain ⟨b, n⟩ := j
  obtain ⟨ρ, E, hE⟩ := exists_isRegularPart S a b
  rw [hE.regularCoeff_eq, hE.swap.regularCoeff_eq]
  exact taylorCoeff_comm isOpen_ball isOpen_ball hE.2.1 hE.2.2.1 (mem_ball_self hE.1)
    (mem_ball_self hE.1) _ _

end TopologicalRecursion.Symmetry
