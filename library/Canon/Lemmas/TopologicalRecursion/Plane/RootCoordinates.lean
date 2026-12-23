/-
The Bergman kernel of the projective line in square root coordinates.
-/
import Canon.Lemmas.TopologicalRecursion.Existence
import Canon.Lemmas.TopologicalRecursion.Symmetry.LocalExpansion

/-!
# Square root coordinates in genus zero

The projective line has the Bergman kernel `dp dq / (p - q) ^ 2`.  At every ramification point there
is a coordinate `ζ` in which the conjugation is the change of sign.  The even Taylor coefficients of
the Bergman kernel in it are one-forms, and their own even Taylor coefficients are symmetric.

## Main definitions

* `TopologicalRecursion.Plane.RootCoordinates`: the coordinates.
* `TopologicalRecursion.Plane.RootCoordinates.evenForm`: the even Taylor coefficients of the Bergman
  kernel.
* `TopologicalRecursion.Plane.RootCoordinates.regularCoeff`: the even Taylor coefficients of these
  one-forms.

## Main results

* `TopologicalRecursion.Plane.nonempty_rootCoordinates`: there are such coordinates.
* `TopologicalRecursion.Plane.RootCoordinates.IsRegularPart.eventually_evenForm`: the one-forms at
  the ramification points.
* `TopologicalRecursion.Plane.RootCoordinates.regularCoeff_comm`: the symmetry of their
  coefficients.
-/

noncomputable section

namespace TopologicalRecursion.Plane

open Filter Set Metric HahnSeries Symmetry
open scoped Topology

/-- Coordinates at the ramification points in which the conjugation is the change of sign, given by
their inverses. -/
structure RootCoordinates (dx : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ) where
  /-- The inverse of the coordinate. -/
  param : R → ℂ → ℂ
  analyticAt_param : ∀ a, AnalyticAt ℂ (param a) 0
  param_zero : ∀ a, param a 0 = a
  deriv_param_zero : ∀ a, deriv (param a) 0 = 1
  eventually_conj : ∀ a : R, ∀ᶠ ζ in 𝓝 0, σ a (param a ζ) = param a (-ζ)
  exists_eq_mul : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, dx (param a ζ) * deriv (param a) ζ = κ * ζ

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}

/-- Near a ramification point, but not there, the points are not ramification points. -/
theorem eventually_notMem (R : Finset ℂ) (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, z ∉ R := by
  have hR : ∀ᶠ z in 𝓝 a, z ∉ (R : Set ℂ) \ {a} :=
    (R.finite_toSet.sdiff (t := {a})).isClosed.isOpen_compl.eventually_mem (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hR, self_mem_nhdsWithin] with z h1 (h2 : z ≠ a)
  exact fun h => h1 ⟨h, h2⟩

/-- There are such coordinates. -/
theorem nonempty_rootCoordinates (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a)) :
    Nonempty (RootCoordinates dx R σ) := by
  have key (a : R) : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = a ∧ deriv ψ 0 = 1 ∧
      (∀ᶠ ζ in 𝓝 0, σ a (ψ ζ) = ψ (-ζ)) ∧
        ∃ κ : ℂ, κ ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, dx (ψ ζ) * deriv ψ ζ = κ * ζ := by
    have hσ := hσ a a.2
    obtain ⟨τ, hτ, h0, h1, h2⟩ :=
      exists_squareRootCoordinate hσ.2.2.2.2.1 hσ.2.2.2.2.2.1 hσ.2.2.2.2.2.2
    obtain ⟨ψ, hψ, h3, h4, h5, h6⟩ := exists_localInverse hτ (h1 ▸ one_ne_zero)
    rw [h0] at hψ h3 h4 h6
    have h7 := hσ.eventually_coordinate hτ h0 h1 hσ.2.2.2.2.2.2 h2
    have hlim : Tendsto ψ (𝓝 0) (𝓝 a.1) := h3 ▸ hψ.continuousAt.tendsto
    have hlim' : Tendsto (σ a) (𝓝 a.1) (𝓝 a.1) := by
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
  choose ψ h1 h2 h3 h4 h5 using key
  exact ⟨⟨ψ, h1, h2, h3, h4, h5⟩⟩

namespace RootCoordinates

variable (C : RootCoordinates dx R σ) (a b : R)

/-- The coefficient of a one-form in the coordinate. -/
def formCoeff (φ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  φ (C.param a ζ) * deriv (C.param a) ζ

theorem tendsto_param : Tendsto (C.param a) (𝓝 0) (𝓝 a.1) := by
  have h := (C.analyticAt_param a).continuousAt.tendsto
  rwa [C.param_zero] at h

theorem tendsto_param_nhdsNE : Tendsto (C.param a) (𝓝[≠] 0) (𝓝[≠] a.1) := by
  have h := (C.analyticAt_param a).differentiableAt.hasDerivAt.tendsto_nhdsNE
    (C.deriv_param_zero a ▸ one_ne_zero)
  rwa [C.param_zero] at h

variable {a b}

/-- Where a one-form is holomorphic its coefficient is. -/
theorem analyticAt_formCoeff {φ : ℂ → ℂ} (h : AnalyticAt ℂ φ a) :
    AnalyticAt ℂ (C.formCoeff a φ) 0 :=
  AnalyticAt.fun_mul (AnalyticAt.fun_comp (by rwa [C.param_zero]) (C.analyticAt_param a))
    (C.analyticAt_param a).deriv

/-- The coefficient of the Bergman kernel. -/
theorem analyticAt_formCoeff_bergman {p : ℂ} (hp : p ∉ R) :
    AnalyticAt ℂ (C.formCoeff a (deriv (pointTest p))) 0 :=
  C.analyticAt_formCoeff (analyticAt_pointTest (ne_of_mem_of_not_mem a.2 hp).symm).deriv

/-! ### The Bergman kernel at two ramification points -/

variable (a b)

/-- The Bergman kernel in the coordinates at two ramification points. -/
def kernelAt (ζ ξ : ℂ) : ℂ :=
  deriv (C.param b) ζ * deriv (C.param a) ξ / (C.param b ζ - C.param a ξ) ^ 2

open Classical in
/-- The function `E` is the regular part of the Bergman kernel at two ramification points. -/
def IsRegularPart (ρ : ℝ) (E : ℂ → ℂ → ℂ) : Prop :=
  0 < ρ ∧ (∀ ξ ∈ ball (0 : ℂ) ρ, DifferentiableOn ℂ (fun ζ => E ζ ξ) (ball 0 ρ)) ∧
    (∀ ζ ∈ ball (0 : ℂ) ρ, DifferentiableOn ℂ (E ζ) (ball 0 ρ)) ∧
      ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ ξ ∈ ball (0 : ℂ) ρ, (a = b → ζ ≠ ξ) →
        C.kernelAt a b ζ ξ = (if a = b then 1 / (ζ - ξ) ^ 2 else 0) + E ζ ξ

theorem exists_isRegularPart : ∃ ρ E, C.IsRegularPart a b ρ E := by
  rcases eq_or_ne a b with rfl | hab
  · obtain ⟨ρ, hρ, d1, i1, n1, -⟩ := exists_ball_injOn (C.analyticAt_param a)
      (C.deriv_param_zero a ▸ one_ne_zero) univ_mem
    obtain ⟨D, h1, h2, h3⟩ := exists_differentiableOn_doublePole isOpen_ball d1 i1 n1
    refine ⟨ρ, D, hρ, h1, h2, fun ζ hζ ξ hξ h => ?_⟩
    rw [kernelAt, h3 ζ hζ ξ hξ (h rfl), if_pos rfl]
  · obtain ⟨U, V, hU, hV, hbU, haV, hUV⟩ :=
      t2_separation fun h : b.1 = a.1 => hab (Subtype.ext h.symm)
    obtain ⟨r, hr, d1, -, -, m1⟩ := exists_ball_injOn (C.analyticAt_param b)
      (C.deriv_param_zero b ▸ one_ne_zero) (hU.mem_nhds (C.param_zero b ▸ hbU))
    obtain ⟨r', hr', d2, -, -, m2⟩ := exists_ball_injOn (C.analyticAt_param a)
      (C.deriv_param_zero a ▸ one_ne_zero) (hV.mem_nhds (C.param_zero a ▸ haV))
    have hr1 : ball (0 : ℂ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left r r')
    have hr2 : ball (0 : ℂ) (min r r') ⊆ ball 0 r' := ball_subset_ball (min_le_right r r')
    have hne : ∀ ζ ∈ ball (0 : ℂ) (min r r'), ∀ ξ ∈ ball (0 : ℂ) (min r r'),
        (C.param b ζ - C.param a ξ) ^ 2 ≠ 0 := fun ζ hζ ξ hξ =>
      pow_ne_zero 2 (sub_ne_zero.2 (hUV.ne_of_mem (m1 (hr1 hζ)) (m2 (hr2 hξ))))
    refine ⟨min r r', C.kernelAt a b, lt_min hr hr', fun ξ hξ => ?_, fun ζ hζ => ?_,
      fun ζ _ ξ _ _ => by rw [if_neg hab, zero_add]⟩
    · exact (((d1.deriv isOpen_ball).mono hr1).mul_const _).fun_div
        (((d1.mono hr1).sub_const _).fun_pow 2) fun ζ hζ => hne ζ hζ ξ hξ
    · exact (((d2.deriv isOpen_ball).mono hr2).const_mul _).fun_div
        (((d2.mono hr2).const_sub _).fun_pow 2) (hne ζ hζ)

/-- The symmetry of the Bergman kernel. -/
theorem kernelAt_comm (ζ ξ : ℂ) : C.kernelAt a b ζ ξ = C.kernelAt b a ξ ζ := by
  rw [kernelAt, kernelAt, mul_comm, ← neg_sub, neg_sq]

variable {C a b} {ρ : ℝ} {E : ℂ → ℂ → ℂ}

theorem IsRegularPart.analyticAt (hE : C.IsRegularPart a b ρ E) (k : ℕ) :
    AnalyticAt ℂ (fun ζ => taylorCoeff 0 k (E ζ)) 0 :=
  analyticAt_taylorCoeff isOpen_ball isOpen_ball hE.2.1 hE.2.2.1 (mem_ball_self hE.1)
    (mem_ball_self hE.1) k

theorem IsRegularPart.swap (hE : C.IsRegularPart a b ρ E) :
    C.IsRegularPart b a ρ fun ξ ζ => E ζ ξ :=
  ⟨hE.1, hE.2.2.1, hE.2.1, fun ξ hξ ζ hζ h => by
    rw [kernelAt_comm, hE.2.2.2 ζ hζ ξ hξ fun e => (h e.symm).symm, ← neg_sub ξ, neg_sq]
    classical exact congrArg (· + _) (if_congr eq_comm rfl rfl)⟩

/-- The regular part at conjugate points. -/
theorem IsRegularPart.analyticAt_neg (hE : C.IsRegularPart a b ρ E) :
    AnalyticAt ℂ (fun ζ => E ζ (-ζ)) 0 := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hE.1)] with ζ hζ
  have hζ' : -ζ ∈ ball (0 : ℂ) ρ := by simpa using hζ
  exact ((Supplements.SeveralVariables.differentiableOn_uncurry isOpen_ball isOpen_ball hE.2.1
    hE.2.2.1).differentiableAt (prod_mem_nhds (isOpen_ball.mem_nhds hζ)
      (isOpen_ball.mem_nhds hζ'))).comp (f := fun ζ => (ζ, -ζ)) ζ (by fun_prop)

/-- **The Bergman kernel at conjugate points.** -/
theorem IsRegularPart.eventually_bergman (hE : C.IsRegularPart a a ρ E) :
    ∀ᶠ ζ in 𝓝[≠] 0, 1 / (C.param a ζ - C.param a (-ζ)) ^ 2 *
      (deriv (C.param a) ζ * deriv (C.param a) (-ζ)) = 1 / 4 * (ζ ^ 2)⁻¹ + E ζ (-ζ) := by
  have h2 : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := Continuous.tendsto' continuous_neg _ _ neg_zero
  have h3 := ball_mem_nhds (0 : ℂ) hE.1
  filter_upwards [mem_nhdsWithin_of_mem_nhds h3, mem_nhdsWithin_of_mem_nhds (h2.eventually h3),
    self_mem_nhdsWithin] with ζ e3 e4 (hζ : ζ ≠ 0)
  rw [one_div_mul_eq_div, ← kernelAt, hE.2.2.2 ζ e3 _ e4 fun _ => (neg_ne_self.2 hζ).symm,
    if_pos rfl]
  ring

variable (C)

/-- The Taylor coefficient of order `2 m` of the Bergman kernel in the second point at `a`, for
`i = (a, m)`, as a one-form in the first point. -/
def evenForm (i : R × ℕ) (p : ℂ) : ℂ :=
  PowerSeries.coeff (2 * i.2) (taylorSeries (C.formCoeff i.1 (deriv (pointTest p))))

variable {C}

/-- The one-forms are the Taylor coefficients of the Bergman kernel at two ramification points. -/
theorem eventually_formCoeff_evenForm (a b : R) (m : ℕ) :
    ∀ᶠ ζ in 𝓝[≠] 0, C.formCoeff b (C.evenForm (a, m)) ζ =
      taylorCoeff 0 (2 * m) (C.kernelAt a b ζ) := by
  filter_upwards [(C.tendsto_param_nhdsNE b).eventually (eventually_notMem R b)] with ζ h1
  have h3 : C.kernelAt a b ζ = fun ξ => deriv (C.param b) ζ *
      C.formCoeff a (deriv (pointTest (C.param b ζ))) ξ := by
    funext ξ
    rw [kernelAt, formCoeff, deriv_pointTest]
    ring
  rw [h3, taylorCoeff_const_mul (C.analyticAt_formCoeff_bergman h1), formCoeff, mul_comm]
  exact congrArg _ (PowerSeries.coeff_mk _ _)

open Classical in
/-- **The one-forms at the ramification points.** -/
theorem IsRegularPart.eventually_evenForm (hE : C.IsRegularPart a b ρ E) (m : ℕ) :
    ∀ᶠ ζ in 𝓝[≠] 0, C.formCoeff b (C.evenForm (a, m)) ζ =
      (if a = b then (2 * (m : ℂ) + 1) * (ζ ^ (2 * (m + 1)))⁻¹ else 0) +
        taylorCoeff 0 (2 * m) (E ζ) := by
  filter_upwards [eventually_formCoeff_evenForm a b m, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hE.1)] with ζ h1 (h2 : ζ ≠ 0) h3
  have h4 : AnalyticAt ℂ (E ζ) 0 := (hE.2.2.1 ζ h3).analyticAt (ball_mem_nhds 0 hE.1)
  rw [h1]
  split_ifs with hab
  · have h5 : C.kernelAt a b ζ =ᶠ[𝓝 0] deriv (pointTest ζ) + E ζ := by
      filter_upwards [ball_mem_nhds 0 hE.1, isOpen_ne.mem_nhds h2.symm] with ξ h5 h6
      rw [hE.2.2.2 ζ h3 ξ h5 fun _ => h6.symm, if_pos hab, Pi.add_apply, deriv_pointTest, one_div]
    have h6 : AnalyticAt ℂ (deriv (pointTest ζ)) 0 := (analyticAt_pointTest h2).deriv
    rw [taylorCoeff_congr h5, taylorCoeff, iteratedDeriv_add h6.contDiffAt h4.contDiffAt, add_div]
    refine congrArg (· + _) ((Supplements.RamifiedRoot.taylorCoeff_deriv _ 0 (2 * m)).trans ?_)
    rw [taylorCoeff_pointTest h2, sub_zero]
    push_cast
    ring
  · rw [zero_add]
    refine taylorCoeff_congr ?_ _
    filter_upwards [ball_mem_nhds 0 hE.1] with ξ h5
    rw [hE.2.2.2 ζ h3 ξ h5 fun h => absurd h hab, if_neg hab, zero_add]

variable (C)

/-- The even Taylor coefficients of the regular part of the Bergman kernel. -/
def regularCoeff (i j : R × ℕ) : ℂ :=
  residue (fun ζ => C.formCoeff j.1 (C.evenForm i) ζ / ζ ^ (2 * j.2 + 1)) 0

variable {C}

theorem IsRegularPart.regularCoeff_eq (hE : C.IsRegularPart a b ρ E) (m n : ℕ) :
    C.regularCoeff (a, m) (b, n) =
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

variable (C) in
/-- **The symmetry of the coefficients** of the one-forms at the ramification points. -/
theorem regularCoeff_comm (i j : R × ℕ) : C.regularCoeff i j = C.regularCoeff j i := by
  obtain ⟨a, m⟩ := i
  obtain ⟨b, n⟩ := j
  obtain ⟨ρ, E, hE⟩ := C.exists_isRegularPart a b
  rw [hE.regularCoeff_eq, hE.swap.regularCoeff_eq]
  exact taylorCoeff_comm isOpen_ball isOpen_ball hE.2.1 hE.2.2.1 (mem_ball_self hE.1)
    (mem_ball_self hE.1) _ _

end RootCoordinates

end TopologicalRecursion.Plane
