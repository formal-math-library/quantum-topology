/-
Families of sections and of operators that fail single clauses of smoothness or invariance.
-/
import Canon.QuantumRep.SUn.HitchinFlatness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Single clauses of a connection with smooth scalar curvature

The trivial connection does not preserve lines that move, as the derivative of a section leaves
them.  A family of sections with finitely many continuous derivatives only is not smooth, and the
one-forms `x ^ (m + 1) |x| dy` on the plane have scalar curvatures with `m` continuous derivatives
that are not smooth.  A scalar curvature is linear in the velocities.

## Main results

* `QuantisationTheory.FlatnessClauses.not_preservesFibres_movingLine`
* `QuantisationTheory.FlatnessClauses.not_isSmoothFamilyOfSections_pow_mul_abs`
* `QuantisationTheory.FlatnessClauses.not_hasScalarCurvatureOn_pow_mul_abs`
* `QuantisationTheory.FlatnessClauses.curvatureOnFamily_linear_velocity`
-/

open QuantumRep.SUn
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantisationTheory.FlatnessClauses

/-- The function `x|x|` has derivative `2|x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · refine ((hasDerivAt_pow 2 x).neg.congr_of_eventuallyEq ?_).congr_deriv (by
      simp [abs_of_neg h])
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [abs_of_neg (Set.mem_Iio.1 hy)]; ring
  · simp only [abs_zero, mul_zero]
    refine hasDerivAt_iff_tendsto_slope.2 ?_
    refine (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [slope_def_field, hy]
  · refine ((hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_).congr_deriv (by
      simp [abs_of_pos h])
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [abs_of_pos (Set.mem_Ioi.1 hy)]; ring

/-- The function `x ^ (m + 1) |x|` has derivative `(m + 2) x ^ m |x|`. -/
theorem hasDerivAt_pow_mul_abs (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (m + 1) * |y|) ((m + 2) * (x ^ m * |x|)) x := by
  have h := (hasDerivAt_pow m x).mul (hasDerivAt_mul_abs x)
  have e : (fun y : ℝ => y ^ (m + 1) * |y|) = (fun y => y ^ m) * fun y => y * |y| := by
    funext y
    simp only [Pi.mul_apply]
    ring
  rw [e]
  refine h.congr_deriv ?_
  rcases m with - | m
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

/-- The function `x ^ m |x|` has not more than `m` continuous derivatives. -/
theorem not_contDiff_pow_mul_abs (m : ℕ) :
    ¬ ContDiff ℝ ((m : WithTop ℕ∞) + 1) fun y : ℝ => y ^ m * |y| := by
  induction m with
  | zero =>
    intro h
    refine not_differentiableAt_abs_zero ?_
    simpa using h.differentiable (by simp) 0
  | succ m ih =>
    intro h
    have h1 := (contDiff_succ_iff_deriv.1 h).2.2
    rw [show deriv (fun y : ℝ => y ^ (m + 1) * |y|) =
        fun x : ℝ => (m + 2) * (x ^ m * |x|) from
      funext fun x => (hasDerivAt_pow_mul_abs m x).deriv] at h1
    refine ih ?_
    have h2 := h1.const_smul ((m + 2 : ℝ)⁻¹)
    have h3 : ((m : ℝ) + 2) ≠ 0 := by positivity
    simpa [h3, Pi.smul_def] using h2

/-- **The trivial connection does not preserve moving lines.** -/
theorem not_preservesFibres_movingLine :
    ¬ PreservesFibres (A := ℝ) (valid := fun _ => True) (path := fun c => c = id)
      (fun _ _ _ => trivial) (fun a _ => Submodule.span ℂ {fun x : ℝ => ((x + a : ℝ) : ℂ)})
      (fun c t => deriv c t) (fun _ _ => 0)
      (fun S => S = fun a x => ((x + a : ℝ) : ℂ)) := by
  intro h
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (h _ rfl id rfl 0)
  have h0 := congrFun hz 0
  have h1 : HasDerivAt (fun τ : ℝ => ((0 + τ : ℝ) : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 0).ofReal_comp
  simp [derivSubOperator] at h0
  have h2 : deriv (fun x : ℝ => (x : ℂ)) 0 = 1 := by simpa using h1.deriv
  simp [h2] at h0

/-- **A family with finitely many continuous derivatives is no smooth family of sections.** -/
theorem not_isSmoothFamilyOfSections_pow_mul_abs (m : ℕ) :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : ℝ) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      Eq (fun Γ => Γ = fun σ _ => σ) (fun a _ => ((a ^ m * |a| : ℝ) : ℂ)) := by
  rintro ⟨-, -, h⟩
  have h1 := contMDiff_iff_contDiff.1 ((h _ rfl).comp
    (((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff).prodMk
      (contMDiff_const (c := (0 : ℝ)))))
  have h2 : ContDiff ℝ ∞ fun a : ℝ => a ^ m * |a| := Complex.reCLM.contDiff.comp h1
  exact not_contDiff_pow_mul_abs m (h2.of_le (by exact_mod_cast le_top))

/-- The case of one derivative. -/
theorem not_isSmoothFamilyOfSections_mul_abs :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : ℝ) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      Eq (fun Γ => Γ = fun σ _ => σ) (fun a _ => ((a * |a| : ℝ) : ℂ)) := by
  simpa only [pow_one] using not_isSmoothFamilyOfSections_pow_mul_abs 1

/-- **The one-form `x ^ (m + 1) |x| dy` has no smooth scalar curvature.** -/
theorem not_hasScalarCurvatureOn_pow_mul_abs (m : ℕ) :
    ¬ HasScalarCurvatureOn (fun Γ : ℝ → ℝ → ℝ × ℝ => Γ = fun σ τ => (σ, τ))
      (fun (c : ℝ → ℝ × ℝ) t => deriv c t)
      (fun a v => ((a.1 ^ (m + 1) * |a.1| * v.2 : ℝ) : ℂ) •
        (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun S : ℝ × ℝ → Unit → ℂ => S = fun _ _ => 1) := by
  rintro ⟨α, -, hα, hc⟩
  have hσ : ∀ s t : ℝ, deriv (fun σ' : ℝ => (σ', t)) s = (1, 0) := fun s t =>
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).deriv
  have hτ : ∀ s t : ℝ, deriv (fun τ' : ℝ => (s, τ')) t = (0, 1) := fun s t =>
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).deriv
  have key : ∀ σ : ℝ, α (σ, 0) (1, 0) (0, 1) = -(((m + 2) * (σ ^ m * |σ|) : ℝ) : ℂ) := by
    intro σ
    have h := hc _ rfl _ rfl σ 0 ()
    simp [curvatureOnFamily, covDerivAlong, hσ, hτ] at h
    have hd := ((hasDerivAt_pow_mul_abs m σ).ofReal_comp).deriv
    push_cast at hd
    rw [← h, hd]
    push_cast
    ring
  have h := (hα _ rfl).comp ((contDiff_id (E := ℝ)).prodMk (contDiff_const (c := (0 : ℝ))))
  have h' : ContDiff ℝ ∞ fun σ : ℝ => -(((m + 2) * (σ ^ m * |σ|) : ℝ) : ℂ) := by
    simpa [Function.comp_def, hσ, hτ, key] using h
  have h'' := (Complex.reCLM.contDiff.comp h').const_smul (-(m + 2 : ℝ)⁻¹)
  have h3 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have e : (fun σ : ℝ => σ ^ m * |σ|) = fun σ => -(m + 2 : ℝ)⁻¹ •
      (Complex.reCLM ∘ fun σ : ℝ => -(((m + 2) * (σ ^ m * |σ|) : ℝ) : ℂ)) σ := by
    funext σ
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re,
      smul_eq_mul]
    field_simp
  rw [← e] at h''
  exact not_contDiff_pow_mul_abs m (h''.of_le (by exact_mod_cast le_top))

/-- The case of the one-form `x|x| dy`. -/
theorem not_hasScalarCurvatureOn_mul_abs :
    ¬ HasScalarCurvatureOn (fun Γ : ℝ → ℝ → ℝ × ℝ => Γ = fun σ τ => (σ, τ))
      (fun (c : ℝ → ℝ × ℝ) t => deriv c t)
      (fun a v => ((a.1 * |a.1| * v.2 : ℝ) : ℂ) • (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun S : ℝ × ℝ → Unit → ℂ => S = fun _ _ => 1) := by
  simpa only [zero_add, pow_one] using not_hasScalarCurvatureOn_pow_mul_abs 0

/-- **The curvature is linear in the velocity in the first parameter.** For a scalar curvature
the value at a point depends on the two velocities alone, and linearly. -/
theorem curvatureOnFamily_linear_velocity {A V X : Type*} [AddCommGroup V] [Module ℝ V]
    {family : (ℝ → ℝ → A) → Prop} {velocity : (ℝ → A) → ℝ → V}
    {u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {sec : (A → X → ℂ) → Prop}
    (h : HasScalarCurvatureOn family velocity u sec) {Γ : Fin 3 → ℝ → ℝ → A}
    (hΓ : ∀ i, family (Γ i)) {S : A → X → ℂ} (hS : sec S) {a : A} {σ τ : Fin 3 → ℝ}
    (ha : ∀ i, Γ i (σ i) (τ i) = a) {v : Fin 3 → V} {w : V}
    (hv : ∀ i, velocity (fun σ' => Γ i σ' (τ i)) (σ i) = v i)
    (hw : ∀ i, velocity (Γ i (σ i)) (τ i) = w) {r : ℝ} (hr : v 2 = r • v 0 + v 1) :
    curvatureOnFamily velocity u (Γ 2) S (σ 2) (τ 2) =
      r • curvatureOnFamily velocity u (Γ 0) S (σ 0) (τ 0) +
        curvatureOnFamily velocity u (Γ 1) S (σ 1) (τ 1) := by
  obtain ⟨α, -, -, hc⟩ := h
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, hc _ (hΓ _) S hS, ha, hv, hw, hr, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul]
  ring

end QuantisationTheory.FlatnessClauses

end
