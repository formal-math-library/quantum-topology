/-
Covariantly constant sections of the projectivised Verlinde bundle and parallel sections of the
Verlinde bundle itself; the action of mapping classes on its fibres.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism

/-!
# Parallel multiples of covariantly constant sections

Hitchin's connection `∇̂` is only projectively flat, so that a flat section is one of the
projectivised Verlinde bundle.  Along a path in Teichmüller space a field of lines is covariantly
constant exactly when a parallel section of the Verlinde bundle spans it, and this section is unique
up to a constant factor.  A mapping class carries the fibres of the Verlinde bundle onto each other.

## Main results

* `QuantumRep.SUn.QuantumModuli.isCovariantConstant_iff_existsUnique_parallel`: covariantly constant
  sections of the projectivised bundle are the lines of parallel sections.
* `QuantumRep.SUn.QuantumModuli.translate_apply_mem_verlindeFibre_iff`: translation by a mapping
  class `φ` carries the fibre of the Verlinde bundle at `φ⁻¹ • h` onto that at `h`.
-/

open FurtherTheory.Faithful FurtherTheory.Faithful.Marking FlatConnection
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ}

section Parallel

variable {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Where the covariant derivative of `S` is `a S`, the multiple `f S` is parallel if and only if
`f' = -a f`. -/
theorem covDerivAlong_smul_eq_zero_iff {t : ℝ} {a : ℂ} {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f t)
    (h0 : S (c t) ≠ 0)
    (ha : ∀ p, HasDerivAt (fun τ => S (c τ) p)
      (u (c t) (markingVelocity c t) (S (c t)) p + a * S (c t) p) t) :
    covDerivAlong markingVelocity u c (fun τ => f τ • S (c τ)) t = 0 ↔ deriv f t = -a * f t := by
  have h : covDerivAlong markingVelocity u c (fun τ => f τ • S (c τ)) t =
      (deriv f t + a * f t) • S (c t) := funext fun p => by
    simp only [covDerivAlong, Pi.smul_apply, smul_eq_mul, map_smul]
    rw [(hf.hasDerivAt.fun_mul (ha p)).deriv]
    ring
  rw [h, smul_eq_zero_iff_left h0, add_eq_zero_iff_eq_neg, neg_mul]

/-- If the multiple `f S` is parallel, the covariant derivative of `S` is `-(f' / f) S`. -/
theorem hasDerivAt_of_covDerivAlong_smul_eq_zero {t : ℝ} {f : ℝ → ℂ}
    (hf : DifferentiableAt ℝ f t) (h0 : f t ≠ 0) {p : Q.CircleBundle}
    (hS : DifferentiableAt ℝ (fun τ => S (c τ) p) t)
    (h : covDerivAlong markingVelocity u c (fun τ => f τ • S (c τ)) t = 0) :
    HasDerivAt (fun τ => S (c τ) p)
      (u (c t) (markingVelocity c t) (S (c t)) p + -deriv f t / f t * S (c t) p) t := by
  have h1 := congrFun h p
  simp only [covDerivAlong, Pi.smul_apply, smul_eq_mul, map_smul, Pi.zero_apply] at h1
  rw [(hf.hasDerivAt.fun_mul hS.hasDerivAt).deriv] at h1
  refine hS.hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination h1

/-- A scalar linear differential equation with continuous coefficient has exactly one solution with
the value one at zero, and this has no zero. -/
theorem existsUnique_deriv_eq_mul {a : ℝ → ℂ} (ha : Continuous a) :
    ∃! f : ℝ → ℂ, f 0 = 1 ∧ (∀ t, f t ≠ 0) ∧ Differentiable ℝ f ∧ ∀ t, deriv f t = -a t * f t := by
  have hE (t : ℝ) : HasDerivAt (fun t => Complex.exp (∫ τ in (0 : ℝ)..t, a τ))
      (Complex.exp (∫ τ in (0 : ℝ)..t, a τ) * a t) t :=
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.cexp
  have hf (t : ℝ) : HasDerivAt (fun t => Complex.exp (-∫ τ in (0 : ℝ)..t, a τ))
      (Complex.exp (-∫ τ in (0 : ℝ)..t, a τ) * -a t) t :=
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.cexp
  refine ⟨fun t => Complex.exp (-∫ τ in (0 : ℝ)..t, a τ), ⟨by simp, fun t => Complex.exp_ne_zero _,
    fun t => (hf t).differentiableAt, fun t => by rw [(hf t).deriv, mul_comm]⟩, ?_⟩
  rintro f ⟨hf0, -, hfd, hfe⟩
  have h (t : ℝ) : HasDerivAt (fun t => f t * Complex.exp (∫ τ in (0 : ℝ)..t, a τ)) 0 t :=
    ((hfd t).hasDerivAt.fun_mul (hE t)).congr_deriv (by rw [hfe]; ring)
  have hc (t : ℝ) : f t * Complex.exp (∫ τ in (0 : ℝ)..t, a τ) = 1 := by
    rw [is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0]
    simp [hf0]
  exact funext fun t => by rw [Complex.exp_neg, eq_inv_of_mul_eq_one_left (hc t)]

/-- **Covariantly constant sections of the projectivised Verlinde bundle** are the lines of parallel
sections: a section of it, given by non-zero holomorphic sections `S h` that vary smoothly along
paths, is covariantly constant exactly when along every path there is one multiple `f S` with
`f 0 = 1` that is parallel for Hitchin's connection, `∇̂(f S) = 0`. -/
theorem isCovariantConstant_iff_existsUnique_parallel (hu : Q.IsHitchinOperator k u)
    (hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh ∧ S h ≠ 0)
    (hsame : ∀ h h', IsTeichmullerPoint h → IsTeichmullerPoint h' → SameMarkedStructure h h' →
      ∃ a : ℂ, S h' = a • S h)
    (hsm : ∀ c, IsSmoothMarkingCurve c → ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × Q.CircleBundle => S (c q.1) q.2) :
    Q.IsCovariantConstant k u hu S ↔ ∀ c, IsSmoothMarkingCurve c →
      ∃! f : ℝ → ℂ, f 0 = 1 ∧ (∀ t, f t ≠ 0) ∧ Differentiable ℝ f ∧
        ∀ t, covDerivAlong markingVelocity u c (fun τ => f τ • S (c τ)) t = 0 := by
  have hF (c) (hc : IsSmoothMarkingCurve c) (p) : ContDiff ℝ ∞ fun τ => S (c τ) p :=
    ((hsm c hc).comp (contMDiff_id.prodMk contMDiff_const (f := fun τ : ℝ => τ)
      (g := fun _ : ℝ => p))).contDiff
  constructor
  · intro h c hc
    choose a ha using h.2.2 c hc
    have hcont : Continuous a := continuous_iff_continuousAt.2 fun t₀ => by
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (hS (c t₀) (hc.1 t₀)).2
      have hG : Continuous fun τ => u (c τ) (markingVelocity c τ) (S (c τ)) p := by
        refine ((hu.smooth_velocity (fun τ σ => c (τ + σ))
          (fun τ => ⟨fun σ => hc.1 _, fun x i j => (hc.2 x i j).comp (by fun_prop)⟩)
          (fun x i j => (hc.2 x i j).comp (by fun_prop)) (fun τ => S (c τ))
          (fun τ => (hS _ (hc.1 τ)).1.1) (hsm c hc)).continuous.comp
            (Continuous.prodMk_left p)).congr fun τ => ?_
        have hv : markingVelocity (fun σ => c (τ + σ)) 0 = markingVelocity c τ := by
          funext x i j
          simpa [markingVelocity] using
            deriv_comp_const_add (fun σ => (markedGenerator (c σ) x).1 i j) τ 0
        simp [hv]
      refine ((((hF c hc p).continuous_deriv (by simp)).sub hG).continuousAt.div
        (hF c hc p).continuous.continuousAt hp).congr ?_
      filter_upwards [(hF c hc p).continuous.continuousAt.eventually_ne hp] with τ hτ
      rw [Pi.div_apply, Pi.sub_apply, (ha τ p).deriv, add_sub_cancel_left,
        mul_div_cancel_right₀ _ hτ]
    refine (existsUnique_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hf => forall_congr' fun t => ?_).2 (existsUnique_deriv_eq_mul hcont)
    exact covDerivAlong_smul_eq_zero_iff (hf t) (hS _ (hc.1 t)).2 (ha t)
  · refine fun h => ⟨hS, hsame, fun c hc t => ?_⟩
    obtain ⟨f, -, hf0, hf, h⟩ := (h c hc).exists
    exact ⟨_, fun p => hasDerivAt_of_covDerivAlong_smul_eq_zero (hf t) (hf0 t)
      ((hF c hc p).differentiable (by simp) t) (h t)⟩

end Parallel

/-- **Translation by a mapping class** `φ` carries the holomorphic sections at `φ⁻¹ • h`, and no
others, to the holomorphic sections at `h`. -/
theorem translate_apply_mem_verlindeFibre_iff {φ : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = φ • m) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    Q.translate φ Ψ S h ∈ Q.verlindeFibre k h hh ↔
      S (h.comp φ.1.toMonoidHom) ∈ Q.verlindeFibre k _ (isTeichmullerPoint_comp hh φ) :=
  comp_symm_mem_verlindeFibre_iff hh _ Ψ

end QuantumRep.SUn.QuantumModuli

end
