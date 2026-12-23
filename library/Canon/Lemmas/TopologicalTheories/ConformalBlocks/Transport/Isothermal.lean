/-
Isothermal coordinates depending smoothly on finitely many parameters.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.SmallPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Coordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isothermal coordinates with several parameters

Let `μ` be a smooth complex function near a point of `P × ℂ`, `P` a finite-dimensional space of
parameters, of modulus less than one at the point.  Near it there is a smooth `f` with
`∂f/∂z̄ = μ ∂f/∂z` and `∂f/∂z ≠ 0`: at each parameter an isothermal coordinate of `μ`.

## Main results

* `FarTopology.ConformalBlocks.exists_isothermal_solution`: the local coordinate.
-/

open scoped Topology ComplexConjugate
open Filter FloerAnalysis.Beltrami

noncomputable section

namespace FarTopology.ConformalBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative `∂f/∂z` of a function of parameters and a complex variable. -/
def dzParam (f : P × ℂ → ℂ) (p : P × ℂ) : ℂ :=
  (fderiv ℝ f p (0, 1) - Complex.I * fderiv ℝ f p (0, Complex.I)) / 2

/-- The derivative `∂f/∂z̄` of a function of parameters and a complex variable. -/
def dbarParam (f : P × ℂ → ℂ) (p : P × ℂ) : ℂ :=
  (fderiv ℝ f p (0, 1) + Complex.I * fderiv ℝ f p (0, Complex.I)) / 2

variable {k : ℕ} (L : P ≃L[ℝ] (Fin k → ℝ))

/-- The change of coordinates `(p, z) ↦ (z + a z̄, p)`, with real coordinates. -/
def straightenParam (a : ℂ) : (P × ℂ) →L[ℝ] (Fin (k + 2) → ℝ) :=
  let X : (P × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ P ℂ +
    a • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ P ℂ))
  ContinuousLinearMap.pi (Fin.cons (Complex.reCLM.comp X) (Fin.cons (Complex.imCLM.comp X)
    fun i => ((ContinuousLinearMap.proj i).comp (L : P →L[ℝ] Fin k → ℝ)).comp
      (ContinuousLinearMap.fst ℝ P ℂ)))

/-- The inverse of the change of coordinates. -/
def unstraightenParam (a : ℂ) : (Fin (k + 2) → ℝ) →L[ℝ] P × ℂ :=
  let X : (Fin (k + 2) → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)
  ((L.symm : (Fin k → ℝ) →L[ℝ] P).comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ.succ)).prod
    ((1 - (‖a‖ : ℂ) ^ 2)⁻¹ • (X - a • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp X))

/-- The inverse undoes the change of coordinates. -/
theorem unstraightenParam_straightenParam {a : ℂ} (ha : ‖a‖ < 1) (p : P × ℂ) :
    unstraightenParam L a (straightenParam L a p) = p := by
  have hne : (1 - (‖a‖ : ℂ) ^ 2) ≠ 0 := by
    intro h
    have h2 : (1 : ℝ) - ‖a‖ ^ 2 = 0 := by exact_mod_cast h
    nlinarith [norm_nonneg a]
  have hx : ((straightenParam L a p 0 : ℝ) : ℂ) + Complex.I * (straightenParam L a p 1 : ℝ) =
      p.2 + a * conj p.2 := by
    apply Complex.ext <;> simp [straightenParam]
  refine Prod.ext ?_ ?_
  · refine L.injective ?_
    rw [show (unstraightenParam L a (straightenParam L a p)).1 =
      L.symm fun i => straightenParam L a p i.succ.succ from rfl, L.apply_symm_apply]
    funext i
    simp [straightenParam]
  · show (1 - (‖a‖ : ℂ) ^ 2)⁻¹ * (((straightenParam L a p 0 : ℝ) : ℂ) +
        Complex.I * (straightenParam L a p 1 : ℝ) -
      a * conj (((straightenParam L a p 0 : ℝ) : ℂ) +
        Complex.I * (straightenParam L a p 1 : ℝ))) = p.2
    rw [hx, inv_mul_eq_iff_eq_mul₀ hne, map_add, map_mul, Complex.conj_conj, ← Complex.mul_conj' a]
    ring

/-- **Isothermal coordinates with parameters**: a smooth solution of the Beltrami equation near a
point, with `∂f/∂z ≠ 0`. -/
theorem exists_isothermal_solution [FiniteDimensional ℝ P] {μ : P × ℂ → ℂ} {O : Set (P × ℂ)}
    (hO : IsOpen O) (hμ : ContDiffOn ℝ (⊤ : ℕ∞) μ O) {p₀ : P × ℂ} (hp₀ : p₀ ∈ O)
    (h1 : ‖μ p₀‖ < 1) :
    ∃ f : P × ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ᶠ p in 𝓝 p₀, ‖μ p‖ < 1 ∧ dbarParam f p = μ p * dzParam f p ∧ dzParam f p ≠ 0 := by
  classical
  let L : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  -- cut the coefficient off
  have hO' : O ∩ {p | ‖μ p‖ < 1} ∈ 𝓝 p₀ := inter_mem (hO.mem_nhds hp₀)
    ((hμ.continuousOn.continuousAt (hO.mem_nhds hp₀)).norm.preimage_mem_nhds (Iio_mem_nhds h1))
  set a := μ p₀ with ha
  set q : (Fin (Module.finrank ℝ P + 2) → ℝ) → P × ℂ := fun x => p₀ + unstraightenParam L a x
    with hq
  have hqc : Continuous q := by rw [hq]; fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hqc.continuousAt.preimage_mem_nhds
      (show O ∩ {p | ‖μ p‖ < 1} ∈ 𝓝 (q 0) by simpa [hq] using hO'))
  let b : ContDiffBump (0 : Fin (Module.finrank ℝ P + 2) → ℝ) :=
    ⟨ε / 2, ε, by positivity, by linarith⟩
  set ν : (Fin (Module.finrank ℝ P + 2) → ℝ) → ℂ := fun x =>
    b x • ((μ (q x) - a) / (1 - μ (q x) * conj a)) with hνdef
  have hden : ∀ p ∈ O ∩ {p | ‖μ p‖ < 1}, 1 - μ p * conj a ≠ 0 := by
    intro p hp h
    have h2 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_conj] at h2
    nlinarith [show ‖μ p‖ < 1 from hp.2, norm_nonneg (μ p), norm_nonneg a, h1]
  have hν : ContDiff ℝ (⊤ : ℕ∞) ν := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ Metric.closedBall 0 ε
    · have hμx : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => μ (q x)) x :=
        (hμ.contDiffAt (hO.mem_nhds (hball hx).1)).comp x
          (contDiff_const.add (unstraightenParam L a).contDiff).contDiffAt
      simp only [hνdef, div_eq_mul_inv]
      exact b.contDiffAt.smul ((hμx.sub contDiffAt_const).mul
        ((contDiffAt_const.sub (hμx.mul contDiffAt_const)).inv (hden _ (hball hx))))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [hνdef]
      simp only
      rw [b.zero_of_le_dist (le_of_lt (not_le.1 fun h => hy (Metric.mem_closedBall.2 h))),
        zero_smul]
  have hν0 : ν 0 = 0 := by simp [hνdef, hq, ha]
  obtain ⟨r, u, hr, hup, hus, hsmall, hgerm⟩ := exists_small_periodic hν hν0
  obtain ⟨g, hg, hgeq⟩ :=
    exists_periodic_solution (i := (0 : Fin (Module.finrank ℝ P + 2))) (j := 1) (by simp)
      hup hus hsmall
  set Φ : P × ℂ → (Fin (Module.finrank ℝ P + 2) → ℝ) :=
    fun p => straightenParam L a (r⁻¹ • (p - p₀)) with hΦ
  refine ⟨g ∘ Φ, hg.comp ((straightenParam L a).contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul _)), ?_⟩
  have hΦd : ∀ p, HasFDerivAt Φ (r⁻¹ • straightenParam L a) p := fun p => by
    have h := ((r⁻¹ • straightenParam L a).hasFDerivAt (x := p - p₀)).comp p
      ((hasFDerivAt_id p).sub_const p₀)
    refine (h.congr_fderiv (ContinuousLinearMap.comp_id _)).congr_of_eventuallyEq
      (Eventually.of_forall fun p' => ?_)
    simp [hΦ]
  have hΦc : Continuous Φ := by rw [hΦ]; fun_prop
  have hlim : Tendsto Φ (𝓝 p₀) (𝓝 0) := by simpa [hΦ] using hΦc.tendsto p₀
  have hlim' : Tendsto (fun p => r • Φ p) (𝓝 p₀) (𝓝 0) := by
    simpa using hlim.const_smul r
  filter_upwards [hlim.eventually hgerm,
    hlim'.eventually (Metric.closedBall_mem_nhds 0 (show (0 : ℝ) < ε / 2 by positivity))]
    with p hp hpb
  have hqp : q (r • Φ p) = p := by
    rw [hq, hΦ]
    simp only
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      unstraightenParam_straightenParam L h1]
    abel
  have hmem := hball (Metric.closedBall_subset_closedBall (by linarith) hpb)
  rw [Set.mem_preimage, hqp] at hmem
  refine ⟨hmem.2, ?_⟩
  set A := dz 0 1 g (Φ p) with hA
  have hA0 : A ≠ 0 := (hgeq (Φ p)).2
  have hνval : ν (r • Φ p) = (μ p - a) / (1 - μ p * conj a) := by
    simp only [hνdef]
    rw [hqp, b.one_of_mem_closedBall hpb, one_smul]
  have hB : dbar 0 1 g (Φ p) = ν (r • Φ p) * A := by rw [(hgeq (Φ p)).1, hp]
  have hD : ∀ ζ : ℂ, fderiv ℝ (g ∘ Φ) p (0, ζ) =
      (r⁻¹ : ℝ) • (A * (ζ + a * conj ζ) + ν (r • Φ p) * A * conj (ζ + a * conj ζ)) := by
    intro ζ
    rw [fderiv_comp p (hg.differentiable (by simp) _) (hΦd p).differentiableAt, (hΦd p).fderiv,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, map_smul]
    congr 1
    have hs : straightenParam L a (0, ζ) =
        (ζ + a * conj ζ).re • Pi.single (0 : Fin (Module.finrank ℝ P + 2)) (1 : ℝ) +
        (ζ + a * conj ζ).im • Pi.single (1 : Fin (Module.finrank ℝ P + 2)) (1 : ℝ) := by
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
        simp [straightenParam, Fin.ext_iff]
    rw [hs, ← hB]
    exact map_plane_eq (fderiv ℝ g (Φ p) : (Fin (Module.finrank ℝ P + 2) → ℝ) →ₗ[ℝ] ℂ) _ _ _
  set c := ν (r • Φ p) with hc
  clear_value c A
  have hdz : dzParam (g ∘ Φ) p = (r⁻¹ : ℝ) * (A * (1 + c * conj a)) := by
    rw [dzParam, hD, hD]
    simp only [Complex.real_smul, map_add, map_mul, map_one, Complex.conj_I,
      map_neg, neg_neg]
    linear_combination (-((r⁻¹ : ℝ) : ℂ) / 2 * A * (1 - a - c + c * conj a)) * Complex.I_mul_I
  have hdbar : dbarParam (g ∘ Φ) p = (r⁻¹ : ℝ) * (A * (a + c)) := by
    rw [dbarParam, hD, hD]
    simp only [Complex.real_smul, map_add, map_mul, map_one, Complex.conj_I,
      map_neg, neg_neg]
    linear_combination (((r⁻¹ : ℝ) : ℂ) / 2 * A * (1 - a - c + c * conj a)) * Complex.I_mul_I
  have hne := hden p hmem
  refine ⟨?_, ?_⟩
  · rw [hdz, hdbar, hνval]
    field_simp
    ring
  · rw [hdz]
    refine mul_ne_zero (by simp [hr.ne']) (mul_ne_zero hA0 ?_)
    have h3 : 1 + c * conj a = (1 - a * conj a) / (1 - μ p * conj a) := by
      rw [hνval]
      field_simp
      ring
    rw [h3]
    refine div_ne_zero (fun h => ?_) hne
    have h4 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_conj] at h4
    nlinarith [norm_nonneg a]

end FarTopology.ConformalBlocks

end
