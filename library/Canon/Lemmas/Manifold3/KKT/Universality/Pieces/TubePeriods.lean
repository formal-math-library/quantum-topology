/-
The periods of closed one-forms on the circles of a solid torus of a tube.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.PrimitiveOn
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePrimitive

/-!
# Periods on the circles of a tube

A one-form closed on a punctured solid torus of a tube has one period on all meridians.

## Main results

* `Knot.Tube.loopIntegral_meridian_congr`;
* `Manifold.IsSmoothFormOn.continuous_loopIntegrand`: the integrand of a period is continuous.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {U : Set M}
  {ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The integrand of the period of a smooth form along a smooth curve is continuous. -/
theorem IsSmoothFormOn.continuous_loopIntegrand (h : IsSmoothFormOn I U ν) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγU : ∀ s, γ s ∈ U) :
    Continuous fun s => ν (γ s) ![mfderiv 𝓘(ℝ) I γ s (1 : ℝ)] := by
  have h1 : Continuous fun s => (show ℝ [⋀^Fin 1]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ) I γ ν s) :=
    continuous_iff_continuousAt.2 fun s => (isSmoothFormOn_self_iff.1
      (h.pullback isOpen_univ (fun x _ => hγ x) fun x _ => hγU x) s (mem_univ s)).continuousAt
  refine ((ContinuousAlternatingMap.apply ℝ ℝ ℝ ![(1 : ℝ)]).continuous.comp h1).congr fun s => ?_
  show ν (γ s) (fun i => mfderiv 𝓘(ℝ) I γ s ((![(1 : ℝ)] : Fin 1 → ℝ) i)) = _
  congr 1
  funext i
  fin_cases i
  rfl

/-- A period of a combination of forms. -/
theorem loopIntegral_sub_sum {ι : Type*} [Fintype ι] {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγU : ∀ s, γ s ∈ U) (hν : IsSmoothFormOn I U ν) (c : ι → ℝ)
    {ψ : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hψ : ∀ j, IsSmoothFormOn I U (ψ j)) :
    loopIntegral γ (ν - ∑ j, c j • ψ j) =
      loopIntegral γ ν - ∑ j, c j * loopIntegral γ (ψ j) := by
  have hc := fun j => (hψ j).continuous_loopIntegrand hγ hγU
  unfold loopIntegral
  rw [← Finset.sum_congr rfl (fun j _ => intervalIntegral.integral_const_mul (c j) _),
    ← intervalIntegral.integral_finsetSum
      (fun j _ => ((hc j).const_mul (c j)).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((hν.continuous_loopIntegrand hγ hγU).intervalIntegrable _ _)
      ((continuous_finsetSum _ fun j _ => (hc j).const_mul (c j)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply]

end Manifold

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {U : Set M}
  {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Circles in a punctured solid torus in logarithmic coordinates. -/
theorem logTube_eq (T : Tube L) (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T i (t, w) = T i (t, Complex.exp (Complex.log w)) := by rw [Complex.exp_log hw]

variable (hν : Manifold.IsSmoothFormOn (𝓡 3) U ν)
  (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡 3) ν x = 0)
include hν hd

omit [T2Space M] in
/-- **All meridians have the same period.** -/
theorem loopIntegral_meridian_congr (T : Tube L) (i : Fin n)
    (hTU : ∀ t w, w ≠ 0 → ‖w‖ < 1 → T i (t, w) ∈ U) {t t' ρ ρ' : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (h0' : 0 < ρ') (h1' : ρ' < 1) :
    Manifold.loopIntegral (fun s : ℝ => T i (t, ρ * Complex.exp (s * Complex.I))) ν =
      Manifold.loopIntegral (fun s : ℝ => T i (t', ρ' * Complex.exp (s * Complex.I))) ν := by
  set F : ℝ × ℂ → M := fun p => T i (p.1, Complex.exp p.2) with hF
  obtain ⟨hFs, -⟩ := T.contMDiff_logTube i
  have hcurve : ∀ {t σ : ℝ}, 0 < σ → (fun s : ℝ => T i (t, σ * Complex.exp (s * Complex.I))) =
      fun s : ℝ => F (t, (Real.log σ : ℂ) + s * Complex.I) := fun {t σ} hσ => by
    funext s
    simp only [F, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hσ]
  have hline : ∀ t σ : ℝ,
      ContDiff ℝ 1 fun s : ℝ => ((t, (Real.log σ : ℂ) + s * Complex.I) : ℝ × ℂ) := fun t σ =>
    contDiff_const.prodMk (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  rw [hcurve h0, hcurve h0']
  exact Manifold.loopIntegral_eq_of_convex
    (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)
    (convex_halfSpace_lt (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).isLinear 0)
    (D := logDomain) (fun p _ => hFs p)
    (fun p hp => hTU _ _ (Complex.exp_ne_zero _) (by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hp))
    hν hd (v := (0, 2 * Real.pi * Complex.I)) (fun p hp => by simpa using hp)
    (fun p _ => by simp [Complex.exp_add, Complex.exp_two_pi_mul_I])
    (hline _ _) (fun s => by simp [Real.log_neg h0 h1]) (by simp)
    (hline _ _) (fun s => by simp [Real.log_neg h0' h1']) (by simp)

end Knot.Tube

end
