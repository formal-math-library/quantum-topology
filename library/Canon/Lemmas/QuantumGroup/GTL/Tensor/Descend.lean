/-
Periodic meromorphic functions as functions of the exponential.
-/
import Canon.Lemmas.QuantumGroup.GTL.Kernel
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.DiscreteSubset

/-!
# Descent along `exp (2πis)` and identity of meromorphic functions

A meromorphic function of period one with an expansion in powers of `exp (2πis)` far up is a
meromorphic function of `exp (2πis)`, with that expansion at `0`.  Meromorphic functions on the
plane that agree near one point agree outside a discrete set.

## Main results

* `QuantumGroup.GTL.exists_descend`
* `QuantumGroup.GTL.eventuallyEq_codiscrete_of_meromorphicOn`
* `QuantumGroup.GTL.tendsto_cycExp_codiscrete`
-/

noncomputable section

open Filter Topology Complex
open scoped Real

namespace QuantumGroup.GTL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A property holding outside a discrete set holds near each point, except perhaps there. -/
theorem eventually_codiscrete_iff {p : ℂ → Prop} :
    (∀ᶠ z in codiscrete ℂ, p z) ↔ ∀ x, ∀ᶠ z in 𝓝[≠] x, p z := by
  rw [Filter.Eventually, codiscrete, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  simp [Filter.Eventually]

/-- A map with nonzero derivative everywhere pulls codiscrete sets back to codiscrete sets. -/
theorem tendsto_codiscrete_of_hasDerivAt {f f' : ℂ → ℂ} (h : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, f' x ≠ 0) : Tendsto f (codiscrete ℂ) (codiscrete ℂ) :=
  tendsto_def.2 fun _ hs => eventually_codiscrete_iff.2 fun x =>
    ((h x).tendsto_nhdsNE (h' x)).eventually (eventually_codiscrete_iff.1 hs (f x))

/-- The derivative of `exp (2πis)`. -/
theorem hasDerivAt_cycExp (s : ℂ) : HasDerivAt cycExp (cycExp s * (2 * π * I)) s := by
  have := ((hasDerivAt_id' s).const_mul (2 * (π : ℂ) * I)).cexp
  rwa [mul_one] at this

/-- **The exponential pulls codiscrete sets back to codiscrete sets.** -/
theorem tendsto_cycExp_codiscrete : Tendsto cycExp (codiscrete ℂ) (codiscrete ℂ) :=
  tendsto_codiscrete_of_hasDerivAt hasDerivAt_cycExp
    fun s => mul_ne_zero (cycExp_ne_zero s) Complex.two_pi_I_ne_zero

/-- Translations pull codiscrete sets back to codiscrete sets. -/
theorem tendsto_add_codiscrete (a : ℂ) :
    Tendsto (fun s => s + a) (codiscrete ℂ) (codiscrete ℂ) :=
  tendsto_codiscrete_of_hasDerivAt (fun s => (hasDerivAt_id s).add_const a) fun _ => one_ne_zero

/-- Negation pulls codiscrete sets back to codiscrete sets. -/
theorem tendsto_neg_codiscrete : Tendsto (fun s : ℂ => -s) (codiscrete ℂ) (codiscrete ℂ) :=
  tendsto_codiscrete_of_hasDerivAt (fun s => (hasDerivAt_id s).neg)
    fun _ => neg_ne_zero.2 one_ne_zero

/-- **Meromorphic functions on the plane that agree near a point agree outside a discrete
set.** -/
theorem eventuallyEq_codiscrete_of_meromorphicOn {f g : ℂ → E} (hf : MeromorphicOn f Set.univ)
    (hg : MeromorphicOn g Set.univ) {z₀ : ℂ} (h : f =ᶠ[𝓝[≠] z₀] g) :
    f =ᶠ[codiscrete ℂ] g := by
  refine eventually_codiscrete_iff.2 fun x => ?_
  have h₀ : meromorphicOrderAt (f - g) z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz => sub_eq_zero.2 hz)
  have hx : meromorphicOrderAt (f - g) x = ⊤ := by
    by_contra hne
    exact (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem (hf.sub hg)
      ⟨Set.univ_nonempty, isPreconnected_univ⟩).1 ⟨x, trivial, hne⟩ z₀ trivial h₀
  exact (meromorphicOrderAt_eq_top_iff.1 hx).mono fun z hz => sub_eq_zero.1 hz

/-- The same for functions with values in a finite-dimensional space, read through functionals. -/
theorem eventuallyEq_codiscrete_of_forall_dual {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {f g : ℂ → M}
    (hf : ∀ φ : Module.Dual ℂ M, MeromorphicOn (fun s => φ (f s)) Set.univ)
    (hg : ∀ φ : Module.Dual ℂ M, MeromorphicOn (fun s => φ (g s)) Set.univ) {z₀ : ℂ}
    (h : f =ᶠ[𝓝[≠] z₀] g) : f =ᶠ[codiscrete ℂ] g := by
  set b := Module.finBasis ℂ M
  filter_upwards [eventually_all.2 fun k => eventuallyEq_codiscrete_of_meromorphicOn
    (hf (b.coord k)) (hg (b.coord k)) (h.mono fun z hz => congrArg (b.coord k) hz)] with s hs
  exact b.ext_elem hs

/-- The same for operators on a finite-dimensional space, read through matrix coefficients. -/
theorem eventuallyEq_codiscrete_of_forall_coeff {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    {f g : ℂ → M →ₗ[ℂ] N}
    (hf : ∀ (φ : Module.Dual ℂ N) t, MeromorphicOn (fun s => φ (f s t)) Set.univ)
    (hg : ∀ (φ : Module.Dual ℂ N) t, MeromorphicOn (fun s => φ (g s t)) Set.univ) {z₀ : ℂ}
    (h : f =ᶠ[𝓝[≠] z₀] g) : f =ᶠ[codiscrete ℂ] g := by
  set b := Module.finBasis ℂ M
  filter_upwards [eventually_all.2 fun k => eventuallyEq_codiscrete_of_forall_dual
    (f := fun s => f s (b k)) (g := fun s => g s (b k)) (fun φ => hf φ (b k))
    (fun φ => hg φ (b k)) (h.mono fun z hz => LinearMap.congr_fun hz (b k))] with s hs
  exact b.ext hs

/-- **A periodic meromorphic function with an expansion far up descends along the exponential.** -/
theorem exists_descend {S : ℂ → E} {a : ℕ → E} {T : ℝ} (hS : ∀ s, MeromorphicAt S s)
    (hper : ∀ s, S (s + 1) = S s)
    (ha : ∀ s : ℂ, T < s.im → HasSum (fun n => cycExp s ^ n • a n) (S s)) :
    ∃ R : ℂ → E, (∀ ζ, MeromorphicAt R ζ) ∧ (∀ s, R (cycExp s) = S s) ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => ζ ^ n • a n) (R ζ) := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  set R : ℂ → E := fun ζ => S (Complex.log ζ / (2 * π * I))
  have hpow : ∀ ζ : ℂ, ζ ≠ 0 → cycExp (Complex.log ζ / (2 * π * I)) = ζ := fun ζ hζ => by
    rw [cycExp, mul_div_cancel₀ _ h2, Complex.exp_log hζ]
  have hR : ∀ s, R (cycExp s) = S s := fun s => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (cycExp_ne_zero s))
    rw [show R (cycExp s) = S (s + n * 1) from congrArg S (by
      rw [mul_one, div_eq_iff h2, cycExp] at *; rw [hn]; ring)]
    exact Function.Periodic.int_mul hper n s
  have hnear : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => ζ ^ n • a n) (R ζ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-(2 * π * T))))] with ζ hne hζ
    have hne' : ζ ≠ 0 := hne
    have him : T < (Complex.log ζ / (2 * π * I)).im := by
      rw [show (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I by push_cast; ring, ← div_div,
        Complex.div_I, neg_im, mul_I_im, Complex.div_ofReal_re, Complex.log_re,
        lt_neg, div_lt_iff₀ (by positivity)]
      rw [Metric.mem_ball, dist_zero_right] at hζ
      linarith [(Real.log_lt_iff_lt_exp (norm_pos_iff.2 hne')).2 hζ]
    simpa only [hpow ζ hne'] using ha _ him
  refine ⟨R, fun ζ₀ => ?_, hR, hnear⟩
  rcases eq_or_ne ζ₀ 0 with rfl | hζ₀
  · set R₀ := Function.update R 0 (a 0)
    have han : AnalyticAt ℂ R₀ 0 := by
      refine ⟨fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n),
        hasFPowerSeriesAt_iff.2 ?_⟩
      rw [eventually_nhdsWithin_iff] at hnear
      filter_upwards [hnear] with ζ hζ
      simp only [zero_add, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
        Pi.one_apply, Finset.prod_const_one, one_smul]
      rcases eq_or_ne ζ 0 with rfl | hne
      · simpa [R₀] using hasSum_single (f := fun n => (0 : ℂ) ^ n • a n) 0
          fun n hn => by simp [hn]
      · simpa [R₀, Function.update_of_ne hne] using hζ hne
    exact han.meromorphicAt.congr (eventually_nhdsWithin_of_forall fun ζ hζ =>
      Function.update_of_ne hζ _ _)
  · obtain ⟨s₀, rfl⟩ : ∃ s, cycExp s = ζ₀ := ⟨_, hpow ζ₀ hζ₀⟩
    set g : ℂ → ℂ := fun ζ => s₀ + Complex.log (ζ / cycExp s₀) / (2 * π * I)
    have hg : AnalyticAt ℂ g (cycExp s₀) :=
      analyticAt_const.add (((analyticAt_clog (by
        simp only [id, div_self hζ₀]; exact Complex.one_mem_slitPlane)).comp
          (analyticAt_id.div_const)).div_const)
    have hg0 : g (cycExp s₀) = s₀ := by simp [g, div_self hζ₀]
    refine ((hg0.symm ▸ hS s₀ : MeromorphicAt S (g (cycExp s₀))).comp_analyticAt hg).congr
      (nhdsWithin_le_nhds ((isOpen_ne.eventually_mem hζ₀).mono fun ζ hζ => ?_))
    have : cycExp (g ζ) = ζ := by
      rw [cycExp_add, hpow _ (div_ne_zero hζ hζ₀), mul_div_cancel₀ _ hζ₀]
    exact (hR (g ζ)).symm.trans (congrArg R this)

end QuantumGroup.GTL
