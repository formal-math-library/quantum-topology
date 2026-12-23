/-
Operations on smooth families of core systems: constant families, reparametrisation, reversal
and concatenation.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Operations on families of core systems

A smooth family of core systems (`Skein.Fibred.IsCoreFamily`) can be reparametrised by a smooth
map of the parameter interval, run backwards, and two families can be run one after the other
when the first ends where the second begins.  So being joined by a smooth family of core systems
is an equivalence relation on core systems.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant family on a core system is a family of core systems. -/
theorem IsCoreSystem.isCoreFamily_const {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) :
    IsCoreFamily I fun _ : ℝ => c :=
  ⟨fun i => (hc.1 i).comp contDiff_snd.contMDiff, fun _ _ => hc⟩

/-- A family of core systems reparametrised by a smooth map that carries the parameter interval
`[0, 1]` into itself is a family of core systems. -/
theorem IsCoreFamily.comp {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h01 : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1) :
    IsCoreFamily I fun u => C (φ u) := by
  refine ⟨fun i => ?_, fun u hu => hC.2 _ (h01 u hu)⟩
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (φ q.1, q.2) :=
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  exact (hC.1 i).comp h

/-- A family of core systems run backwards is a family of core systems. -/
theorem IsCoreFamily.symm {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) :
    IsCoreFamily I fun u => C (1 - u) :=
  hC.comp (contDiff_const.sub contDiff_id) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- A smooth step: `0` up to `1/4` and `1` from `3/4` on, with values in `[0, 1]`. -/
def step (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1 / 2)

/-- The step function is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step function takes values between `0` and `1`. -/
theorem step_mem_Icc (t : ℝ) : step t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The step function vanishes up to `1 / 4`. -/
theorem step_eq_zero {t : ℝ} (h : t ≤ 1 / 4) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step function is `1` from `3 / 4` on. -/
theorem step_eq_one {t : ℝ} (h : 3 / 4 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- **Concatenation of families of core systems.**  If a family of core systems ends where a
second one begins, there is a family of core systems from the beginning of the first to the end
of the second: the first run through on `[0, 1/2]` and the second on `[1/2, 1]`, each slowed
down to a halt near its ends.  Each of its core systems is one of the two families. -/
theorem IsCoreFamily.trans_forall {n : ℕ} {C C' : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hC' : IsCoreFamily I C') (h : C 1 = C' 0) :
    ∃ C'' : ℝ → Fin n → ℝ → M, IsCoreFamily I C'' ∧ C'' 0 = C 0 ∧ C'' 1 = C' 1 ∧
      ∀ Q : (Fin n → ℝ → M) → Prop, (∀ u ∈ Icc (0 : ℝ) 1, Q (C u)) →
        (∀ u ∈ Icc (0 : ℝ) 1, Q (C' u)) → ∀ u, Q (C'' u) := by
  classical
  refine ⟨fun u => if u ≤ 1 / 2 then C (step (2 * u)) else C' (step (2 * u - 1)),
    ⟨fun i => ?_, fun u hu => ?_⟩, ?_, ?_, fun Q hQ hQ' u => ?_⟩
  · -- near every point the family is one of two smooth families
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C (step (2 * q.1)) i q.2 :=
      (hC.comp (φ := fun u => step (2 * u)) (contDiff_step.comp (by fun_prop))
        fun u _ => step_mem_Icc _).1 i
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C' (step (2 * q.1 - 1)) i q.2 :=
      (hC'.comp (φ := fun u => step (2 * u - 1)) (contDiff_step.comp (by fun_prop))
        fun u _ => step_mem_Icc _).1 i
    intro q
    rcases lt_or_ge q.1 (5 / 8) with hq | hq
    · refine (h1 q).congr_of_eventuallyEq ?_
      have hU : {p : ℝ × ℝ | p.1 < 5 / 8} ∈ nhds q :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hq
      filter_upwards [hU] with p hp
      by_cases hp' : p.1 ≤ 1 / 2
      · simp only [hp', if_true]
      · simp only [hp', if_false]
        have hp1 : p.1 < 5 / 8 := hp
        rw [step_eq_zero (by linarith), step_eq_one (by linarith [not_le.1 hp']), h]
    · refine (h2 q).congr_of_eventuallyEq ?_
      have hU : {p : ℝ × ℝ | 3 / 8 < p.1} ∈ nhds q :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (3 / 8 : ℝ) < q.1 by linarith)
      filter_upwards [hU] with p hp
      by_cases hp' : p.1 ≤ 1 / 2
      · simp only [hp', if_true]
        have hp1 : 3 / 8 < p.1 := hp
        rw [step_eq_one (by linarith), step_eq_zero (by linarith), h]
      · simp only [hp', if_false]
  · by_cases hu' : u ≤ 1 / 2
    · simp only [hu', if_true]
      exact hC.2 _ (step_mem_Icc _)
    · simp only [hu', if_false]
      exact hC'.2 _ (step_mem_Icc _)
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h0, if_true]
    rw [step_eq_zero (by norm_num)]
  · have h1 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h1, if_false]
    rw [step_eq_one (by norm_num)]
  · by_cases hu' : u ≤ 1 / 2
    · simp only [hu', if_true]
      exact hQ _ (step_mem_Icc _)
    · simp only [hu', if_false]
      exact hQ' _ (step_mem_Icc _)

/-- Two families of core systems, the second beginning where the first ends, join to one. -/
theorem IsCoreFamily.trans {n : ℕ} {C C' : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hC' : IsCoreFamily I C') (h : C 1 = C' 0) :
    ∃ C'' : ℝ → Fin n → ℝ → M, IsCoreFamily I C'' ∧ C'' 0 = C 0 ∧ C'' 1 = C' 1 := by
  obtain ⟨C'', h₁, h₂, h₃, -⟩ := hC.trans_forall hC' h
  exact ⟨C'', h₁, h₂, h₃⟩

end Skein.Fibred
