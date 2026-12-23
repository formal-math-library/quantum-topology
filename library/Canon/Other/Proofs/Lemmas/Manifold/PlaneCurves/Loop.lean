import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
# Embedded loops in the plane and their isotopy

A loop is a smooth curve of period one without double points and with nonzero velocity. Two loops
are isotopic when a smooth family of loops joins them, with the parameters.
-/

noncomputable section

open Complex Set Filter
open scoped Topology ContDiff

namespace Canon.PlaneCurves

/-- A smooth embedded closed curve in the plane with a parameter of period one. -/
structure IsLoop (c : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  periodic : Function.Periodic c 1
  inj : ∀ s t, c s = c t → ∃ m : ℤ, t = s + m
  deriv_ne : ∀ t, deriv c t ≠ 0

/-- A smooth family of loops starts at `c` and ends at `c'`. -/
def LoopIsotopic (c c' : ℝ → ℂ) : Prop :=
  ∃ Φ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry Φ) ∧ (∀ s, IsLoop (Φ s)) ∧ Φ 0 = c ∧ Φ 1 = c'

/-- A family of loops over the unit interval gives an isotopy. -/
lemma LoopIsotopic.of_family {Φ : ℝ → ℝ → ℂ} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop (Φ s)) : LoopIsotopic (Φ 0) (Φ 1) :=
  ⟨fun s => Φ (Real.smoothTransition s),
    hΦ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun _ => h _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    by simp [Real.smoothTransition.zero], by simp [Real.smoothTransition.one]⟩

lemma LoopIsotopic.refl {c : ℝ → ℂ} (h : IsLoop c) : LoopIsotopic c c :=
  ⟨fun _ => c, h.contDiff.comp contDiff_snd, fun _ => h, rfl, rfl⟩

lemma LoopIsotopic.symm {c c' : ℝ → ℂ} (h : LoopIsotopic c c') : LoopIsotopic c' c := by
  obtain ⟨Φ, hΦ, hl, h0, h1⟩ := h
  exact ⟨fun s => Φ (1 - s),
    hΦ.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd),
    fun s => hl _, by simp [h1], by simp [h0]⟩

lemma LoopIsotopic.isLoop_left {c c' : ℝ → ℂ} (h : LoopIsotopic c c') : IsLoop c := by
  obtain ⟨Φ, -, hl, rfl, -⟩ := h
  exact hl 0

lemma LoopIsotopic.trans {c c' c'' : ℝ → ℂ} (h : LoopIsotopic c c') (h' : LoopIsotopic c' c'') :
    LoopIsotopic c c'' := by
  obtain ⟨Φ, hΦ, hΦl, rfl, hΦ1⟩ := h
  obtain ⟨Ψ, hΨ, hΨl, hΨ0, rfl⟩ := h'
  let f : ℝ → ℝ := fun s => Real.smoothTransition (4 * s - 1 / 2)
  let g : ℝ → ℝ := fun s => Real.smoothTransition (4 * s - 5 / 2)
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun s => if s < 1 / 2 then Φ (f s) else Ψ (g s), ?_, fun s => ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    have hFc : ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ (f q.1) q.2 :=
      hΦ.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)
    have hGc : ContDiff ℝ ∞ fun q : ℝ × ℝ => Ψ (g q.1) q.2 :=
      hΨ.comp ((hg.comp contDiff_fst).prodMk contDiff_snd)
    by_cases hp : p.1 < 1 / 2
    · refine hFc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hp] with q hq
      exact congrFun (if_pos hq) q.2
    · refine hGc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show (3 / 8 : ℝ) < p.1 by linarith)] with q hq
      have hq' : (3 / 8 : ℝ) < q.1 := hq
      show (if q.1 < 1 / 2 then Φ (f q.1) else Ψ (g q.1)) q.2 = _
      split_ifs with h2
      · simp only [f, g, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * q.1 - 1 / 2 by linarith),
          Real.smoothTransition.zero_of_nonpos (show 4 * q.1 - 5 / 2 ≤ 0 by linarith), hΦ1, hΨ0]
      · rfl
  · beta_reduce
    split_ifs
    exacts [hΦl _, hΨl _]
  · simp [f, Real.smoothTransition.zero_of_nonpos]
  · simp [g, Real.smoothTransition.one_of_one_le,
      show (1 : ℝ) ≤ 4 - 5 / 2 by norm_num]
    norm_num

/-- Shifting the parameter gives an isotopic loop. -/
lemma IsLoop.isotopic_shift {c : ℝ → ℂ} (h : IsLoop c) (a : ℝ) :
    LoopIsotopic c fun t => c (t + a) := by
  have hl : ∀ b : ℝ, IsLoop fun t => c (t + b) := fun b =>
    ⟨h.contDiff.comp (contDiff_id.add contDiff_const),
      fun t => by show c (t + 1 + b) = c (t + b); rw [add_right_comm]; exact h.periodic _,
      fun s t e => by obtain ⟨m, hm⟩ := h.inj _ _ e; exact ⟨m, by linarith⟩,
      fun t => by rw [deriv_comp_add_const]; exact h.deriv_ne _⟩
  exact ⟨fun s t => c (t + s * a), h.contDiff.comp
    (contDiff_snd.add (contDiff_fst.mul contDiff_const)),
    fun s => hl _, by simp, by simp⟩

end Canon.PlaneCurves

end
