import Canon.Lemmas.Skein.Wall.WallSard
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Generic linear perturbations of a function on a curve

Let `x`, `y`, `h` be smooth functions on an open set of real numbers.  For almost every `b` and
then almost every `a` the critical points of `x + a y + b h` at which the derivatives of `y` and
`h` do not both vanish are nondegenerate.  This only needs Sard's lemma in one variable.

## Main results

* `Skein.SLnCut.ae_ae_nondegenerate`: the generic parameters.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace Skein.SLnCut

open KRel

/-- Almost every `b` and then almost every `a` make the critical points of `x + a y + b h`
nondegenerate, where the derivatives of `y` and `h` do not both vanish. -/
theorem ae_ae_nondegenerate {O : Set ℝ} (hO : IsOpen O) {x y h : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x O) (hy : ContDiffOn ℝ ∞ y O) (hh : ContDiffOn ℝ ∞ h O) :
    ∀ᵐ b ∂(volume : Measure ℝ), ∀ᵐ a ∂(volume : Measure ℝ), ∀ t ∈ O,
      (deriv y t ≠ 0 ∨ deriv h t ≠ 0) → deriv (fun s => x s + b * h s + a * y s) t = 0 →
      deriv (deriv fun s => x s + b * h s + a * y s) t ≠ 0 := by
  have hd : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g O → ∀ t ∈ O,
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t := fun {g} hg t ht =>
    ⟨(hg.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp),
      ((hg.deriv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds ht)).differentiableAt
        (by simp)⟩
  -- the first parameter
  have hb : ∀ᵐ b ∂(volume : Measure ℝ), (∀ t ∈ O ∩ {t | deriv h t ≠ 0},
      deriv x t + b * deriv h t = 0 → deriv (fun s => deriv x s + b * deriv h s) t ≠ 0) ∧
      b ∉ (fun t => -deriv x t / deriv h t) ''
        {t | t ∈ O ∧ deriv y t = 0 ∧ deriv (deriv y) t ≠ 0} := by
    refine (ae_forall_deriv_add_mul_ne_zero (O := O ∩ {t | deriv h t ≠ 0})
      (fun t ht => (hd hx t ht.1).2) (fun t ht => (hd hh t ht.1).2) fun t ht => ht.2).and
      (measure_eq_zero_iff_ae_notMem.1 (Set.Countable.measure_zero (Set.Countable.image ?_ _) _))
    refine (countable_setOfPred_isolated_right_within (α := ℝ)
      (s := {t | t ∈ O ∧ deriv y t = 0 ∧ deriv (deriv y) t ≠ 0})).mono ?_
    intro t ht
    refine ⟨ht, ?_⟩
    refine empty_mem_iff_bot.1 (mem_of_superset (inter_mem self_mem_nhdsWithin
      (nhdsWithin_mono t (fun r (hr : r ∈ _ ∩ Ioi t) => (ne_of_gt hr.2 : r ≠ t))
        (((hd hy t ht.1).2.hasDerivAt).eventually_ne ht.2.2)))
      fun r hr => hr.2 hr.1.1.2.1)
  filter_upwards [hb] with b ⟨hb1, hb2⟩
  have ha := ae_forall_deriv_add_mul_ne_zero (x := fun t => deriv x t + b * deriv h t)
    (f := deriv y) (O := O ∩ {t | deriv y t ≠ 0})
    (fun t ht => (hd hx t ht.1).2.add ((hd hh t ht.1).2.const_mul b))
    (fun t ht => (hd hy t ht.1).2) fun t ht => ht.2
  filter_upwards [ha] with a ha t ht hne h0
  have e1 : ∀ s ∈ O, deriv (fun s => x s + b * h s + a * y s) s =
      deriv x s + b * deriv h s + a * deriv y s := fun s hs =>
    (((hd hx s hs).1.hasDerivAt.add ((hd hh s hs).1.hasDerivAt.const_mul b)).add
      ((hd hy s hs).1.hasDerivAt.const_mul a)).deriv
  rw [e1 t ht] at h0
  have e2 : deriv (fun s => x s + b * h s + a * y s) =ᶠ[𝓝 t]
      fun s => deriv x s + b * deriv h s + a * deriv y s := eventually_of_mem (hO.mem_nhds ht) e1
  rw [e2.deriv_eq]
  by_cases hy0 : deriv y t = 0
  · have hh0 : deriv h t ≠ 0 := hne.resolve_left fun h' => h' hy0
    rw [hy0, mul_zero, add_zero] at h0
    have hyy : deriv (deriv y) t = 0 := by
      by_contra hyy
      exact hb2 ⟨t, ⟨ht, hy0, hyy⟩, by field_simp; linarith⟩
    have h1 : HasDerivAt (fun s => deriv x s + b * deriv h s) _ t :=
      (hd hx t ht).2.hasDerivAt.add ((hd hh t ht).2.hasDerivAt.const_mul b)
    have h2 : HasDerivAt (fun s => deriv x s + b * deriv h s + a * deriv y s) _ t :=
      h1.add ((hd hy t ht).2.hasDerivAt.const_mul a)
    rw [h2.deriv, hyy, mul_zero, add_zero, ← h1.deriv]
    exact hb1 t ⟨ht, hh0⟩ h0
  · exact ha t ⟨ht, hy0⟩ h0

end Skein.SLnCut
