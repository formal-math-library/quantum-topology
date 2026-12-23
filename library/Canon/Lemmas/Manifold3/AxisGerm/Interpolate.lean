import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A germ at a point of a line made periodic

Let `g` be a homeomorphism near a segment of the axis of `ℂ × ℝ` that fixes the axis. Near `0` it
agrees with one that commutes with the unit translation.

Route: with `b` a homeomorphism of the line that is the identity below and the unit translation `τ`
above, `τ⁻¹ g τ b⁻¹ g⁻¹ b g` is `τ⁻¹ g τ` below and `g` above.

## Main results

* `Manifold3.AxisGerm.exists_periodic`
-/

noncomputable section

open Set Topology Filter

namespace Manifold3.AxisGerm

/-- The line pulled apart: the identity below `-3/8`, the unit translation above `-1/8`. -/
def pull : ℝ ≃ₜ ℝ where
  toFun t := max t (min (t + 1) (5 * t + 3 / 2))
  invFun s := min s (max (s - 1) ((s - 3 / 2) / 5))
  left_inv t := by
    dsimp only
    rcases le_total t (-(3 / 8)) with h | h
    · rw [max_eq_left (min_le_of_right_le (by linarith)), min_eq_left]
      exact le_max_of_le_right (by linarith)
    rcases le_total t (-(1 / 8)) with h' | h'
    · have e : max t (min (t + 1) (5 * t + 3 / 2)) = 5 * t + 3 / 2 := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [e, max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · have e : max t (min (t + 1) (5 * t + 3 / 2)) = t + 1 := by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [e, max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
  right_inv s := by
    dsimp only
    rcases le_total s (-(3 / 8)) with h | h
    · rw [min_eq_left (le_max_of_le_right (by linarith)), max_eq_left]
      exact min_le_of_right_le (by linarith)
    rcases le_total s (7 / 8) with h' | h'
    · have e : min s (max (s - 1) ((s - 3 / 2) / 5)) = (s - 3 / 2) / 5 := by
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      rw [e, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have e : min s (max (s - 1) ((s - 3 / 2) / 5)) = s - 1 := by
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [e, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem pull_of_le {t : ℝ} (h : t ≤ -(3 / 8)) : pull t = t :=
  max_eq_left (min_le_of_right_le (by linarith))

theorem pull_of_ge {t : ℝ} (h : -(1 / 8) ≤ t) : pull t = t + 1 :=
  (congrArg (max t) (min_eq_left (by linarith))).trans (max_eq_right (by linarith))

theorem pull_mem {t : ℝ} : pull t ∈ Icc t (t + 1) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- A germ along a segment of the axis that fixes the axis agrees near `0` with one that commutes
with the unit translation. -/
theorem exists_periodic (g : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (hg : ∀ t ∈ Icc (-1 : ℝ) 2, ((0 : ℂ), t) ∈ g.source ∧ g (0, t) = (0, t)) :
    ∃ G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      (∀ t ∈ Ioc (-(1 / 2) : ℝ) (1 / 2), ((0 : ℂ), t) ∈ G.source ∧ G (0, t) = (0, t)) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (1 / 2 : ℝ)), G (p.1, p.2 - 1) = ((G p).1, (G p).2 - 1)) ∧
      ∀ᶠ p in 𝓝 0, G p = g p := by
  let T : ℂ × ℝ ≃ₜ ℂ × ℝ := Homeomorph.addRight (0, 1)
  let B : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr pull
  let G := (g.trans B.toOpenPartialHomeomorph).trans (g.symm.trans
    (B.symm.toOpenPartialHomeomorph.trans (T.toOpenPartialHomeomorph.trans
      (g.trans T.symm.toOpenPartialHomeomorph))))
  have hG : ∀ p, G p = T.symm (g (T (B.symm (g.symm (B (g p)))))) := fun p => rfl
  have hT : ∀ p, T.symm p = (p.1, p.2 - 1) := fun p =>
    T.symm_apply_eq.2 (Prod.ext (by simp [T]) (by simp [T]))
  have hT' : ∀ t : ℝ, T (0, t) = (0, t + 1) := fun t => Prod.ext (by simp [T]) (by simp [T])
  have hB : ∀ p, B p = (p.1, pull p.2) := fun p => rfl
  have hBs : ∀ t : ℝ, B.symm (0, pull t) = (0, t) := fun t => B.symm_apply_eq.2 rfl
  have hgt : ∀ t ∈ Icc (-1 : ℝ) 2, ((0 : ℂ), t) ∈ g.target ∧ g.symm (0, t) = (0, t) :=
    fun t ht => by
      have h := g.map_source (hg t ht).1
      have h' := g.left_inv (hg t ht).1
      rw [(hg t ht).2] at h h'
      exact ⟨h, h'⟩
  -- above the step
  have hup : ∀ t ∈ Ioc (-(1 / 8)) (1 / 2), ∀ᶠ p in 𝓝 ((0 : ℂ), t), G p = g p := fun t ht => by
    have h1 := hg t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hgt (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc : ContinuousAt g (0, t) := g.continuousAt h1.1
    have hc' : ContinuousAt (fun p => T (g p)) (0, t) := T.continuous.continuousAt.comp hc
    have e : T (g (0, t)) = (0, t + 1) := by rw [h1.2, hT']
    have hc'' : ContinuousAt (fun p => g.symm (T (g p))) (0, t) :=
      ContinuousAt.comp (g := g.symm) (by rw [e]; exact g.symm.continuousAt h2.1) hc'
    filter_upwards [hc.snd.eventually (Ioi_mem_nhds (a := -(1 / 8)) (by simpa [h1.2] using ht.1)),
      hc'.preimage_mem_nhds (g.open_target.mem_nhds (by rw [e]; exact h2.1)),
      hc''.snd.eventually (Ioi_mem_nhds (a := 7 / 8) (by
        simp only [e, h2.2]
        linarith [ht.1]))] with p hp1 hp2 hp3
    have e1 : B (g p) = T (g p) :=
      Prod.ext (by simp [T, hB]) (by simp [T, hB, pull_of_ge (le_of_lt hp1)])
    have e2 : B.symm (g.symm (T (g p))) = T.symm (g.symm (T (g p))) := by
      rw [B.symm_apply_eq, hT, hB]
      refine Prod.ext rfl ?_
      rw [pull_of_ge (by linarith [show (7 / 8 : ℝ) < _ from hp3]), sub_add_cancel]
    rw [hG, e1, e2, T.apply_symm_apply, g.right_inv hp2, T.symm_apply_apply]
  -- below the step
  have hlow : ∀ᶠ p in 𝓝 ((0 : ℂ), (-(1 / 2) : ℝ)), G p = T.symm (g (T p)) := by
    have h1 := hg (-(1 / 2)) (by norm_num)
    have hc : ContinuousAt g (0, -(1 / 2)) := g.continuousAt h1.1
    filter_upwards [g.open_source.mem_nhds h1.1,
      hc.snd.eventually (Iio_mem_nhds (a := -(3 / 8)) (by simp only [h1.2]; norm_num)),
      continuousAt_snd.eventually (Iio_mem_nhds (a := -(3 / 8)) (by norm_num))] with p hp hp1 hp2
    have e1 : B (g p) = g p := Prod.ext rfl (pull_of_le (le_of_lt hp1))
    have e2 : B.symm p = p := B.symm_apply_eq.2 (Prod.ext rfl (pull_of_le (le_of_lt hp2)).symm)
    rw [hG, e1, g.left_inv hp, e2]
  refine ⟨G, fun t ht => ?_, ?_, hup 0 (by norm_num)⟩
  · have h1 := hg t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hgt (pull t) ⟨by linarith [ht.1, (pull_mem (t := t)).1],
      by linarith [ht.2, (pull_mem (t := t)).2]⟩
    have h3 := hg (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, by rw [hG, h1.2, hB, h2.2, hBs, hT', h3.2, ← hT', T.symm_apply_apply]⟩
    refine ⟨⟨h1.1, trivial⟩, ?_, trivial, trivial, ?_, trivial⟩
    · show B (g (0, t)) ∈ g.target
      rw [h1.2, hB]
      exact h2.1
    · show T (B.symm (g.symm (B (g (0, t))))) ∈ g.source
      rw [h1.2, hB, h2.2, hBs, hT']
      exact h3.1
  · have hc : Tendsto T.symm (𝓝 ((0 : ℂ), (1 / 2 : ℝ))) (𝓝 (0, -(1 / 2))) := by
      convert T.symm.continuous.tendsto ((0 : ℂ), (1 / 2 : ℝ)) using 2
      rw [hT]
      norm_num
    filter_upwards [hc.eventually hlow, hup (1 / 2) (by norm_num)] with p hp hp'
    rw [← hT, hp, T.apply_symm_apply, hp', hT]

end Manifold3.AxisGerm

end
