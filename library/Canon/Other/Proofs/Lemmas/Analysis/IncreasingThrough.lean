import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Interpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Fin.Basic

/-!
# A smooth increasing function through given points

Finitely many points of the plane with increasing coordinates lie on the graph of a smooth
function of the line with positive derivative: two functions are joined at a time, and the result
is continued by the next one, which agrees with it near the common point.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- Finitely many points with increasing coordinates lie on the graph of a smooth function with
positive derivative. -/
theorem exists_increasing_through (n : ℕ) (t p : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hp : StrictMono p) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ ∀ i, f (t i) = p i := by
  induction n with
  | zero =>
    refine ⟨fun x => x - t 0 + p 0, (contDiff_id.sub contDiff_const).add contDiff_const,
      fun x => ?_, fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; simp⟩
    rw [((((hasDerivAt_id' x).sub_const (t 0)).add_const (p 0)) :
      HasDerivAt (fun x => x - t 0 + p 0) 1 x).deriv]
    exact one_pos
  | succ n ih =>
    obtain ⟨f, hf, hf', hfp⟩ := ih (fun i => t i.castSucc) (fun i => p i.castSucc)
      (ht.comp Fin.strictMono_castSucc) (hp.comp Fin.strictMono_castSucc)
    set a := t (Fin.last n).castSucc
    set b := t (Fin.last (n + 1))
    have hab : a < b := ht (Fin.castSucc_lt_last _)
    let g : ℝ → ℝ := fun x => x - b + p (Fin.last (n + 1))
    have hg' : ∀ x, 0 < deriv g x := fun x => by
      rw [((((hasDerivAt_id' x).sub_const b).add_const _) : HasDerivAt g 1 x).deriv]
      exact one_pos
    obtain ⟨τ, hτ, hτ', e, he, hτa, hτb⟩ := Skein.Plumbing.exists_increasing_interpolation hab hf
      (g := g) ((contDiff_id.sub contDiff_const).add contDiff_const) hf' hg'
      (by simp only [g, sub_self, zero_add, a, hfp]; exact hp (Fin.castSucc_lt_last _))
    let h : ℝ → ℝ := fun x => if x ≤ a then f x else τ x
    have hleft : ∀ x < a + e, h =ᶠ[𝓝 x] f := fun x hx => by
      filter_upwards [eventually_lt_nhds hx] with y hy
      rcases le_or_gt y a with hy' | hy'
      · simp [h, hy']
      · simp only [h, if_neg (not_le.2 hy')]
        exact hτa y (by rw [abs_le]; constructor <;> linarith)
    have hright : ∀ x, a < x → h =ᶠ[𝓝 x] τ := fun x hx => by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [h, not_le.2 hy]
    refine ⟨h, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun i => ?_⟩
    · rcases le_or_gt x a with hx | hx
      · exact hf.contDiffAt.congr_of_eventuallyEq (hleft x (by linarith))
      · exact hτ.contDiffAt.congr_of_eventuallyEq (hright x hx)
    · rcases le_or_gt x a with hx | hx
      · rw [(hleft x (by linarith)).deriv_eq]; exact hf' x
      · rw [(hright x hx).deriv_eq]; exact hτ' x
    · induction i using Fin.lastCases with
      | cast i =>
        have : t i.castSucc ≤ a := ht.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
        simp only [h, if_pos this]
        exact hfp i
      | last =>
        simp only [h, b, if_neg (not_le.2 hab)]
        rw [hτb b (by simp [he.le])]
        simp [g, b]

end Canon
