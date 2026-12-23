/-
Threading along vertical bands over moving plane curves in the twice-punctured disc.
-/
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Skein.TwicePuncturedDisc.Loops
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Vertical bands over moving plane curves in the twice-punctured disc

A vertically framed link in the thickened twice-punctured disc is given by closed plane curves
in the interior of the disc together with heights.  When the curves, the heights and the
half-heights of the bands move in a smooth one-parameter family, and the heights keep the bands
apart wherever two branches have the same projection, threading polynomials along the link
gives the same element of the skein module at both ends of the family.

## Main results

* `Skein.TwicePuncturedDisc.thread_verticalBand_eq_of_planeFamily`: threading along the vertical
  bands over a smooth family of systems of closed plane curves with heights.
-/

open scoped Manifold ContDiff
open Set Polynomial TopologicalSpace

namespace Skein.TwicePuncturedDisc

variable {R : Type*} [CommRing R]
  (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ))
  (A : Rˣ)

/-- **Threading along vertical bands over moving plane curves.**  Let `c i (u, ·)` be closed
plane curves of period `1`, `h i (u, ·)` heights of period `1` and `r i u` half-heights, smooth
in `u` and the parameter together.  Suppose that for every `u` in `[0, 1]` the half-heights are
positive, the curves lie in the interior of the twice-punctured disc and have nowhere vanishing
velocity, and that two parameters with the same point are parameters of one curve differing by
an integer or have heights more than `r i u + r j u` apart.  Then threading polynomials along
the vertical bands over the curves at `u = 0` and at `u = 1` gives the same element of the skein
module.  Nothing is asked of the family for `u` outside `[0, 1]`. -/
theorem thread_verticalBand_eq_of_planeFamily {n : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {c' : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {h : Fin n → ℝ × ℝ → ℝ}
    {r : Fin n → ℝ → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hcp : ∀ i u t, c i (u, t + 1) = c i (u, t)) (hhp : ∀ i u t, h i (u, t + 1) = h i (u, t))
    (hrpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, 0 < r i u)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, c i (u, t) ∈ Opens.interior twicePuncturedDisc)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, HasDerivAt (fun t => c i (u, t)) (c' i u t) t)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, c' i u t ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j t t', c i (u, t) = c j (u, t') →
      (i = j ∧ ∃ k : ℤ, t' = t + k) ∨ r i u + r j u < |h i (u, t) - h j (u, t')|)
    (P : Fin n → R[X]) :
    threadFamily o A P (fun i =>
        verticalBand (fun t => toDisc (c i (0, t))) (fun t => h i (0, t)) (r i 0)) =
      threadFamily o A P fun i =>
        verticalBand (fun t => toDisc (c i (1, t))) (fun t => h i (1, t)) (r i 1) := by
  have hχ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hcoe : ∀ i u t, (toDisc (c i (Real.smoothTransition u, t)) : EuclideanSpace ℝ (Fin 2)) =
      c i (Real.smoothTransition u, t) := fun i u t => coe_toDisc (hmem _ (hχ u) i t)
  have hcurve : ∀ i u, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞
      fun t => toDisc (c i (Real.smoothTransition u, t)) := by
    intro i u
    refine contMDiff_of_contDiff_coe ?_
    have e : (fun t => (toDisc (c i (Real.smoothTransition u, t)) : EuclideanSpace ℝ (Fin 2))) =
        fun t => c i (Real.smoothTransition u, t) := funext fun t => hcoe i u t
    rw [e]
    exact (hc i).comp (contDiff_const.prodMk contDiff_id)
  have key := thread_verticalBand_eq_of_family o A
    (γ := fun u i t => toDisc (c i (Real.smoothTransition u, t)))
    (h := fun u i t => h i (Real.smoothTransition u, t))
    (r := fun u i => r i (Real.smoothTransition u))
    (fun i => ?_) (fun i => ?_) (fun i => (hr i).comp Real.smoothTransition.contDiff)
    (fun u _ i => hrpos _ (hχ u) i)
    (fun u i t => congrArg toDisc (hcp i _ t)) (fun u i t => hhp i _ t)
    (fun u _ i t => ?_) (fun u _ i j t t' heq => ?_)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) P
  · simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using key
  · refine (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1
      (contMDiff_iff_contDiff.2 ?_)
    have e : (Subtype.val ∘ fun q : ℝ × ℝ => toDisc (c i (Real.smoothTransition q.1, q.2))) =
        fun q : ℝ × ℝ => c i (Real.smoothTransition q.1, q.2) := funext fun q => hcoe i q.1 q.2
    rw [e]
    exact (hc i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · exact (hh i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · refine mfderiv_ne_zero_of_hasDerivAt_coe ((hcurve i u).mdifferentiableAt (by simp))
      (v := c' i (Real.smoothTransition u) t) ?_ (hne _ (hχ u) i t)
    have e : (fun t => (toDisc (c i (Real.smoothTransition u, t)) : EuclideanSpace ℝ (Fin 2))) =
        fun t => c i (Real.smoothTransition u, t) := funext fun t => hcoe i u t
    rw [e]
    exact hd _ (hχ u) i t
  · have heq' : c i (Real.smoothTransition u, t) = c j (Real.smoothTransition u, t') := by
      rw [← hcoe i u t, ← hcoe j u t', heq]
    exact hsep _ (hχ u) i j t t' heq'

end Skein.TwicePuncturedDisc
