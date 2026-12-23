/-
Threading along a vertically framed knot over a moving plane curve in the twice-punctured disc.
-/
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Threading along a moving plane curve

A regular homotopy of closed plane curves in the interior of the twice-punctured disc, with
heights that keep the branches apart at every multiple point, does not change the threading of a
polynomial along the vertically framed knot over the curve.  The curve and its heights need to be
defined and smooth for all values of the parameter of the homotopy, but the conditions are only
asked on `[0, 1]`.

## Main results

* `Skein.TwicePuncturedDisc.thread_verticalKnot_eq_of_path`: threading along the vertically
  framed knots over the two ends of a regular homotopy of plane curves with heights.
-/

open scoped Manifold ContDiff
open Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a vertically framed knot over a moving plane curve.**  Let `c (u, ·)` be
closed plane curves of period `1` with heights `h (u, ·)`, depending smoothly on `u` and the
parameter together.  Suppose that for every `u ∈ [0, 1]` the curve lies in the interior of the
twice-punctured disc and has nowhere vanishing velocity, and that two parameters with the same
point of the curve differ by an integer or have heights more than `1 / 2` apart.  Then threading
a polynomial along the vertically framed knot over the curve at `u = 0` or at `u = 1` gives the
same element of the skein module. -/
theorem thread_verticalKnot_eq_of_path {c c' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {h : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h)
    (hcp : ∀ u t, c (u, t + 1) = c (u, t)) (hhp : ∀ u t, h (u, t + 1) = h (u, t))
    (hd : ∀ u t, HasDerivAt (fun t => c (u, t)) (c' (u, t)) t)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, c (u, t) ∈ Opens.interior twicePuncturedDisc)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, c' (u, t) ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', c (u, t) = c (u, t') →
      (∃ k : ℤ, t' = t + k) ∨ 1 / 2 < |h (u, t) - h (u, t')|) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc (c (0, t))) (fun t => h (0, t)) (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand (fun t => toDisc (c (1, t))) (fun t => h (1, t)) (1 / 4) := by
  -- clamp the parameter of the homotopy to `[0, 1]`
  set S : ℝ → ℝ := Real.smoothTransition with hS
  have hS01 : ∀ u, S u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hSsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hmem' : ∀ q : ℝ × ℝ, c (S q.1, q.2) ∈ Opens.interior twicePuncturedDisc := fun q =>
    hmem _ (hS01 q.1) q.2
  have e : (Subtype.val ∘ fun q : ℝ × ℝ => toDisc (c (S q.1, q.2))) = fun q => c (S q.1, q.2) :=
    funext fun q => coe_toDisc (hmem' q)
  have hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun q : ℝ × ℝ => toDisc (c (S q.1, q.2)) :=
    (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1
      (contMDiff_iff_contDiff.2 (by
        rw [e]
        exact hc.comp hSsm))
  have hsm : ∀ u, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun t => toDisc (c (S u, t)) := fun u =>
    hγ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (u, t))
  have key := thread_verticalBand_eq_of_family (thickenedOrientation orientation) A (n := 1)
    (γ := fun u _ t => toDisc (c (S u, t))) (h := fun u _ t => h (S u, t))
    (r := fun _ _ => 1 / 4) (fun _ => hγ) (fun _ => hh.comp hSsm) (fun _ => contDiff_const)
    (fun _ _ _ => by norm_num) (fun u _ t => congrArg toDisc (hcp (S u) t))
    (fun u _ t => hhp (S u) t)
    (fun u _ _ t => mfderiv_ne_zero_of_hasDerivAt_coe ((hsm u).mdifferentiableAt (by simp))
      (by
        have : (fun t => (toDisc (c (S u, t)) : EuclideanSpace ℝ (Fin 2))) =
            fun t => c (S u, t) := funext fun t => coe_toDisc (hmem' (u, t))
        rw [this]
        exact hd (S u) t) (hne _ (hS01 u) t))
    (fun u _ i j t t' heq => by
      rcases hsep _ (hS01 u) t t' (toDisc_injOn (hmem' (u, t)) (hmem' (u, t')) heq) with hk | hlt
      · exact Or.inl ⟨Subsingleton.elim i j, hk⟩
      · exact Or.inr (by linarith))
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) fun _ => p
  have h0 : S 0 = 0 := Real.smoothTransition.zero
  have h1 : S 1 = 1 := Real.smoothTransition.one
  simp only [h0, h1] at key
  exact key

end Skein.TwicePuncturedDisc
