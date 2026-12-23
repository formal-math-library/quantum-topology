import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Smoothness of continuous solutions

A continuous solution of an equation with smooth sides and non-vanishing derivative in the unknown
is smooth, also up to the ends of the intervals of definition.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon

/-- A continuous solution `u` of `b (u t) = a t` is smooth where the derivative of the smooth
function `b` does not vanish. -/
lemma contDiffOn_of_comp_eq {a b u : ℝ → ℝ} {J K : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hK : UniqueDiffOn ℝ K) (ha : ContDiffOn ℝ ∞ a J) (hb : ContDiffOn ℝ ∞ b K)
    (hu : ContinuousOn u J) (hm : MapsTo u J K) (he : ∀ t ∈ J, b (u t) = a t)
    (hne : ∀ w ∈ K, derivWithin b K w ≠ 0) : ContDiffOn ℝ ∞ u J := by
  have hd : ∀ t ∈ J, HasDerivWithinAt u ((derivWithin b K (u t))⁻¹ * derivWithin a J t) J t := by
    intro t ht
    have hb' := ((hb.differentiableOn (by simp)) (u t) (hm ht)).hasDerivWithinAt
    have ha' := ((ha.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have h := hb'.hasFDerivWithinAt.of_comp_of_leftInverse
      (f'symm := (derivWithin b K (u t))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu t ht)
        (eventually_nhdsWithin_of_forall fun s hs => hm hs))
      ha'.hasFDerivWithinAt (eventually_nhdsWithin_of_forall he)
      (fun x => by have := hne _ (hm ht); simp; field_simp) ht
    simpa [HasDerivWithinAt, mul_comm] using h.hasDerivWithinAt
  have hb' : ContDiffOn ℝ ∞ (derivWithin b K) K := ((contDiffOn_infty_iff_derivWithin hK).1 hb).2
  have ha' : ContDiffOn ℝ ∞ (derivWithin a J) J := ((contDiffOn_infty_iff_derivWithin hJ).1 ha).2
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 hu
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_derivWithin hJ]
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, ?_⟩
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    refine ContDiffOn.congr (((hb'.of_le hn).comp ih hm).inv (fun t ht => hne _ (hm ht)) |>.mul
      (ha'.of_le hn)) fun t ht => (hd t ht).derivWithin (hJ t ht)

end Canon
