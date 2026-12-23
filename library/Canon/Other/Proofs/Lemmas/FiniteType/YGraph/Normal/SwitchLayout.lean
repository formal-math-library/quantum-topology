import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Layouts of pairs of crossings to be switched

A layout is a link with pairs of crossings on arcs that rise in the plane of projection, different
pairs at different ordinates, and for every set of pairs heights over the same shadow under which
exactly the pairs outside the set change their higher strand. The shadow need not be in general
position: away from the arcs that are lifted nothing is asked of it.

## Main definitions

* `Canon.Link.SwitchLayout`: the layouts.
* `Canon.Link.SwitchLayout.raised`: the curves with the heights of a set of pairs.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Link

/-- `d` pairs of crossings of the shadow of `L` on rising arcs, with heights for each set of
pairs that switch exactly the pairs outside the set. -/
structure SwitchLayout (L : Link) (d : ℕ) where
  /-- The component of the higher arc. -/
  upper : Fin d → Fin L.numComponents
  /-- The component of the lower arc. -/
  lower : Fin d → Fin L.numComponents
  /-- The ends of the higher arc, where it meets the crossings. -/
  upperTime : Fin d → Bool → ℝ
  /-- The ends of the lower arc, where it meets the crossings. -/
  lowerTime : Fin d → Bool → ℝ
  /-- The heights for a set of pairs. -/
  height : Finset (Fin d) → Fin L.numComponents → ℝ → ℝ
  ne : ∀ i, upper i ≠ lower i
  upper_lt : ∀ i, upperTime i false < upperTime i true
  upper_lt_add_one : ∀ i, upperTime i true < upperTime i false + 1
  lower_lt : ∀ i, lowerTime i false < lowerTime i true
  lower_lt_add_one : ∀ i, lowerTime i true < lowerTime i false + 1
  shadow_eq : ∀ i b, L.shadow (upper i) (upperTime i b) = L.shadow (lower i) (lowerTime i b)
  higher : ∀ i b, L.curve (lower i) (lowerTime i b) 2 < L.curve (upper i) (upperTime i b) 2
  cross_mul_cross_neg : ∀ i,
    planeCross (deriv (L.shadow (upper i)) (upperTime i false))
        (deriv (L.shadow (lower i)) (lowerTime i false)) *
      planeCross (deriv (L.shadow (upper i)) (upperTime i true))
        (deriv (L.shadow (lower i)) (lowerTime i true)) < 0
  rise_upper : ∀ i, ∀ t ∈ Icc (upperTime i false) (upperTime i true),
    0 < (deriv (L.shadow (upper i)) t).2
  rise_lower : ∀ i, ∀ t ∈ Icc (lowerTime i false) (lowerTime i true),
    0 < (deriv (L.shadow (lower i)) t).2
  /-- Different pairs are at different ordinates. -/
  ordinate_ne : ∀ i j, i ≠ j →
    ∀ P ∈ L.shadow (upper i) '' Icc (upperTime i false) (upperTime i true) ∪
      L.shadow (lower i) '' Icc (lowerTime i false) (lowerTime i true),
    ∀ Q ∈ L.shadow (upper j) '' Icc (upperTime j false) (upperTime j true) ∪
      L.shadow (lower j) '' Icc (lowerTime j false) (lowerTime j true), P.2 ≠ Q.2
  contDiff_height : ∀ S c, ContDiff ℝ ∞ (height S c)
  periodic_height : ∀ S c, Function.Periodic (height S c) 1
  /-- Heights change only where the shadow is immersed. -/
  height_eq_or_immersed : ∀ S c t,
    (∀ᶠ u in 𝓝 t, height S c u = L.curve c u 2) ∨ deriv (L.shadow c) t ≠ 0
  /-- The heights separate the double points of the shadow. -/
  height_ne : ∀ S (p q : Fin L.numComponents × ℝ), L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    height S p.1 p.2 = height S q.1 q.2 → p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k
  switched : ∀ S i, i ∉ S → ∀ b,
    height S (upper i) (upperTime i b) < height S (lower i) (lowerTime i b)
  /-- Only the crossings of the pairs outside the set are switched. -/
  flipped : ∀ S (p q : Fin L.numComponents × ℝ), L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    L.curve p.1 p.2 2 < L.curve q.1 q.2 2 → height S q.1 q.2 < height S p.1 p.2 →
    ∃ i ∉ S, ∃ b, (p.1 = lower i ∧ ∃ k : ℤ, p.2 = lowerTime i b + k) ∧
      q.1 = upper i ∧ ∃ k : ℤ, q.2 = upperTime i b + k

/-- The components of a layout with the heights of a set of pairs. -/
def SwitchLayout.raised {L : Link} {d : ℕ} (P : L.SwitchLayout d) (S : Finset (Fin d))
    (c : Fin L.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[L.curve c t 0, L.curve c t 1, P.height S c t]

end Canon.Link

end
