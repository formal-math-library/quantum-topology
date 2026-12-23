/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SurfaceDiagram.GraphIsotopyField
import Canon.Lemmas.Analysis.GraphField

/-!
# Pictures made of graphs in a window of a chart are isotopic

Two link diagrams on a surface which, in a window of a smooth plane chart, are unions of graphs
of smooth functions over the first coordinate, in the same relative positions over every
abscissa and with the same marks at the crossings, and which coincide outside the window, are
isotopic: the straight-line path from one system of graphs to the other is carried by a
vertical field.

## Main results

* `Skein.SurfaceDiagram.isotopic_of_graphs_crossing`: the statement for graphs which cross
  transversally, at most one pair over one abscissa.
* `Skein.SurfaceDiagram.isotopic_of_graphs`: the statement for graphs without crossings.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  [T2Space F] {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- **Two pictures made of graphs which cross transversally over the same abscissae of a window
are isotopic.**  Let `e` be smooth plane coordinates whose image contains the closed window
`|x - z₀ 0| ≤ r₁`, `|y - z₀ 1| ≤ r₂`.  In the window let `D` be the union of the graphs of the
functions `g i` and `D'` the union of the graphs of the functions `h i`, whose values over the
window lie strictly inside it, with `g i x = h i x` for `r ≤ |x - z₀ 0|`, where `r < r₁`.
Suppose that over every abscissa of the window the differences `g i x - g j x` and
`h i x - h j x` have the same sign, that two graphs of either picture which meet have different
slopes there, that over one abscissa at most one pair of graphs meets, and that at a common
point of two graphs over the abscissa `x` the diagrams `D` and `D'` mark the pairs of opposite
corners given by the same sign `δ i j x`, which may depend on the abscissa: the corners above
and below both graphs if it is positive, the corners between them if it is negative; let `D`
and `D'` coincide outside the open window.  Then `D` and `D'` are isotopic. -/
theorem isotopic_of_graphs_crossing [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e) {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {n : ℕ} {g h : Fin n → ℝ → ℝ} (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hhs : ∀ i, ContDiff ℝ ∞ (h i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂)
    (hhW : ∀ i x, |x - z₀ 0| ≤ r₁ → |h i x - z₀ 1| < r₂)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → g i x = h i x)
    (hsign : ∀ i j x, |x - z₀ 0| ≤ r₁ →
      SignType.sign (g i x - g j x) = SignType.sign (h i x - h j x))
    (htr : ∀ i j x, |x - z₀ 0| ≤ r₁ → i ≠ j → g i x = g j x →
      deriv (g i) x ≠ deriv (g j) x ∧ deriv (h i) x ≠ deriv (h j) x)
    (hone : ∀ i j i' j' x, |x - z₀ 0| ≤ r₁ → i ≠ j → i' ≠ j' → g i x = g j x →
      g i' x = g j' x → (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i))
    {D D' : SurfaceDiagram B}
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ ∃ i, e q 1 = g i (e q 0)))
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ ∃ i, e q 1 = h i (e q 0)))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q)
    {δ : Fin n → Fin n → ℝ → ℝ}
    (hm : ∀ i j x, i ≠ j → |x - z₀ 0| < r₁ → g i x = g j x →
      D.mark (e.symm !₂[x, g i x]) =
        ((fun q => 0 < δ i j x * ((e q 1 - g i (e q 0)) * (e q 1 - g j (e q 0))) : F → Prop) :
          Filter.Germ (𝓝 (e.symm !₂[x, g i x])) Prop))
    (hm' : ∀ i j x, i ≠ j → |x - z₀ 0| < r₁ → h i x = h j x →
      D'.mark (e.symm !₂[x, h i x]) =
        ((fun q => 0 < δ i j x * ((e q 1 - h i (e q 0)) * (e q 1 - h j (e q 0))) : F → Prop) :
          Filter.Germ (𝓝 (e.symm !₂[x, h i x])) Prop)) :
    D.IsotopicB D' := by
  obtain ⟨K, V, hK, hKW, hV, hVK, hVg⟩ :=
    GraphField.exists_field hgs hhs hr hgW hhW hside hsign htr hone
  have hgh : ∀ i j x, |x - z₀ 0| ≤ r₁ → (g i x = g j x ↔ h i x = h j x) := by
    intro i j x hx
    have h1 := hsign i j x hx
    constructor
    · intro h2
      rw [h2, sub_self, sign_zero] at h1
      exact sub_eq_zero.1 (sign_eq_zero_iff.1 h1.symm)
    · intro h2
      rw [h2, sub_self, sign_zero] at h1
      exact sub_eq_zero.1 (sign_eq_zero_iff.1 h1)
  exact isotopic_of_graphs_of_field hB he hW hgs hhs hgW hhW hgh hD hD' hoff hm hm' hK hKW hV hVK
    hVg

/-- **Two crossing-free pictures made of ordered graphs in a window are isotopic.**  Let `e` be
smooth plane coordinates whose image contains the closed window `|x - z₀ 0| ≤ r₁`,
`|y - z₀ 1| ≤ r₂`.  In the window let `D` be the union of the graphs of the functions `g i` and
`D'` the union of the graphs of the functions `h i`, where at every `x` of the window the values
`g i x` are strictly increasing in `i` and lie strictly inside the window, likewise the values
`h i x`, and `g i x = h i x` for `r ≤ |x - z₀ 0|`, with `r < r₁`; and let `D` and `D'` coincide
outside the open window.  Then `D` and `D'` are isotopic. -/
theorem isotopic_of_graphs [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e) {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {n : ℕ} {g h : Fin n → ℝ → ℝ} (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hhs : ∀ i, ContDiff ℝ ∞ (h i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂)
    (hhW : ∀ i x, |x - z₀ 0| ≤ r₁ → |h i x - z₀ 1| < r₂)
    (hgo : ∀ i j, i < j → ∀ x, |x - z₀ 0| ≤ r₁ → g i x < g j x)
    (hho : ∀ i j, i < j → ∀ x, |x - z₀ 0| ≤ r₁ → h i x < h j x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → g i x = h i x)
    {D D' : SurfaceDiagram B}
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ ∃ i, e q 1 = g i (e q 0)))
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ ∃ i, e q 1 = h i (e q 0)))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    D.IsotopicB D' := by
  have hgne : ∀ i j x, |x - z₀ 0| ≤ r₁ → i ≠ j → g i x ≠ g j x := by
    intro i j x hx hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (hgo i j h1 x hx).ne
    · exact (hgo j i h1 x hx).ne'
  have hhne : ∀ i j x, |x - z₀ 0| ≤ r₁ → i ≠ j → h i x ≠ h j x := by
    intro i j x hx hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (hho i j h1 x hx).ne
    · exact (hho j i h1 x hx).ne'
  refine isotopic_of_graphs_crossing hB he hW hgs hhs hgW hhW hr hside (fun i j x hx => ?_)
    (fun i j x hx hij heq => absurd heq (hgne i j x hx hij))
    (fun i j i' j' x hx hij _ heq _ => absurd heq (hgne i j x hx hij)) hD hD' hoff
    (δ := fun _ _ _ => 1) (fun i j x hij hx heq => absurd heq (hgne i j x hx.le hij))
    (fun i j x hij hx heq => absurd heq (hhne i j x hx.le hij))
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [sign_neg (sub_neg.2 (hgo i j h1 x hx)), sign_neg (sub_neg.2 (hho i j h1 x hx))]
  · rw [h1, sub_self, sub_self]
  · rw [sign_pos (sub_pos.2 (hgo j i h1 x hx)), sign_pos (sub_pos.2 (hho j i h1 x hx))]

end SurfaceDiagram

end Skein
