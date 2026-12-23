/-
Link diagrams on a surface: a graph picture only depends on the graphs over the window.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPicture

/-!
# Graph pictures with the same graphs

A graph picture of a link diagram in a window of a plane chart only sees the functions over the
abscissae of the window and the signs at the common points of two graphs.  Two diagrams with
graph pictures in one window which agree outside it and whose graphs agree outside a range of
abscissae agree outside the part of the window over that range; so do two whose graphs agree
and do not cross outside a smaller window, which some of the graphs may avoid.

## Main results

* `Skein.SurfaceDiagram.IsGraphPicture.congr`: a graph picture of a diagram is a graph picture
  for all functions with the same values over the window and all signs with the same values at
  the common points of two graphs.
* `Skein.SurfaceDiagram.IsGraphPicture.agreeOff_of_eqOn`: two graph pictures in one window
  whose diagrams agree outside it, whose graphs agree outside a range of abscissae, stay in a
  range of heights over it and do not cross over its two ends, agree outside the smaller
  window.
* `Skein.SurfaceDiagram.IsGraphPicture.agreeOff_of_forall_eq`: two graph pictures in one window
  whose diagrams agree outside it and whose graphs agree and do not cross outside a smaller
  window agree outside the smaller window.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-- **A graph picture only depends on the graphs over the window.**  If `D` is a graph picture
of the graphs `f i` with the signs `δ` in a window of a plane chart, the `g i` are smooth
functions with the values of the `f i` over the abscissae of the window, and the signs `δ'` have
the values of `δ` at the common points of two graphs strictly inside the window, then `D` is a
graph picture of the `g i` with the signs `δ'` in the window. -/
theorem IsGraphPicture.congr [IsManifold (𝓡∂ 2) ∞ F]
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfg : ∀ i x, |x - z₀ 0| ≤ r₁ → g i x = f i x)
    (hδ : ∀ i j, i < j → ∀ x, |x - z₀ 0| < r₁ → f i x = f j x → δ' i j x = δ i j x) :
    IsGraphPicture e z₀ r₁ r₂ g δ' D := by
  refine ⟨hg, fun i x hx => by rw [hfg i x hx]; exact hD.abs_sub_lt i x hx, ?_, ?_⟩
  · intro q hq h0 h1
    rw [hD.mem_iff q hq h0 h1]
    exact exists_congr fun i => by rw [hfg i _ h0]
  · intro i j hij x hx hgx
    have hfx : f i x = f j x := by rw [← hfg i x hx.le, ← hfg j x hx.le]; exact hgx
    have hzt : (!₂[x, f i x] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
      hW ⟨by simpa using hx.le, by simpa using (hD.abs_sub_lt i x hx.le).le⟩
    have hez : e (e.symm !₂[x, f i x]) = !₂[x, f i x] := e.right_inv hzt
    rw [hfg i x hx.le, hD.mark_eq i j hij x hx hfx, germ_eq_iff]
    filter_upwards [(e.isOpen_inter_preimage (isOpen_window z₀ r₁ r₂)).mem_nhds
      ⟨e.map_target hzt, by
        rw [mem_preimage, hez]
        exact ⟨by simpa using hx, by simpa using hD.abs_sub_lt i x hx.le⟩⟩] with p hp
    rw [hδ i j hij x hx hfx, hfg i _ hp.2.1.le, hfg j _ hp.2.1.le]

/-- **Two graph pictures which differ over a range of abscissae only.**  Let `D` and `D'` be
graph pictures of the graphs `f i` and `g i` in one window of a smooth plane chart, and suppose
that they agree outside the open window.  Suppose that over the abscissae `x` of the window
with `ρ₁ ≤ |x - w₀ 0|` the graphs agree, that over the others both systems of graphs stay at
the heights `|y - w₀ 1| < ρ₂`, that no two graphs meet over an abscissa with
`|x - w₀ 0| = ρ₁`, and that the signs agree at the common points of two graphs over the
abscissae with `ρ₁ < |x - w₀ 0|`.  Then `D` and `D'` agree outside the open window
`|x - w₀ 0| < ρ₁`, `|y - w₀ 1| < ρ₂`. -/
theorem IsGraphPicture.agreeOff_of_eqOn [IsManifold (𝓡∂ 2) ∞ F] (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hD' : IsGraphPicture e z₀ r₁ r₂ g δ' D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D') {w₀ : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ}
    (hfg : ∀ i x, |x - z₀ 0| ≤ r₁ → ρ₁ ≤ |x - w₀ 0| → f i x = g i x)
    (hf : ∀ i x, |x - z₀ 0| ≤ r₁ → |x - w₀ 0| < ρ₁ → |f i x - w₀ 1| < ρ₂)
    (hg : ∀ i x, |x - z₀ 0| ≤ r₁ → |x - w₀ 0| < ρ₁ → |g i x - w₀ 1| < ρ₂)
    (hδ : ∀ i j, i < j → ∀ x, |x - z₀ 0| < r₁ → ρ₁ < |x - w₀ 0| → f i x = f j x →
      δ' i j x = δ i j x)
    (hord : ∀ i j, i < j → ∀ x, |x - z₀ 0| < r₁ → |x - w₀ 0| = ρ₁ → f i x ≠ f j x) :
    AgreeOff e w₀ ρ₁ ρ₂ D D' := by
  intro q hq
  by_cases hqW : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
  · obtain ⟨hqs, h0, h1⟩ := hqW
    have hsub := hq hqs
    have hqe : e.symm (e q) = q := e.left_inv hqs
    have hiff : ∀ i, e q 1 = f i (e q 0) ↔ e q 1 = g i (e q 0) := by
      intro i
      by_cases hx : |e q 0 - w₀ 0| < ρ₁
      · have h2 : ¬ |e q 1 - w₀ 1| < ρ₂ := fun h => hsub ⟨hx, h⟩
        exact ⟨fun h => absurd (h ▸ hf i _ h0.le hx) h2, fun h => absurd (h ▸ hg i _ h0.le hx) h2⟩
      · rw [hfg i _ h0.le (not_lt.1 hx)]
    refine ⟨?_, ?_⟩
    · rw [hD.mem_iff q hqs h0.le h1.le, hD'.mem_iff q hqs h0.le h1.le]
      exact exists_congr hiff
    · by_cases hc : ∃ i j, i < j ∧ e q 1 = f i (e q 0) ∧ e q 1 = f j (e q 0)
      · obtain ⟨i, j, hij, hi, hj⟩ := hc
        have hfx : f i (e q 0) = f j (e q 0) := hi.symm.trans hj
        have hx : ρ₁ < |e q 0 - w₀ 0| := by
          rcases lt_trichotomy (|e q 0 - w₀ 0|) ρ₁ with h | h | h
          · exact absurd (hi ▸ hf i _ h0.le h) fun h' => hsub ⟨h, h'⟩
          · exact absurd hfx (hord i j hij _ h0 h)
          · exact h
        have hgx : g i (e q 0) = g j (e q 0) := by
          rw [← hfg i _ h0.le hx.le, ← hfg j _ h0.le hx.le, hfx]
        have hp : (!₂[e q 0, f i (e q 0)] : EuclideanSpace ℝ (Fin 2)) = e q := by
          ext k
          fin_cases k <;> simp [hi]
        have hp' : (!₂[e q 0, g i (e q 0)] : EuclideanSpace ℝ (Fin 2)) = e q := by
          rw [← hfg i _ h0.le hx.le]
          exact hp
        have m1 := hD.mark_eq i j hij (e q 0) h0 hfx
        have m2 := hD'.mark_eq i j hij (e q 0) h0 hgx
        rw [mark_congr D (by rw [hp, hqe])] at m1
        rw [mark_congr D' (by rw [hp', hqe])] at m2
        rw [m1, m2, germ_eq_iff]
        have h0c : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) |
            |z 0 - z₀ 0| < r₁ ∧ ρ₁ < |z 0 - w₀ 0|} :=
          (isOpen_lt ((h0c.sub continuous_const).abs) continuous_const).inter
            (isOpen_lt continuous_const ((h0c.sub continuous_const).abs))
        filter_upwards [(e.isOpen_inter_preimage hopen).mem_nhds ⟨hqs, h0, hx⟩] with p hp
        rw [hδ i j hij _ h0 hx hfx, hfg i _ hp.2.1.le hp.2.2.le, hfg j _ hp.2.1.le hp.2.2.le]
      · have hc' : ∀ i j, i < j → ¬ (e q 1 = f i (e q 0) ∧ e q 1 = f j (e q 0)) :=
          fun i j hij h => hc ⟨i, j, hij, h.1, h.2⟩
        have hc'' : ∀ i j, i < j → ¬ (e q 1 = g i (e q 0) ∧ e q 1 = g j (e q 0)) :=
          fun i j hij h => hc ⟨i, j, hij, (hiff i).2 h.1, (hiff j).2 h.2⟩
        have m1 := hD.mark_eq_false he hW h0 h1 hc'
        have m2 := hD'.mark_eq_false he hW h0 h1 hc''
        rw [mark_congr D hqe] at m1
        rw [mark_congr D' hqe] at m2
        exact m1.trans m2.symm
  · exact hoff q fun h1 h2 => hqW ⟨h1, h2⟩

/-- **Two graph pictures which differ in a smaller window only.**  Let `D` and `D'` be graph
pictures of the graphs `f i` and `g i` in one window of a smooth plane chart which agree
outside the open window.  Suppose that `f i x = g i x` unless both points `(x, f i x)` and
`(x, g i x)` lie in a smaller open window, and that all common points of two graphs, of either
picture, lie in the smaller open window.  Then `D` and `D'` agree outside the smaller open
window.  Unlike in `IsGraphPicture.agreeOff_of_eqOn`, a graph may pass above or below the
smaller window. -/
theorem IsGraphPicture.agreeOff_of_forall_eq [IsManifold (𝓡∂ 2) ∞ F] (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hD' : IsGraphPicture e z₀ r₁ r₂ g δ' D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D') {w₀ : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ}
    (hfg : ∀ i x, |x - z₀ 0| ≤ r₁ → ¬ (|x - w₀ 0| < ρ₁ ∧ |f i x - w₀ 1| < ρ₂) → f i x = g i x)
    (hgf : ∀ i x, |x - z₀ 0| ≤ r₁ → ¬ (|x - w₀ 0| < ρ₁ ∧ |g i x - w₀ 1| < ρ₂) → f i x = g i x)
    (hf : ∀ i j, i < j → ∀ x, |x - z₀ 0| < r₁ → f i x = f j x →
      |x - w₀ 0| < ρ₁ ∧ |f i x - w₀ 1| < ρ₂)
    (hg : ∀ i j, i < j → ∀ x, |x - z₀ 0| < r₁ → g i x = g j x →
      |x - w₀ 0| < ρ₁ ∧ |g i x - w₀ 1| < ρ₂) :
    AgreeOff e w₀ ρ₁ ρ₂ D D' := by
  intro q hq
  by_cases hqW : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
  · obtain ⟨hqs, h0, h1⟩ := hqW
    have hsub := hq hqs
    have hqe : e.symm (e q) = q := e.left_inv hqs
    have hiff : ∀ i, e q 1 = f i (e q 0) ↔ e q 1 = g i (e q 0) := by
      intro i
      constructor
      · intro h
        rw [← hfg i _ h0.le (by rwa [← h])]
        exact h
      · intro h
        rw [hgf i _ h0.le (by rwa [← h])]
        exact h
    have hc : ∀ i j, i < j → ¬ (e q 1 = f i (e q 0) ∧ e q 1 = f j (e q 0)) := by
      rintro i j hij ⟨hi, hj⟩
      have := hf i j hij _ h0 (hi.symm.trans hj)
      rw [← hi] at this
      exact hsub this
    have hc' : ∀ i j, i < j → ¬ (e q 1 = g i (e q 0) ∧ e q 1 = g j (e q 0)) := by
      rintro i j hij ⟨hi, hj⟩
      have := hg i j hij _ h0 (hi.symm.trans hj)
      rw [← hi] at this
      exact hsub this
    refine ⟨?_, ?_⟩
    · rw [hD.mem_iff q hqs h0.le h1.le, hD'.mem_iff q hqs h0.le h1.le]
      exact exists_congr hiff
    · have m1 := hD.mark_eq_false he hW h0 h1 hc
      have m2 := hD'.mark_eq_false he hW h0 h1 hc'
      rw [mark_congr D hqe] at m1
      rw [mark_congr D' hqe] at m2
      exact m1.trans m2.symm
  · exact hoff q fun h1 h2 => hqW ⟨h1, h2⟩

end SurfaceDiagram

end Skein
