/-
The Reidemeister moves in a window of a chart as local relations between closed link diagrams.
-/
import Canon.Lemmas.SurfaceDiagram.LocalEq
import Canon.Lemmas.SurfaceDiagram.Bigon
import Canon.Lemmas.SurfaceDiagram.GraphBigon
import Canon.Lemmas.SurfaceDiagram.TripleGraphs

/-!
# The Reidemeister moves as local relations

The three Reidemeister moves between link diagrams on a marked surface are stated in
`Skein.LoopSkein.mk_eq_of_kink`, `Skein.LoopSkein.mk_eq_of_graphs_of_over` and
`Skein.LoopSkein.mk_eq_of_isTripleCrossing` with hypotheses which only concern a window of a
chart and the agreement of the two diagrams outside this window.  So between closed diagrams
they are local relations in the sense of `Skein.SurfaceDiagram.LocalEq`, in every set which
contains the domain of the chart: they hold as well between diagrams with ends on the boundary
which look like the two closed diagrams over this set.

## Main results

* `Skein.SurfaceDiagram.LocalEq.of_kink`: the first move.
* `Skein.SurfaceDiagram.LocalEq.of_graphs_of_over`: the second move.
* `Skein.SurfaceDiagram.LocalEq.of_isTripleCrossing`: the third move.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B B' : Set F}

variable {T : Set F → Prop} {R : Type*} [CommRing R] {A : Rˣ}

/-- A diagram which agrees over the domain of a chart with a graph picture in a window of the
chart is a graph picture of the same graphs. -/
theorem IsGraphPicture.of_agreeOn {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ} {f : Fin n → ℝ → ℝ}
    {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B} {E : SurfaceDiagram B'}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (h : D.AgreeOn e.source E) :
    IsGraphPicture e z₀ r₁ r₂ f δ E where
  contDiff := hD.contDiff
  abs_sub_lt := hD.abs_sub_lt
  mem_iff q hq h1 h2 := (h q hq).1.symm.trans (hD.mem_iff q hq h1 h2)
  mark_eq i j hij x hx hfx := by
    have hmem : e.symm !₂[x, f i x] ∈ e.source :=
      e.map_target (hW ⟨by simpa using hx.le, by simpa using (hD.abs_sub_lt i x hx.le).le⟩)
    rw [← (h _ hmem).2]
    exact hD.mark_eq i j hij x hx hfx

/-- **The kink is a local relation.**  In the situation of `Skein.LoopSkein.mk_eq_of_kink`, for
closed diagrams `K` and `D` and smooth plane coordinates whose image contains the closed window
`-7 ≤ x ≤ 23`, `|y| ≤ 34` and whose domain lies in `Ω`: the diagram `K` with the kink is locally
equal in `Ω` to the diagram `D` without it, up to the factor `-A³` if the marked corners at the
crossing contain the vertical direction (`δ = 1`) and `-A⁻³` if they contain the horizontal
direction (`δ = -1`). -/
theorem LocalEq.of_kink [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : {z : EuclideanSpace ℝ (Fin 2) | -7 ≤ z 0 ∧ z 0 ≤ 23 ∧ |z 1| ≤ 34} ⊆ e.target)
    {Ω : Set F} (hΩ : e.source ⊆ Ω) {D K : SurfaceDiagram (∅ : Set F)}
    (hK : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ K.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = |bigonGap (e q 0)|)))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm : K.mark (e.symm !₂[6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop))
    (hD : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ D.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = roundedAbs (bigonGap (e q 0)))))
    (hoff : ∀ q, (q ∈ e.source → e q ∉ bigonKinkWindow) →
      (q ∈ D.carrier ↔ q ∈ K.carrier) ∧ D.mark q = K.mark q) :
    LocalEq T R A B Ω (if δ = 1 then 1 else -1) K D := by
  have hWW : bigonKinkWindow ⊆
      {z : EuclideanSpace ℝ (Fin 2) | -7 ≤ z 0 ∧ z 0 ≤ 23 ∧ |z 1| ≤ 34} :=
    fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  refine LocalEq.of_window (isCompact_plane_box (-7) 23 34) hWW hW hΩ
    (fun q hq => ⟨(hoff q hq).1.symm, (hoff q hq).2.symm⟩) fun E E' hE hE' hoffE => ?_
  have h6 : e.symm !₂[6, 0] ∈ e.source :=
    e.map_target (hW ⟨by simp; norm_num, by simp; norm_num, by simp⟩)
  have hmain := LoopSkein.mk_eq_of_kink (T := T) R A hB hT he (hWW.trans hW) (K := E) (D := E')
    (fun q hq hqW => (hE q hq).1.symm.trans (hK q hq hqW)) hδ
    (by rw [← (hE _ h6).2]; exact hm)
    (fun q hq hqW => (hE' q hq).1.symm.trans (hD q hq hqW))
    (fun q hq => ⟨(hoffE q hq).1.symm, (hoffE q hq).2.symm⟩)
  rw [hmain]
  congr 1
  by_cases h1 : δ = 1
  · simp [h1]
  · simp [h1]

/-- **The second Reidemeister move is a local relation.**  In the situation of
`Skein.LoopSkein.mk_eq_of_graphs_of_over`, for closed diagrams `D'`, with the two crossings, and
`D`, without them, and a smooth chart whose domain lies in `Ω`: the two diagrams are locally
equal in `Ω`, with factor `1`. -/
theorem LocalEq.of_graphs_of_over [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {Ω : Set F} (hΩ : e.source ⊆ Ω)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hfW : ∀ x, |x - z₀ 0| ≤ r₁ → |f₁ x - z₀ 1| < r₂ ∧ |f₂ x - z₀ 1| < r₂)
    (hgW : ∀ x, |x - z₀ 0| ≤ r₁ → |g₁ x - z₀ 1| < r₂ ∧ |g₂ x - z₀ 1| < r₂)
    {D D' : SurfaceDiagram (∅ : Set F)}
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0)))
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ e q 1 = g₁ (e q 0) ∨ e q 1 = g₂ (e q 0)))
    {x₁ x₂ : ℝ} (hx₁ : z₀ 0 - r₁ < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < z₀ 0 + r₁)
    (hzero : ∀ x, |x - z₀ 0| ≤ r₁ → (f₁ x = f₂ x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv f₁ x₁ ≠ deriv f₂ x₁) (hd₂ : deriv f₁ x₂ ≠ deriv f₂ x₂)
    (hg : ∀ x, |x - z₀ 0| ≤ r₁ → g₁ x ≠ g₂ x)
    {r : ℝ} (hr : r < r₁)
    (hside : ∀ x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f₁ x = g₁ x ∧ f₂ x = g₂ x)
    {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1)
    (hm₁ : D'.mark (e.symm !₂[x₁, f₁ x₁]) =
      ((fun q => 0 < ζ * (deriv f₁ x₁ - deriv f₂ x₁) *
        ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₁, f₁ x₁])) Prop))
    (hm₂ : D'.mark (e.symm !₂[x₂, f₁ x₂]) =
      ((fun q => 0 < ζ * (deriv f₁ x₂ - deriv f₂ x₂) *
        ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[x₂, f₁ x₂])) Prop))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    LocalEq T R A B Ω 0 D' D := by
  have hWW : {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂} ⊆
      {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} := fun z hz => ⟨hz.1.le, hz.2.le⟩
  refine LocalEq.of_window (isCompact_closedWindow z₀ r₁ r₂) hWW hW hΩ
    (fun q hq => ⟨(hoff q hq).1.symm, (hoff q hq).2.symm⟩) fun E' E hE' hE hoffE => ?_
  have hmem : ∀ x, |x - z₀ 0| ≤ r₁ → e.symm !₂[x, f₁ x] ∈ e.source := fun x hx =>
    e.map_target (hW ⟨by simpa using hx, by simpa using (hfW x hx).1.le⟩)
  have hx₁W : |x₁ - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₂W : |x₂ - z₀ 0| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith⟩
  rw [zpow_zero, Units.val_one, one_smul]
  exact LoopSkein.mk_eq_of_graphs_of_over R A hB hT he hW hf₁ hf₂ hg₁ hg₂ hfW hgW
    (fun q hq h1 h2 => (hE' q hq).1.symm.trans (hD' q hq h1 h2))
    (fun q hq h1 h2 => (hE q hq).1.symm.trans (hD q hq h1 h2)) hx₁ hx hx₂ hzero hd₁ hd₂ hg hr
    hside hζ (by rw [← (hE' _ (hmem x₁ hx₁W)).2]; exact hm₁)
    (by rw [← (hE' _ (hmem x₂ hx₂W)).2]; exact hm₂)
    (fun q hq => ⟨(hoffE q hq).1.symm, (hoffE q hq).2.symm⟩)

/-- **The third Reidemeister move is a local relation.**  In the situation of
`Skein.LoopSkein.mk_eq_of_isTripleCrossing`, for closed diagrams `D` and `D'` and a smooth chart
whose domain lies in `Ω`: the two diagrams are locally equal in `Ω`, with factor `1`. -/
theorem LocalEq.of_isTripleCrossing [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ r : ℝ} (hr : r < r₁)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {Ω : Set F} (hΩ : e.source ⊆ Ω)
    {f g : Fin 3 → ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ} {D D' : SurfaceDiagram (∅ : Set F)}
    (hD : IsGraphPicture e z₀ r₁ r₂ f (fun i j _ => δ i j) D)
    (hD' : IsGraphPicture e z₀ r₁ r₂ g (fun i j _ => δ i j) D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D')
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ} (hf : IsTripleCrossing (z₀ 0) r r₁ f a₀₁ a₀₂ a₁₂)
    (hg : IsTripleCrossing (z₀ 0) r r₁ g b₀₁ b₀₂ b₁₂) (ha : a₀₁ ≠ a₀₂) (hb : b₀₁ ≠ b₀₂)
    (hδ : ∀ i j, i < j → δ i j = 1 ∨ δ i j = -1) (hδc : δ 0 2 = δ 0 1 ∨ δ 0 2 = δ 1 2) :
    LocalEq T R A B Ω 0 D D' := by
  have hWW : {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂} ⊆
      {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} := fun z hz => ⟨hz.1.le, hz.2.le⟩
  refine LocalEq.of_window (isCompact_closedWindow z₀ r₁ r₂) hWW hW hΩ hoff
    fun E E' hE hE' hoffE => ?_
  rw [zpow_zero, Units.val_one, one_smul]
  exact LoopSkein.mk_eq_of_isTripleCrossing R A hB hT he hr hW (hD.of_agreeOn hW hE)
    (hD'.of_agreeOn hW hE') hoffE hside hf hg ha hb hδ hδc

end SurfaceDiagram

end Skein
