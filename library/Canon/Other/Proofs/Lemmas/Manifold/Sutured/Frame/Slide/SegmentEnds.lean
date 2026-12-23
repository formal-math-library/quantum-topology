import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.CleanBigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.CollarEnds

/-!
# Clean ends of the slid frame reach the segments at `t = 5/2`

At a least frame the straight side of a clean half disc or bigon of the slid frame passes a segment
at `t = 5/2`, at a level or on the edge, as none starts at a copy of a base square.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_level_mem_of_halfDisc`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_bottom_mem_of_rimBigon`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides.IsSlid

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}
  (h : S.IsSlid F₂ G σ ψ φ) (hleast : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
  (hslopes : ∀ b, (S.slopes b).Nonempty)
  (hcollar : ∀ b, ∃ m₀ H, F.IsSquareCollar φ (S.baseSquare b)
    (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
    (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
include h hleast hφ hm hslopes hcollar

/-- **The straight side of a clean half disc of the slid frame passes a level at `t = 5/2`.** -/
theorem exists_level_mem_of_halfDisc [SimplyConnectedSpace N] (hN : IsOrientableManifold 3 N)
    (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) {D : Set N} {s : ℝ}
    {f : ℂ → N} (hf : F₂.IsHalfDisc φ D s f) :
    ∃ b, ∃ m ∈ S.slopes b, ∃ l ∈ S.levels b,
      S.point b m (5 / 2, l) ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
  rcases h.exists_level_mem_or_copy_of_halfDisc hleast hφ hN hm hP hne hE hslopes hf with
    hlev | ⟨b, m, hm₁, hup, hneg, hd⟩
  · exact hlev
  · obtain ⟨m₀, H, hH⟩ := hcollar b
    exact (hleast.false_of_halfDisc_copy hφ hm hN hP hne hE hH hm₁ hf hup hneg hd).elim

/-- **The straight side of a clean bigon of the slid frame passes the foot of a segment at
`t = 5/2`.** -/
theorem exists_bottom_mem_of_rimBigon {g : ℂ → N} (hg : IsDiscMap g)
    (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F₂.core i x < 0)
    (hdisc : g '' closedBall 0 1 ∩ discSet P F₂.core F₂.disc =
      g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hlow : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hinter : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {g 1, g (-1)}) :
    ∃ b, ∃ m ∈ S.slopes b, S.point b m (5 / 2, 0) ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
  rcases h.exists_bottom_mem_or_copy_of_rimBigon hleast hφ hm hslopes hg hedge hneg hdisc hlow
    hinter with hfoot | ⟨b, m, hm₁, hup, hneg', hd⟩
  · exact hfoot
  · obtain ⟨m₀, H, hH⟩ := hcollar b
    exact (hleast.false_of_rimBigon_copy hφ hm hH hm₁ hg hedge hlow hup hinter hneg' hd).elim

end Canon.Sutured.Frame.Slides.IsSlid

end
