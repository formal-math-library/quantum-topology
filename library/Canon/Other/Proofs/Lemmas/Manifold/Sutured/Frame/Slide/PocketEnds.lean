import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.InnermostBigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Innermost
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SegmentEnds

/-!
# The ends of pockets after slides

At a least frame each end of a pocket of the slid frame reaches a point of a ray at `t = 5/2`: an
arc alone at its patch one at a level in this patch, and a half disc in the edge in the closure of
the pocket one on its bottom.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_level_mem_patch`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_bottom_of_band`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

namespace Slides.IsSlid

variable {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} (h : S.IsSlid F₂ G σ ψ φ)
  (hleast : F.IsLeast φ) (hm : P.MeetsEdge φ) (hslopes : ∀ b, (S.slopes b).Nonempty)
  (hcollar : ∀ b, ∃ m₀ H, F.IsSquareCollar φ (S.baseSquare b)
    (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
    (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
  {z : N} {s τ : ℝ} {R : Set N} (hR : F₂.IsPocket φ z s τ R)
include h hleast hm hslopes hcollar hR

/-- A patch with one arc of the piece passes a ray at `t = 5/2` at a level, beyond any given
crossing as seen from this arc. -/
theorem exists_level_mem_patch (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    {p x : N} (hp : p ∈ closure (F₂.openPiece φ z) ∩ φ ⁻¹' {1})
    (honly : connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ closure (F₂.openPiece φ z) ⊆
      connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) p)
    (hx : x ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ discSet P F₂.core F₂.disc) :
    ∃ b, ∃ m ∈ S.slopes b, ∃ l ∈ S.levels b,
      S.point b m (5 / 2, l) ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∧
      ∀ T, IsPreconnected T → T ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p → p ∈ T →
        S.point b m (5 / 2, l) ∈ T →
        (T ∩ connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) x).Nonempty := by
  obtain ⟨D, s', f, hf, hfC, hsep⟩ :=
    hR.exists_innermost_halfDisc h.isSheet h.isTransversal hm hinc hp honly hx
  obtain ⟨b, m, hm', l, hl, hmem⟩ :=
    h.exists_level_mem_of_halfDisc hleast h.isSheet hm hslopes hcollar hN hP hne hE hf
  obtain ⟨w, hw, hwe⟩ := hmem
  exact ⟨b, m, hm', l, hl, hfC ⟨w, mem_closedBall_zero_iff.2 hw.1.le, hwe⟩,
    fun T hT hTC hpT hqT => hsep T hT hTC hpT ⟨_, hqT, w, hw, hwe⟩⟩

omit [SimplyConnectedSpace N] hR in
/-- A half disc in the edge at the piece in the closure of the pocket holds the bottom of a ray at
`t = 5/2`. -/
theorem exists_bottom_of_band {g : ℂ → N} (hg : IsDiscMap g)
    (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F₂.core i x < 0)
    (hup : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ closure (F₂.openPiece φ z))
    (hlow : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hgR : g '' closedBall 0 1 ⊆ closure R)
    (hsheet : g '' closedBall 0 1 ∩ φ ⁻¹' {1} ⊆ g '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0})
    (hopen : ∀ y ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ᶠ v in 𝓝 y,
      v ∈ g '' closedBall 0 1 ∩ discSet P F₂.core F₂.disc →
        v ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    ∃ b, ∃ m ∈ S.slopes b, S.point b m (5 / 2, 0) ∈ g '' closedBall 0 1 ∩ closure R := by
  obtain ⟨f, hf, hfg, hfd, hflow, hfi⟩ := h.isTransversal.exists_innermost_bigon h.isSheet hg
    hedge hneg (hup.trans (closure_minimal (fun y hy => (F₂.openPiece_subset φ z hy).1)
      F₂.isCompact_discSet.isClosed)) hlow hsheet hopen
  obtain ⟨b, m, hm', hmem⟩ := h.exists_bottom_mem_of_rimBigon hleast h.isSheet hm hslopes
    hcollar hf (hfg.trans hedge) (fun y hy => hneg y (hfg hy)) hfd hflow hfi
  have hpg : S.point b m (5 / 2, 0) ∈ g '' closedBall 0 1 :=
    hfg (image_mono (fun w hw => mem_closedBall_zero_iff.2 hw.1.le) hmem)
  exact ⟨b, m, hm', hpg, hgR hpg⟩

end Slides.IsSlid

end Canon.Sutured.Frame

end
