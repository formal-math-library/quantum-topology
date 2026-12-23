/-
From the events in charts on the cut diagrams of a sweep to the equality of the values of the
cuts at two times.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventSameVal
import Canon.Lemmas.RibbonGraph.TailIndep.LowDipOfDiagram
import Canon.Lemmas.RibbonGraph.TailIndep.RuleCut
import Canon.Lemmas.RibbonGraph.TailIndep.SweepChain

/-!
# The value of the cuts at two times of a sweep, across an event

Let the systems of a sweep of the tail of a coupon `c` at two times `s₁` and `s₂` be separated.
Suppose that on every diagram cut along the system of the time `s₂`, with a small splicing
width, there is an event in affine charts (`RibbonGraphB.Diagram.ChartEvent`) below any given
collar height, around the middle foot of `c`, whose members at the times `s₁` and `s₂` are the
ribbons cut along the systems of these times, on the two sides of the cable. Then the cuts
along the two systems have the same value with plugs:
`RibbonGraphB.Diagram.TailSystem.Sweep.cutsSameVal_of_forall_exists_chartEvent`.

The systems of a sweep have the feet of the system of tails
(`RibbonGraphB.Diagram.TailSystem.Sweep.feet_system`), the cut diagram has a collar with flat
framing (`RibbonGraphB.Diagram.exists_flat_collar`), and the comparison is
`RibbonGraphB.Diagram.ChartEvent.cutsSameVal`.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of the systems of a sweep are the feet of the system of tails. -/
theorem feet_system (μ₀ s : ℝ) : (S.system μ₀ s).feet = τ.feet := by
  unfold system
  split_ifs with hμ
  · exact feet_update τ rfl rfl rfl
  · rfl

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **From the events in charts to the value of the cuts at two times of a sweep.** Let `τ` be
a system of tails of a diagram without annular ribbons, with its feet on the right of the
bottom of the diagram in the order `σ₁ ++ c :: σ₂` of the coupons, the feet of `c` within
`r / 16` of their middle and the points of the bottom and the feet of the other coupons farther
than `r` from it, on their sides. Let the systems of a sweep of the tail of `c` at the times
`s₁` and `s₂` be separated, and suppose that for all small splicing widths `δ`, every diagram
`E` cut along the system of the time `s₂` and every height `c₁` there is an event in affine
charts on `E`, around the middle foot of `c` with the half width `r`, whose charts are the
rotation below a height `c₀ ≤ c₁`, whose members at the times `s₁` and `s₂` are the ribbons cut
along the systems of these times, and whose window lies on one side of the cable at `s₁` and on
the other side at `s₂`. Then the cuts along the two systems have the same value with plugs. -/
theorem cutsSameVal_of_forall_exists_chartEvent (hann : ∀ r, D.graph.annular r = false)
    {σ₁ σ₂ : List (Fin D.graph.coupons)} (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂))
    (hrf : τ.IsRightFooted) {r : ℝ} (hr16 : 16 * (τ c).halfWidth ≤ r)
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r ≤ τ.footLeft c')
    (hA : A.IsCentred) {μ₀ s₁ s₂ : ℝ} (h₁ : (S.system μ₀ s₁).IsSeparated)
    (h₂ : (S.system μ₀ s₂).IsSeparated)
    (H : ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁, ∀ (E : Diagram ((S.system μ₀ s₂).bottom h₂) B)
      (hE : E.HasStrands D.graph.cut ((S.system μ₀ s₂).cutStrand δ)
        ((S.system μ₀ s₂).cutFraming δ)),
      ∀ c₁ > 0, ∃ Y : E.ChartEvent, Y.c₀ ≤ c₁ ∧ Y.x₀ = (τ c).shift + (τ c).column ∧ Y.r = r ∧
        s₁ ∈ Ioo Y.a Y.b ∧ s₂ ∈ Ioo Y.a Y.b ∧
        (∀ r' t, Y.γ r' (s₁, t) = (S.system μ₀ s₁).cutStrand δ
            (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t ∧
          Y.ν r' (s₁, t) = (S.system μ₀ s₁).cutFraming δ
            (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) ∧
        (∀ r' t, Y.γ r' (s₂, t) = (S.system μ₀ s₂).cutStrand δ
            (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t ∧
          Y.ν r' (s₂, t) = (S.system μ₀ s₂).cutFraming δ
            (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t) ∧
        ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧
          (∀ t ∈ Icc Y.t₁ Y.t₂, |(Y.coord (s₁, t)).1 - Y.x₀| ≤ Y.r / 16 →
            0 < ς * (Y.coord (s₁, t)).2.1) ∧
          ∀ t ∈ Icc Y.t₁ Y.t₂, |(Y.coord (s₂, t)).1 - Y.x₀| ≤ Y.r / 16 →
            ς * (Y.coord (s₂, t)).2.1 < 0)
    (q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) :
    CutsSameVal hθ q (σ₁ ++ c :: σ₂) (S.system μ₀ s₁) (S.system μ₀ s₂)
      ((S.system μ₀ s₁).bottom h₁) ((S.system μ₀ s₂).bottom h₂) := by
  obtain ⟨δ₁, hδ₁, H⟩ := H
  obtain ⟨δa, hδa, hcut₁⟩ := h₁.exists_forall_cut
  obtain ⟨δb, hδb, hcut₂⟩ := h₂.exists_forall_cut
  -- one splicing width below the three bounds
  set δ₂ : ℝ := min δ₁ (min δa δb) with hδ₂
  have hδ₂pos : 0 < δ₂ := lt_min hδ₁ (lt_min hδa hδb)
  have hle₁ : δ₂ ≤ δ₁ := min_le_left _ _
  have hlea : δ₂ ≤ δa := (min_le_right _ _).trans (min_le_left _ _)
  have hleb : δ₂ ≤ δb := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : δ₂ / 2 ∈ Ioo 0 δ₂ := ⟨half_pos hδ₂pos, half_lt_self hδ₂pos⟩
  obtain ⟨E₁, hE₁⟩ := hcut₁ (δ₂ / 2) ⟨hδ.1, hδ.2.trans_le hlea⟩
  obtain ⟨E, hE⟩ := hcut₂ (δ₂ / 2) ⟨hδ.1, hδ.2.trans_le hleb⟩
  -- the collar of the cut diagram of the second time, and the event below it
  obtain ⟨c₁, hcol, hflat⟩ := E.exists_flat_collar (isCentred_bottom h₂ hA)
  obtain ⟨Y, hc₀, hx₀, hYr, hs₁, hs₂, hY₁, hY₂, ς, hς, hside₁, hside₂⟩ :=
    H (δ₂ / 2) ⟨hδ.1, hδ.2.trans_le hle₁⟩ E hE c₁ hcol.pos
  have hw := (τ c).halfWidth_pos
  refine ChartEvent.cutsSameVal hθ q (S.isFootOrder_system hord μ₀ s₂)
    (S.isRightFooted_system hrf μ₀ s₂) hann
    ((S.feet_system μ₀ s₁).trans (S.feet_system μ₀ s₂).symm) rfl rfl
    (fun δ hδ' => hcut₁ δ ⟨hδ'.1, hδ'.2.trans_le hlea⟩)
    (fun δ hδ' => hcut₂ δ ⟨hδ'.1, hδ'.2.trans_le hleb⟩) hδ hE₁ hE Y hς hs₁ hs₂ hY₁ hY₂ hside₁
    hside₂ hcol hflat hc₀ ?_ ?_ ?_ ?_ ?_
  · rw [hx₀, hYr, S.footLeft_system, footLeft]
    linarith
  · rw [hx₀, hYr, S.footRight_system, footRight]
    linarith
  · rw [hx₀, hYr]
    exact hAl
  · intro c' hc'
    rw [hx₀, hYr, S.footRight_system]
    exact hl c' hc'
  · intro c' hc'
    rw [hx₀, hYr, S.footLeft_system]
    exact hr c' hc'

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
