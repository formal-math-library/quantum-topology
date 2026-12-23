/-
The value with plugs of a cut diagram does not change at an event in height-preserving affine
charts.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventOfChart
import Canon.Lemmas.RibbonGraph.TailIndep.EventValue

/-!
# The value of a cut diagram at an event in affine charts

`RibbonGraphB.Diagram.ChartEvent.plugVal_eq_of_isFootOrder` is the invariance of the value with
plugs at an event of a family of cut diagrams
(`RibbonGraphB.Diagram.CableEvent.plugVal_eq_of_isFootOrder`) for an event given in
height-preserving affine charts (`RibbonGraphB.Diagram.ChartEvent`): the sides of the cable are
read off the coordinates `RibbonGraphB.Diagram.ChartEvent.coord` of the crossing ribbon, and
nothing is asked of the heights of the charts, which keep them.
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

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value with plugs does not change at an event in affine charts**, for a diagram cut
along a system of tails. Let the bottom `A'` of the cut diagram `E`, without coupons and without
annular ribbons, consist of the points of the bottom of `D` and of the feet of the tails `τ`,
whose coupons stand in the order `σ₁ ++ c :: σ₂`, and let `Y` be an event in affine charts of a
family through `E`: `E` is the member at the time `s₂`, where the window of the ribbon that
crosses the tube lies on one side of the cable, and the diagram `E₁` is the member at the time
`s₁`, where the window lies on the other side. Let the collar of `E` of height `Y.c₀` carry the
flat framing, let the feet of `c` lie within `Y.r / 16` of the axis of the tube, the points of
the bottom of `D` and the feet of the coupons of `σ₁` on the left of the tube and the feet of
the coupons of `σ₂` on its right. Then `E₁` and `E` have the same value with plugs. -/
theorem ChartEvent.plugVal_eq_of_isFootOrder
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (τ : D.TailSystem)
    {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons}
    (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂)) (hrf : τ.IsRightFooted) {A' : Boundary V}
    (hA'pts : A'.pts = A.pts ∪ τ.feet) {E : Diagram A' B} (Y : E.ChartEvent)
    (hA' : A'.IsCentred) (hB : B.IsCentred) (h0 : E.graph.coupons = 0)
    (hann : ∀ r, E.graph.annular r = false)
    (hw : A'.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂)) {σ s₁ s₂ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hs₁ : s₁ ∈ Ioo Y.a Y.b) (hs₂ : s₂ ∈ Ioo Y.a Y.b)
    (hside₁ : ∀ t ∈ Icc Y.t₁ Y.t₂, |(Y.coord (s₁, t)).1 - Y.x₀| ≤ Y.r / 16 →
      0 < σ * (Y.coord (s₁, t)).2.1)
    (hside₂ : ∀ t ∈ Icc Y.t₁ Y.t₂, |(Y.coord (s₂, t)).1 - Y.x₀| ≤ Y.r / 16 →
      σ * (Y.coord (s₂, t)).2.1 < 0)
    (hE : ∀ r t, Y.γ r (s₂, t) = E.strand r t ∧ Y.ν r (s₂, t) = E.framing r t)
    (hcol : E.IsCollar Y.c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ Y.c₀ → E.framing r t = (1, 0, 0))
    (hcl : Y.x₀ - Y.r / 16 ≤ τ.footLeft c) (hcr : τ.footRight c ≤ Y.x₀ + Y.r / 16)
    (hAl : ∀ a ∈ A.pts, a.1.2 < Y.x₀ - Y.r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ Y.x₀ - Y.r)
    (hr : ∀ c' ∈ σ₂, Y.x₀ + Y.r ≤ τ.footLeft c') {E₁ : Diagram A' B}
    (h0₁ : E₁.graph.coupons = 0)
    (hE₁ : E₁.HasStrands E.graph (fun r t => Y.γ r (s₁, t)) fun r t => Y.ν r (s₁, t)) :
    D.plugVal hθ p (σ₁ ++ c :: σ₂) E₁ h0₁ hA' hB hw =
      D.plugVal hθ p (σ₁ ++ c :: σ₂) E h0 hA' hB hw := by
  obtain ⟨X, hγ, hν, ha, hb, -, ht₁, ht₂, hΦ, hx₀, hr', -, hc₀, -, -, hc⟩ := Y.exists_cableEvent
  refine X.plugVal_eq_of_isFootOrder hθ p τ hord hrf hA'pts hA' hB h0 hann hw hσ
    (s₁ := s₁) (s₂ := s₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0₁ ?_
  · rw [ha, hb]
    exact hs₁
  · rw [ha, hb]
    exact hs₂
  · intro t ht h
    rw [ht₁, ht₂] at ht
    rw [hc s₁ t ht, hx₀, hr'] at h
    rw [hc s₁ t ht]
    exact hside₁ t ht h
  · intro t ht h
    rw [ht₁, ht₂] at ht
    rw [hc s₂ t ht, hx₀, hr'] at h
    rw [hc s₂ t ht]
    exact hside₂ t ht h
  · rw [hγ, hν]
    exact hE
  · rw [hc₀]
    exact hcol
  · rw [hc₀]
    exact hflat
  · intro q _ hq
    rw [hΦ, affineChart_snd_snd, hc₀, hr']
    rw [hc₀] at hq
    exact Y.dipHeight_lt hq
  · rw [hx₀, hr']
    exact hcl
  · rw [hx₀, hr']
    exact hcr
  · rw [hx₀, hr']
    exact hAl
  · rw [hx₀, hr']
    exact hl
  · rw [hx₀, hr']
    exact hr
  · rw [hγ, hν]
    exact hE₁

end Diagram

end RibbonGraphB

end
