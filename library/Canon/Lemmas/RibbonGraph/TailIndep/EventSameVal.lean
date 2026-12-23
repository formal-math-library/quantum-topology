/-
Two systems of tails whose cut diagrams are two members of an event in affine charts have cuts
of the same value with plugs.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventChartValue
import Canon.Lemmas.RibbonGraph.TailIndep.SameVal

/-!
# The value of the cuts across an event

Let `τ₁` and `τ₂` be two systems of tails of a ribbon diagram `D` with the same feet, whose
cuts are diagrams for all small splicing widths. Suppose that for one such width `δ` the
ribbons cut along `τ₁` and along `τ₂` are the members at two times `s₁` and `s₂` of a family
with an event in affine charts (`RibbonGraphB.Diagram.ChartEvent`): a ribbon passes the cable of
the feet of a coupon `c`, from one side of the cable at `s₁` to the other side at `s₂`. Then the
two systems have cuts of the same value with plugs
(`RibbonGraphB.Diagram.TailSystem.CutsSameVal`), for all small widths:
`RibbonGraphB.Diagram.ChartEvent.cutsSameVal`.

This is the step across an event of a path of systems of tails; the value of the two cut
diagrams at the width `δ` is compared by
`RibbonGraphB.Diagram.ChartEvent.plugVal_eq_of_isFootOrder`, and the other widths by
`RibbonGraphB.Diagram.TailSystem.CutsSameVal.of_plugVal_eq`.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

open TailSystem in
/-- **Across an event the cuts keep their value.** Let `τ₁` and `τ₂` be systems of tails of a
diagram `D` without annular ribbons, with the same feet, whose cuts from `A₁` and from `A₂` are
diagrams for all splicing widths below `δ₁`; let the feet of `τ₂` lie on the right of the bottom
of `D`, in the order `σ₁ ++ c :: σ₂` of the coupons. Let `E₁` and `E` be the diagrams cut along
`τ₁` and `τ₂` with a width `δ < δ₁`, and let `Y` be an event in affine charts on `E` whose
members at the times `s₁` and `s₂` are the ribbons cut along `τ₁` and along `τ₂`, on the two
sides of the cable there. Suppose that the cable of the event is the cable of the feet of `c`:
these feet lie within `r / 16` of the axis `x₀` of the tube, and the points of the bottom of `D`
and the feet of the other coupons lie farther than `r` from it, on their sides. Suppose finally
that `E` has a collar of width at least `c₀` in which its framing is flat. Then `τ₁` and `τ₂`
have cuts of the same value with plugs. -/
theorem ChartEvent.cutsSameVal (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    {τ₁ τ₂ : D.TailSystem} {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons}
    (hord : τ₂.IsFootOrder (σ₁ ++ c :: σ₂)) (hrf : τ₂.IsRightFooted)
    (hann : ∀ r, D.graph.annular r = false) (hfeet : τ₁.feet = τ₂.feet) {A₁ A₂ : Boundary V}
    (hA₁ : A₁.pts = A.pts ∪ τ₁.feet) (hA₂ : A₂.pts = A.pts ∪ τ₂.feet) {δ₁ : ℝ}
    (hcut₁ : ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₁ B,
      E.HasStrands D.graph.cut (τ₁.cutStrand δ) (τ₁.cutFraming δ))
    (hcut₂ : ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₂ B,
      E.HasStrands D.graph.cut (τ₂.cutStrand δ) (τ₂.cutFraming δ))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₁) {E₁ : Diagram A₁ B} {E : Diagram A₂ B}
    (hE₁ : E₁.HasStrands D.graph.cut (τ₁.cutStrand δ) (τ₁.cutFraming δ))
    (hE : E.HasStrands D.graph.cut (τ₂.cutStrand δ) (τ₂.cutFraming δ)) (Y : E.ChartEvent)
    {ς s₁ s₂ : ℝ} (hς : ς = 1 ∨ ς = -1) (hs₁ : s₁ ∈ Ioo Y.a Y.b) (hs₂ : s₂ ∈ Ioo Y.a Y.b)
    (hY₁ : ∀ r t,
      Y.γ r (s₁, t) = τ₁.cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r) t ∧
        Y.ν r (s₁, t) = τ₁.cutFraming δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r) t)
    (hY₂ : ∀ r t,
      Y.γ r (s₂, t) = τ₂.cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r) t ∧
        Y.ν r (s₂, t) = τ₂.cutFraming δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r) t)
    (hside₁ : ∀ t ∈ Icc Y.t₁ Y.t₂, |(Y.coord (s₁, t)).1 - Y.x₀| ≤ Y.r / 16 →
      0 < ς * (Y.coord (s₁, t)).2.1)
    (hside₂ : ∀ t ∈ Icc Y.t₁ Y.t₂, |(Y.coord (s₂, t)).1 - Y.x₀| ≤ Y.r / 16 →
      ς * (Y.coord (s₂, t)).2.1 < 0)
    {c₁ : ℝ} (hcol : E.IsCollar c₁)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ c₁ → E.framing r t = (1, 0, 0))
    (hc₀ : Y.c₀ ≤ c₁)
    (hcl : Y.x₀ - Y.r / 16 ≤ τ₂.footLeft c) (hcr : τ₂.footRight c ≤ Y.x₀ + Y.r / 16)
    (hAl : ∀ a ∈ A.pts, a.1.2 < Y.x₀ - Y.r)
    (hl : ∀ c' ∈ σ₁, τ₂.footRight c' ≤ Y.x₀ - Y.r)
    (hr : ∀ c' ∈ σ₂, Y.x₀ + Y.r ≤ τ₂.footLeft c') :
    CutsSameVal hθ p (σ₁ ++ c :: σ₂) τ₁ τ₂ A₁ A₂ := by
  obtain rfl : A₁ = A₂ := Boundary.eq_of_pts_eq (by rw [hA₁, hA₂, hfeet])
  refine CutsSameVal.of_plugVal_eq (hδ.1.trans hδ.2) hcut₁ hcut₂ hδ hδ hE₁ hE
    fun h₁ h₂ hA' _ hB hw _ => ?_
  -- the ribbons of `E` are not annular
  have hannE : ∀ r, E.graph.annular r = false := by
    have key : ∀ (Γ : RibbonGraphB) (_ : Γ = D.graph.cut) (r : Fin Γ.ribbons),
        Γ.annular r = false := by
      rintro Γ rfl r
      exact hann r
    exact key _ hE.1
  -- the member at `s₂` is `E`, the member at `s₁` is `E₁`
  have hEY : ∀ r t, Y.γ r (s₂, t) = E.strand r t ∧ Y.ν r (s₂, t) = E.framing r t := by
    intro r t
    have h := hE.2 (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r) t
    exact ⟨(hY₂ r t).1.trans h.1.symm, (hY₂ r t).2.trans h.2.symm⟩
  have hE₁Y : E₁.HasStrands E.graph (fun r t => Y.γ r (s₁, t)) fun r t => Y.ν r (s₁, t) := by
    refine ⟨hE₁.1.trans hE.1.symm, fun r t => ?_⟩
    have h := hE₁.2 (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r) t
    exact ⟨h.1.trans (hY₁ r t).1.symm, h.2.trans (hY₁ r t).2.symm⟩
  exact Y.plugVal_eq_of_isFootOrder hθ p τ₂ hord hrf hA₂ hA' hB h₂ hannE hw hς hs₁ hs₂ hside₁
    hside₂ hEY (hcol.mono Y.c₀_pos hc₀) (fun r t ht hle => hflat r t ht (hle.trans hc₀))
    hcl hcr hAl hl hr h₁ hE₁Y

end Diagram

end RibbonGraphB

end
