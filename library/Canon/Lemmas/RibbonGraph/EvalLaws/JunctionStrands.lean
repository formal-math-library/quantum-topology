/-
The junction of a chord with two legs of a system of tails: the ribbon of the bridge.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionOff
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionTails

/-!
# The ribbon of the bridge of a junction

The isotopy of `RibbonGraphB.ArcJunction.IsJunctionOf.exists_fixedEndIsotopic` replaces an arc
of a ribbon by the bridge between the two legs of the arc. Here the new ribbon is read off: away
from the moving parameters it agrees with the old ribbon to first order, with the old framing,
and on the window it is the bridge run at the height of the junction.

* `RibbonGraphB.ArcJunction.IsJunctionOf.exists_bridgeStrands`: the diagram with the bridge,
  with its ribbons read off.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace ArcJunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {W : Diagram A B}

namespace IsJunctionOf

variable {J : ArcJunction} {τ : W.TailSystem} {ℓ₀ ℓ₁ : W.graph.Leg}

/-- **The junction of a chord with two legs of a system of tails: the ribbon of the bridge.**
In the situation of `RibbonGraphB.ArcJunction.IsJunctionOf.exists_fixedEndIsotopic`, the ribbon
`g`, framed by `f`, that replaces the ribbon `ρ` agrees with it to first order, with its
framing, at the parameters `s` at which `w s` is outside the open window of the junction; and on
the window `[a, b]` it is the bridge of width `δ` between the two legs, run at the height
`J.H ∘ w` and framed by the framing of the bridge. -/
theorem exists_bridgeStrands (h : J.IsJunctionOf τ ℓ₀ ℓ₁) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η > (0 : ℝ), η ≤ η₀ ∧ ∀ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀,
      ∀ {A' B' : Boundary C} (_ : A'.IsCentred) (_ : B'.IsCentred) (E : Diagram A' B')
        (_ : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
        (_ : E.graph.annular ρ = false) {w : ℝ → ℝ} (_ : ContDiff ℝ ∞ w) {a b : ℝ}
        (_ : 0 < a) (_ : b < 1)
        (_ : ∀ s ∈ Icc a b, E.strand ρ s = J.γ (w s) ∧ E.framing ρ s = J.ν (w s))
        (_ : ∀ s ∈ Icc a b, deriv w s ≠ 0) (_ : InjOn w (Icc a b))
        (_ : ∀ s, w s ∈ Icc (J.lo - η) (J.hi + η) → s ∈ Ioo a b)
        (_ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s ∈ J.K '' unitSquare ∨
            dist (E.strand r s) (J.γ J.lo) < ε ∨ dist (E.strand r s) (J.γ J.hi) < ε) →
          r = ρ ∧ w s ∈ Icc (J.lo - η) (J.hi + η)),
        ∃ (E' : Diagram A' B') (g f : ℝ → ℝ × ℝ × ℝ)
          (hE' : E'.HasStrands E.graph (Function.update E.strand ρ g)
            (Function.update E.framing ρ f)),
          (∀ r, E'.colouring.ribbon (hE'.ribbon r) = E.colouring.ribbon r) ∧
          (∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
            T.FixedEndIsotopic T') ∧
          (∀ s, w s ∉ Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen) →
            g s = E.strand ρ s ∧ deriv g s = deriv (E.strand ρ) s ∧ f s = E.framing ρ s) ∧
          ∀ s ∈ Icc a b, g s = τ.bridge δ ℓ₀ ℓ₁ (J.H (w s)) ∧
            f s = τ.bridgeFrame δ ℓ₀ ℓ₁ (J.H (w s)) := by
  have hbl := J.botLen_pos
  have htl := J.topLen_pos
  have hroom := J.room_pos
  obtain ⟨η, hη, hηle, hiso⟩ := h.exists_fixedEndIsotopic hη₀
  refine ⟨η, hη, hηle, fun ε hε => ?_⟩
  obtain ⟨δ₁, hδ₁, hiso'⟩ := hiso ε hε
  refine ⟨min δ₁ (min (J.room / (2 * J.botLen)) (J.room / (2 * J.topLen))),
    lt_min hδ₁ (lt_min (by positivity) (by positivity)), ?_⟩
  intro δ hδ A' B' hA' hB' E h0 ρ hρ w hw a b ha hb hstrand hw' hwinj hwin hloc
  obtain ⟨hδ0, hδlt⟩ := hδ
  have hδbl : 2 * δ * J.botLen ≤ J.room := by
    have : δ < J.room / (2 * J.botLen) := hδlt.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hδtl : 2 * δ * J.topLen ≤ J.room := by
    have : δ < J.room / (2 * J.topLen) := hδlt.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨E', hE', hc, hi⟩ := hiso' δ ⟨hδ0, hδlt.trans_le (min_le_left _ _)⟩ hA' hB' E h0 ρ hρ
    hw ha hb hstrand hw' hwinj hwin hloc
  refine ⟨E', _, _, hE', hc, hi, fun s hs => ⟨?_, ?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · rw [h.bridge_eq, (J.bridge_H_of_notMem hδ0 hδbl hδtl hs).1, sub_self, add_zero]
  · simp only [h.bridge_eq]
    exact J.deriv_add_bridge_sub hδ0 hδbl hδtl
      ((E.strand_contDiff ρ).differentiable (by simp) s) (hw.differentiable (by simp) s) hs
  · rw [h.bridgeFrame_eq, (J.bridge_H_of_notMem hδ0 hδbl hδtl hs).2.1, sub_self, add_zero]
  · rw [(hstrand s hs).1, add_sub_cancel]
  · rw [(hstrand s hs).2, add_sub_cancel]

end IsJunctionOf

end ArcJunction

end RibbonGraphB

end
