/-
The feet of a mark of a cut diagram are a site for a cup.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupJoin
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram
import Canon.Lemmas.RibbonGraph.TailIndep.LowDipOfDiagram

/-!
# The feet of a mark as a site for a cup

Let a ribbon diagram be cut along a system of tails. The ribbon of a leg of a coupon ends at the
foot of the leg, and near the foot it is the continuation of the leg: the vertical line over the
foot, framed by the first coordinate direction. For a mark, a coupon with one leg on each base,
the two feet are next to each other, so that the two ribbons can be joined by a cup.

## Main results

* `RibbonGraphB.Diagram.TailSystem.fromBottom_eq_cont`: the ribbon of a leg read from its foot
  is the continuation of the leg.
* `RibbonGraphB.Diagram.TailSystem.fromBottom_of_lt_margin`: below the margin of the tail it is
  the vertical line over the foot.
* `RibbonGraphB.Diagram.TailSystem.colouring_ribbon_legEnd`: the ribbon of a leg keeps its
  colour.
* `RibbonGraphB.Diagram.IsMark.exists_isCupSite`: the feet of a mark whose legs are bases of
  different ribbons form a site for a cup.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- In a graph that is another graph without its coupons, the bases of the ribbons that are not
annuli are free. -/
theorem isFree_of_eq_cut {Γ' Γ : RibbonGraphB} (h : Γ' = Γ.cut) {b : Fin Γ'.ribbons × Bool}
    (hb : Γ'.annular b.1 = false) : Γ'.IsFree b := by
  subst h
  exact ⟨hb, fun c => c.elim0⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A A' B : Boundary C} {W : Diagram A B}

namespace TailSystem

variable (τ : W.TailSystem) {G : Diagram A' B} {δ : ℝ}

/-- The rate of the ribbon of a leg in the cut diagram is at least the time that the
continuation of the leg takes to reach the bottom face. -/
theorem lead_lt_cutScale (ℓ : W.graph.Leg) : τ.lead ℓ < τ.cutScale (W.graph.legEnd ℓ).1 := by
  have hL : τ.endLead ((W.graph.legEnd ℓ).1, (W.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  have h0 := τ.endLead_nonneg ((W.graph.legEnd ℓ).1, false)
  have h1 := τ.endLead_nonneg ((W.graph.legEnd ℓ).1, true)
  rw [← hL, cutScale]
  cases (W.graph.legEnd ℓ).2 <;> linarith

/-- **A cut ribbon read from its foot.** Let `G` have the ribbons of the diagram `W` cut along
the tails `τ` with the splicing width `δ`. The ribbon of a leg `ℓ`, read from its foot at the
speed `legSpeed ℓ * cutScale`, is the continuation of the leg read backwards from the bottom
face, as long as the height `z` stays outside the splice. -/
theorem fromBottom_eq_cont (hδ : 0 < δ)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (ℓ : W.graph.Leg) {z : ℝ} (hz : z ≤ τ.legTime ℓ - 2 * δ * τ.legSpeed ℓ) :
    G.fromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
        (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z =
      τ.cont ℓ (τ.lead ℓ - z / τ.legSpeed ℓ) ∧
    G.frameFromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
        (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z =
      τ.contFrame ℓ (τ.lead ℓ - z / τ.legSpeed ℓ) := by
  have hsp := τ.legSpeed_pos ℓ
  have hk := τ.cutScale_pos (W.graph.legEnd ℓ).1
  have hL : τ.endLead ((W.graph.legEnd ℓ).1, (W.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  have ht : 2 * δ ≤ τ.lead ℓ - z / τ.legSpeed ℓ := by
    rw [lead, ← sub_div, le_div_iff₀ hsp]
    linarith
  have hpar : τ.cutParam (W.graph.legEnd ℓ).1 (level (W.graph.legEnd ℓ).2 -
        outward (W.graph.legEnd ℓ).2 * (z / (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1))) =
      level (W.graph.legEnd ℓ).2 +
        outward (W.graph.legEnd ℓ).2 * (τ.lead ℓ - z / τ.legSpeed ℓ) := by
    rw [τ.cutParam_eq _ (W.graph.legEnd ℓ).2, hL]
    field_simp
    ring
  have hs : G.strand (hG.ribbon (W.graph.legEnd ℓ).1) = τ.cutStrand δ (W.graph.legEnd ℓ).1 :=
    hG.strand_ribbon _
  have hf : G.framing (hG.ribbon (W.graph.legEnd ℓ).1) = τ.cutFraming δ (W.graph.legEnd ℓ).1 :=
    hG.framing_ribbon _
  constructor
  · rw [fromBottom, hs, cutStrand, hpar, τ.cutPath_eq_splice hδ ℓ (by linarith),
      τ.splice_of_ge hδ ℓ ht]
  · rw [frameFromBottom, hf, cutFraming, hpar,
      τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith), τ.spliceFrame_of_ge hδ ℓ ht]

/-- **A cut ribbon near its foot.** Below the margin of the tail, and outside the splice, the
ribbon of a leg read from its foot is the vertical line over the foot, framed by the first
coordinate direction. -/
theorem fromBottom_of_lt_margin (hδ : 0 < δ)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (ℓ : W.graph.Leg) {z : ℝ} (hz : z ≤ τ.legTime ℓ - 2 * δ * τ.legSpeed ℓ)
    (hz' : z < (τ ℓ.coupon).margin) :
    G.fromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
        (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z =
      (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, z) ∧
    G.frameFromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
        (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z = (1, 0, 0) := by
  have hsp := τ.legSpeed_pos ℓ
  have e : τ.legSpeed ℓ * (τ.lead ℓ - z / τ.legSpeed ℓ) = τ.legTime ℓ - z := by
    rw [mul_sub, τ.legSpeed_mul_lead, mul_div_cancel₀ _ hsp.ne']
  have ht : τ.legTime ℓ - (τ ℓ.coupon).margin <
      τ.legSpeed ℓ * (τ.lead ℓ - z / τ.legSpeed ℓ) := by
    rw [e]
    linarith
  obtain ⟨h1, h2⟩ := τ.fromBottom_eq_cont hδ hG ℓ hz
  rw [h1, h2, τ.cont_of_gt ℓ ht, τ.contFrame_of_gt ℓ ht, e, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- **The cut ribbons of the legs keep their colours.** Let `G` have the ribbons of the diagram
`W` cut along the tails `τ`, over a bottom that consists of the bottom of `W` and of the feet.
Then the ribbon of a leg has in `G` the colour that it has in `W`. -/
theorem colouring_ribbon_legEnd (hδ : 0 < δ)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (hpts : A'.pts = A.pts ∪ τ.feet) (ℓ : W.graph.Leg)
    (hδℓ : 2 * δ * τ.legSpeed ℓ ≤ τ.legTime ℓ) :
    G.colouring.ribbon (hG.ribbon (W.graph.legEnd ℓ).1) =
      W.colouring.ribbon (W.graph.legEnd ℓ).1 := by
  have hann : G.graph.annular (hG.ribbon (W.graph.legEnd ℓ).1) = false :=
    (annular_cast hG.1 _).trans (W.graph.annular_legEnd ℓ)
  have hfree : G.graph.IsFree (hG.ribbon (W.graph.legEnd ℓ).1, (W.graph.legEnd ℓ).2) :=
    isFree_of_eq_cut hG.1 hann
  obtain ⟨top, a, ha, hcol, -, hend, -, -⟩ := G.free_end _ hfree
  have h0 := (τ.fromBottom_eq_cont hδ hG ℓ (z := 0) (by linarith)).1
  rw [fromBottom, zero_div, mul_zero, sub_zero, zero_div, sub_zero, τ.cont_lead] at h0
  rw [h0] at hend
  have htop : top = false := by
    have h1 : (0 : ℝ) = level top := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hend
    cases top
    · rfl
    · simp [level] at h1
  subst htop
  have hfoot : τ.foot ℓ ∈ A'.pts := by
    rw [hpts]
    exact Or.inr ⟨ℓ, rfl⟩
  have hpos : a.1 = (τ.foot ℓ).1 :=
    Prod.ext (congrArg Prod.fst hend).symm (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hend).symm
  have hfa : a = τ.foot ℓ := A'.position_injective a ha _ hfoot hpos
  rw [hcol, hfa]
  rfl

end TailSystem

/-- A mark has one leg on each of its bases. -/
theorem IsMark.length_legs {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁)
    (top : Bool) : (W.graph.legs c top).length = 1 := by
  obtain ⟨b, t, hb, ht, -⟩ := hm.exists_legs
  cases top
  · rw [hb]
    rfl
  · rw [ht]
    rfl

/-- The continuation of the leg at the bottom base of a mark runs down the left quarter line
of the band. -/
theorem IsMark.legColumn_bottom {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁)
    (τ : W.TailSystem) (i : Fin (W.graph.legs c false).length) :
    τ.legColumn ⟨c, false, i⟩ = (τ c).column - (τ c).halfWidth / 2 := by
  have h0 := hm.length_legs false
  have h1 := hm.length_legs true
  have hi := i.isLt
  have hidx : τ.legIndex ⟨c, false, i⟩ = 0 := by
    simp only [TailSystem.legIndex, Bool.false_eq_true, if_false]
    omega
  have hn : ((τ c).numLegs : ℝ) = 2 := by
    simp only [Tail.numLegs, h0, h1]
    norm_num
  rw [TailSystem.legColumn, hidx, Tail.cableColumn, hn]
  norm_num
  ring

/-- The continuation of the leg at the top base of a mark runs down the right quarter line of
the band. -/
theorem IsMark.legColumn_top {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁)
    (τ : W.TailSystem) (i : Fin (W.graph.legs c true).length) :
    τ.legColumn ⟨c, true, i⟩ = (τ c).column + (τ c).halfWidth / 2 := by
  have h0 := hm.length_legs false
  have h1 := hm.length_legs true
  have hi := i.isLt
  have hidx : τ.legIndex ⟨c, true, i⟩ = 1 := by
    simp only [TailSystem.legIndex, if_true]
    omega
  have hn : ((τ c).numLegs : ℝ) = 2 := by
    simp only [Tail.numLegs, h0, h1]
    norm_num
  rw [TailSystem.legColumn, hidx, Tail.cableColumn, hn]
  norm_num
  ring

/-- The continuations of the legs of a mark take at least the time `1 / 3` to cross the square
of the mark, and then run down the band. -/
theorem IsMark.le_legTime {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁)
    (τ : W.TailSystem) {ℓ : W.graph.Leg} (hℓ : ℓ.coupon = c) :
    1 / 3 + (τ c).depth ≤ τ.legTime ℓ := by
  obtain ⟨c', top, i⟩ := ℓ
  obtain rfl : c' = c := hℓ
  cases top
  · have h0 := hm.length_legs false
    have h1 := τ.le_turnHeight i
    have h2 : (τ c').turnSize = 1 / 12 := by
      simp only [Tail.turnSize, Tail.numBottom, h0]
      norm_num
    simp only [TailSystem.legTime, Bool.false_eq_true, if_false]
    linarith
  · simp only [TailSystem.legTime, if_true]
    linarith

/-- **The feet of a mark are a site for a cup.** Let `c` be a mark of `W` whose legs `ℓ₀`
(bottom base) and `ℓ₁` (top base) are bases of different ribbons, and let `G` have the ribbons
of `W` cut along the tails `τ` with a small splicing width, over the bottom of `W` and the
feet, no point of which lies between the two feet of the mark. Then the two feet of the mark
form a site for a cup of `G`, for every cup below some height `z₁`. -/
theorem IsMark.exists_isCupSite {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁)
    (τ : W.TailSystem) {ℓ₀ ℓ₁ : W.graph.Leg} (h₀ : ℓ₀.coupon = c) (h₀' : ℓ₀.top = false)
    (h₁ : ℓ₁.coupon = c) (h₁' : ℓ₁.top = true)
    (hne : (W.graph.legEnd ℓ₀).1 ≠ (W.graph.legEnd ℓ₁).1) (hA : A.IsCentred)
    (hpts : A'.pts = A.pts ∪ τ.feet)
    (hbtw : ∀ a ∈ A'.pts, a.1.1 = 1 / 2 →
      a.1.2 ≤ (τ c).shift + τ.legColumn ℓ₀ ∨ (τ c).shift + τ.legColumn ℓ₁ ≤ a.1.2)
    {G : Diagram A' B} {δ : ℝ} (hδ : 0 < δ)
    (hδ₀ : 2 * δ * τ.legSpeed ℓ₀ ≤ 1 / 3) (hδ₁ : 2 * δ * τ.legSpeed ℓ₁ ≤ 1 / 3)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) :
    ∃ z₁ : ℝ, 0 < z₁ ∧ z₁ < (τ c).margin ∧
      (∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (G.strand r t).2.2 ≤ z₁ → G.framing r t = (1, 0, 0)) ∧
      ∀ z₀ d : ℝ, 0 < z₀ → 0 < d → d ≤ (τ c).halfWidth / 2 → z₀ + d < z₁ →
        G.IsCupSite (hG.ribbon (W.graph.legEnd ℓ₀).1) (hG.ribbon (W.graph.legEnd ℓ₁).1)
          (W.graph.legEnd ℓ₀).2 (W.graph.legEnd ℓ₁).2
          (τ.legSpeed ℓ₀ * τ.cutScale (W.graph.legEnd ℓ₀).1)
          (τ.legSpeed ℓ₁ * τ.cutScale (W.graph.legEnd ℓ₁).1)
          ((τ c).shift + τ.legColumn ℓ₀) ((τ c).shift + τ.legColumn ℓ₁) z₀ z₁ d := by
  have hmg := (τ c).margin_pos
  have hmd := (τ c).margin_lt
  have hw := (τ c).halfWidth_pos
  have hT₀ := hm.le_legTime τ h₀
  have hT₁ := hm.le_legTime τ h₁
  -- the bottom of the cut diagram is centred, so the diagram has a flat collar
  have hA' : A'.IsCentred := by
    intro a ha
    rw [hpts] at ha
    rcases ha with ha | ⟨ℓ, rfl⟩
    · exact hA a ha
    · exact ⟨rfl, rfl⟩
  obtain ⟨δ₁, hcollar, hflat⟩ := G.exists_flat_collar hA'
  refine ⟨min δ₁ ((τ c).margin / 2), lt_min hcollar.pos (by linarith),
    (min_le_right _ _).trans_lt (by linarith),
    fun r t ht hle => hflat r t ht (hle.trans (min_le_left _ _)), fun z₀ d hz₀ hd hd' hlt => ?_⟩
  have hz₁ : min δ₁ ((τ c).margin / 2) < (τ c).margin :=
    (min_le_right _ _).trans_lt (by linarith)
  -- the two ribbons near their feet
  have hvert : ∀ ℓ : W.graph.Leg, ℓ.coupon = c → 2 * δ * τ.legSpeed ℓ ≤ 1 / 3 →
      ∀ z ∈ Icc 0 (min δ₁ ((τ c).margin / 2)),
        G.fromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
            (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z =
          (1 / 2, (τ c).shift + τ.legColumn ℓ, z) ∧
        G.frameFromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
            (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z = (1, 0, 0) := by
    rintro ℓ rfl hδℓ z hz
    have hT := hm.le_legTime τ rfl
    exact τ.fromBottom_of_lt_margin hδ hG ℓ (by linarith [hz.2]) (hz.2.trans_lt hz₁)
  have hscale : ∀ ℓ : W.graph.Leg, ℓ.coupon = c →
      min δ₁ ((τ c).margin / 2) < τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1 := by
    rintro ℓ rfl
    have hT := hm.le_legTime τ rfl
    have h1 := mul_lt_mul_of_pos_left (τ.lead_lt_cutScale ℓ) (τ.legSpeed_pos ℓ)
    rw [τ.legSpeed_mul_lead] at h1
    linarith
  -- the columns, the colours and the directions of the two legs
  obtain ⟨c₀, t₀, i₀⟩ := ℓ₀
  obtain ⟨c₁, t₁, i₁⟩ := ℓ₁
  obtain rfl : c₀ = c := h₀
  obtain rfl : t₀ = false := h₀'
  obtain rfl : c₁ = c₀ := h₁
  obtain rfl : t₁ = true := h₁'
  have hc₀ := hm.legColumn_bottom τ i₀
  have hc₁ := hm.legColumn_top τ i₁
  obtain ⟨b, t, hb, ht, -, -, hcolour, hup⟩ := hm.exists_legs
  have hb' : W.graph.legEnd ⟨c₁, false, i₀⟩ = b := by
    have h : W.graph.legEnd ⟨c₁, false, i₀⟩ ∈ W.graph.legs c₁ false := W.graph.legEnd_mem _
    rw [hb] at h
    exact List.mem_singleton.1 h
  have ht' : W.graph.legEnd ⟨c₁, true, i₁⟩ = t := by
    have h : W.graph.legEnd ⟨c₁, true, i₁⟩ ∈ W.graph.legs c₁ true := W.graph.legEnd_mem _
    rw [ht] at h
    exact List.mem_singleton.1 h
  exact
    { ne := fun h => hne (Fin.cast_injective _ h)
      lt := by rw [hc₀, hc₁]; linarith
      d_pos := hd
      d_le := by rw [hc₀, hc₁]; linarith
      z₀_pos := hz₀
      lt_z₁ := hlt
      lt_c₁ := hscale _ rfl
      lt_c₂ := hscale _ rfl
      collar := ⟨δ₁, min_le_left _ _, hcollar⟩
      strand₁ := fun z hz => (hvert _ rfl hδ₀ z hz).1
      strand₂ := fun z hz => (hvert _ rfl hδ₁ z hz).1
      frame₁ := fun z hz => (hvert _ rfl hδ₀ z hz).2
      frame₂ := fun z hz => (hvert _ rfl hδ₁ z hz).2
      between := hbtw
      colour := by
        rw [τ.colouring_ribbon_legEnd hδ hG hpts _ (by linarith [(τ c₁).depth_pos]),
          τ.colouring_ribbon_legEnd hδ hG hpts _ (by linarith [(τ c₁).depth_pos]), hb', ht']
        exact hcolour
      dir := by
        have e₀ : G.graph.dir (hG.ribbon (W.graph.legEnd ⟨c₁, false, i₀⟩).1) =
            W.graph.dir (W.graph.legEnd ⟨c₁, false, i₀⟩).1 := hG.dir_ribbon _
        have e₁ : G.graph.dir (hG.ribbon (W.graph.legEnd ⟨c₁, true, i₁⟩).1) =
            W.graph.dir (W.graph.legEnd ⟨c₁, true, i₁⟩).1 := hG.dir_ribbon _
        have h : ((b.2 == W.graph.dir b.1) == true) = ((t.2 == W.graph.dir t.1) == false) := hup
        rw [e₀, e₁, hb', ht']
        revert h
        cases W.graph.dir b.1 <;> cases b.2 <;> cases W.graph.dir t.1 <;> cases t.2 <;> simp }

end Diagram

end RibbonGraphB

end
