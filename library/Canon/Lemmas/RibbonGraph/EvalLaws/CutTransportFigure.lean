/-
The ribbons of the diagram with a mark, cut along tails, in the diagram with the ribbon of the
cut run at the rates of its pieces.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.BridgeSplice
import Canon.Lemmas.RibbonGraph.EvalLaws.CutReparam

/-!
# The cut ribbons of the diagram with a mark

Let `x` be a cut of a ribbon diagram `D` without annuli, `x.diagram` the diagram with the mark
inserted at the cut, and `τ` a system of tails of `x.diagram`. Cut `x.diagram` along `τ`, and
cut `x.reparam.diagram`, which has the figure of `D`, along the tails `x.tails τ` of the old
coupons, with the same small splicing width `δ`. Then every jet of a ribbon of the first cut
diagram that is not on the continuations of the two legs of the mark is

* a jet of a ribbon of the second cut diagram, away from the arc of the cut shortened by the
  time `δ` at both ends, or
* a jet of the bridge of the mark, at a height where the bridge is the spliced curve of one of
  the two legs of the mark.

## Main results

* `RibbonGraphB.Diagram.Cut.spliceFigure_legOld`: the spliced curves of the old legs are the
  same in the two diagrams.
* `RibbonGraphB.Diagram.Cut.jetSet_splice_of_legEnd`: before the splice, the jets of the
  spliced curve of a leg of the mark are jets of the ribbon of the cut.
* `RibbonGraphB.Diagram.Cut.figure_cut_subset`: the inclusion of jets.
* `RibbonGraphB.Diagram.Cut.cutStrand_tails_eq_strand`: the ribbon of the cut in the second
  cut diagram, through the ribbon of `D`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-! ### The legs at the bases of the pieces -/

/-- The ribbon of a leg attached at a base of a piece of a ribbon that is not an annulus, in
the time after it has reached the coupon: the ribbon of the diagram, in the parameter of the
piece. -/
theorem legPath_of_legEnd {p : Piece D} (hp : D.graph.annular (x.rib p) = false) {e : Bool}
    {ℓ' : x.diagram.graph.Leg}
    (h : x.diagram.graph.legEnd ℓ' = x.assembly.endMap (p, e)) (t : ℝ) :
    x.diagram.legPath ℓ' t = D.strand (x.rib p) (x.param p (level e + outward e * t)) := by
  rw [legPath, h, x.endMap_of_not_annular hp]
  show x.diagram.strand (x.ribbon p) _ = _
  rw [x.strand_ribbon hp, flipParam_level_add]
  rfl

/-- The framing of the ribbon of a leg attached at a base of a piece. -/
theorem legFramePath_of_legEnd {p : Piece D} (hp : D.graph.annular (x.rib p) = false)
    {e : Bool} {ℓ' : x.diagram.graph.Leg}
    (h : x.diagram.graph.legEnd ℓ' = x.assembly.endMap (p, e)) (t : ℝ) :
    x.diagram.legFramePath ℓ' t =
      D.framing (x.rib p) (x.param p (level e + outward e * t)) := by
  rw [legFramePath, h, x.endMap_of_not_annular hp]
  show x.diagram.framing (x.ribbon p) _ = _
  rw [x.framing_ribbon hp, flipParam_level_add]
  rfl

/-- The velocity of the ribbon of a leg attached at a base of a piece. -/
theorem deriv_legPath_of_legEnd {p : Piece D} (hp : D.graph.annular (x.rib p) = false)
    {e : Bool} {ℓ' : x.diagram.graph.Leg}
    (h : x.diagram.graph.legEnd ℓ' = x.assembly.endMap (p, e)) (t : ℝ) :
    deriv (x.diagram.legPath ℓ') t =
      (x.speed p * outward e) • deriv (D.strand (x.rib p))
        (x.param p (level e + outward e * t)) := by
  have h1 : x.diagram.legPath ℓ' =
      D.strand (x.rib p) ∘ fun t => x.param p (level e + outward e * t) :=
    funext (x.legPath_of_legEnd hp h)
  have h2 : HasDerivAt (D.strand (x.rib p))
      (deriv (D.strand (x.rib p)) (x.param p (level e + outward e * t)))
      (x.param p (level e + outward e * t)) :=
    ((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => x.param p (level e + outward e * t))
      (x.speed p * outward e) t := by
    have h4 : HasDerivAt (fun t : ℝ => level e + outward e * t) (outward e) t := by
      simpa using ((hasDerivAt_id t).const_mul (outward e)).const_add (level e)
    have h5 := (h4.mul_const (x.speed p)).const_add (x.start p)
    rw [mul_comm] at h5
    exact h5
  rw [h1]
  exact (HasDerivAt.scomp t h2 h3).deriv

section Tails

variable (τ : x.diagram.TailSystem) {δ : ℝ}

/-- **Before the splice, the jets of the spliced curve of a leg attached at a base of a piece
are jets of the ribbon of the diagram**, at the parameter of the piece. -/
theorem jetSet_splice_of_legEnd {p : Piece D} (hp : D.graph.annular (x.rib p) = false)
    {e : Bool} {ℓ' : x.diagram.graph.Leg}
    (h : x.diagram.graph.legEnd ℓ' = x.assembly.endMap (p, e)) (hδ : 0 < δ) {t : ℝ}
    (ht : t < δ) :
    jetSet (τ.splice δ ℓ') (τ.spliceFrame δ ℓ')
        (outward (x.diagram.graph.dir (x.diagram.graph.legEnd ℓ').1) *
          outward (x.diagram.graph.legEnd ℓ').2)
        (x.diagram.colouring.ribbon (x.diagram.graph.legEnd ℓ').1) t =
      jetSet (D.strand (x.rib p)) (D.framing (x.rib p)) (outward (D.graph.dir (x.rib p)))
        (D.colouring.ribbon (x.rib p)) (x.param p (level e + outward e * t)) := by
  have hsign : outward (x.diagram.graph.dir (x.diagram.graph.legEnd ℓ').1) *
      outward (x.diagram.graph.legEnd ℓ').2 * outward e = outward (D.graph.dir (x.rib p)) := by
    rw [h, x.endMap_of_not_annular hp]
    show outward (x.diagram.graph.dir (x.ribbon p)) * outward (xor e (x.flipped p)) *
      outward e = _
    rw [x.dir_ribbon_of_len (x.len_chainOf hp)]
    cases D.graph.dir (x.rib p) <;> cases e <;> cases x.flipped p <;> simp [outward]
  have hcol : x.diagram.colouring.ribbon (x.diagram.graph.legEnd ℓ').1 =
      D.colouring.ribbon (x.rib p) := by
    rw [h, x.endMap_of_not_annular hp]
    exact x.colour_ribbon_of_len (x.len_chainOf hp)
  have hj := jetSet_eq_of_deriv_eq (k := x.speed p) (σ := outward e)
    (ε := outward (x.diagram.graph.dir (x.diagram.graph.legEnd ℓ').1) *
      outward (x.diagram.graph.legEnd ℓ').2)
    (x.diagram.colouring.ribbon (x.diagram.graph.legEnd ℓ').1)
    (show τ.splice δ ℓ' t = D.strand (x.rib p) (x.param p (level e + outward e * t)) by
      rw [τ.splice_of_le hδ ℓ' ht.le, x.legPath_of_legEnd hp h])
    (show τ.spliceFrame δ ℓ' t = D.framing (x.rib p) (x.param p (level e + outward e * t)) by
      rw [τ.spliceFrame_of_le hδ ℓ' ht.le, x.legFramePath_of_legEnd hp h])
    (by rw [τ.deriv_splice_of_lt hδ ℓ' ht, x.deriv_legPath_of_legEnd hp h])
    (x.speed_pos p) (outward_mul_self e)
  rw [hsign] at hj
  rw [hj, hcol]

/-- The base attached to the bottom base of the mark is the end of the piece before the arc or
the start of the piece after the arc. -/
theorem zbot_eq : x.zbot = (x.fore, true) ∨ x.zbot = (x.aft, false) := by
  unfold zbot
  cases x.up <;> simp

/-- The base attached to the top base of the mark is the end of the piece before the arc or
the start of the piece after the arc. -/
theorem ztop_eq : x.ztop = (x.fore, true) ∨ x.ztop = (x.aft, false) := by
  unfold ztop
  cases x.up <;> simp

/-- **Before the splice, the jets of the spliced curve of a leg of the mark are jets of the
ribbons of the diagram**, at points outside the arc of the cut shortened by the time `δ` at
both ends. -/
theorem mem_figure_of_mem_jetSet_splice (hr : D.graph.annular x.r = false)
    {z₀ : Piece D × Bool} (hz₀ : z₀ = (x.fore, true) ∨ z₀ = (x.aft, false))
    {ℓ' : x.diagram.graph.Leg} (h : x.diagram.graph.legEnd ℓ' = x.assembly.endMap z₀)
    (hδ : 0 < δ) (hδ' : δ ≤ x.hi - x.lo) {t : ℝ} (ht0 : 0 < t) (ht : t < δ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ jetSet (τ.splice δ ℓ') (τ.spliceFrame δ ℓ')
      (outward (x.diagram.graph.dir (x.diagram.graph.legEnd ℓ').1) *
        outward (x.diagram.graph.legEnd ℓ').2)
      (x.diagram.colouring.ribbon (x.diagram.graph.legEnd ℓ').1) t) :
    z ∈ D.figure.1 ∧ z.1 ∉ D.strand x.r ''
      Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) := by
  have hb := x.base_of_not_annular hr
  have ha := x.apex_of_not_annular hr
  have hlo := x.lo_pos
  have hlh := x.lo_lt_hi
  have hh1 := x.hi_lt_one
  rw [hb, ha, sub_zero]
  -- the parameter of the ribbon of the cut at the time `t`
  have key : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → (u ≤ x.lo + δ * x.lo ∨ x.hi - δ * (1 - x.hi) ≤ u) →
      z ∈ jetSet (D.strand x.r) (D.framing x.r) (outward (D.graph.dir x.r))
        (D.colouring.ribbon x.r) u →
      z ∈ D.figure.1 ∧ z.1 ∉ D.strand x.r ''
        Ioo (x.lo + δ * x.lo) (x.hi - δ * (1 - x.hi)) := by
    intro u hu hout hzu
    refine ⟨D.mem_figure_fst_iff.2 ⟨x.r, u, hu, hzu⟩, ?_⟩
    rintro ⟨w, hw, hwz⟩
    obtain ⟨a, -, b, -, c, rfl⟩ := hzu
    have hw01 : w ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
    rcases (D.strand_injective x.r x.r w u hw01 hu hwz).2 with e | ⟨e, -⟩
    · rcases hout with hout | hout
      · linarith [hw.1]
      · linarith [hw.2]
    · rw [hr] at e
      exact absurd e (by simp)
  rcases hz₀ with rfl | rfl
  · rw [x.jetSet_splice_of_legEnd τ (p := x.fore) hr h hδ ht] at hz
    have hu : x.param x.fore (level true + outward true * t) = x.lo + t * x.lo := by
      rw [param_fore, hb]
      simp only [level, outward, if_true]
      ring
    rw [hu] at hz
    exact key _ ⟨by nlinarith, by nlinarith⟩ (Or.inl (by nlinarith)) hz
  · rw [x.jetSet_splice_of_legEnd τ (p := x.aft) hr h hδ ht] at hz
    have hu : x.param x.aft (level false + outward false * t) = x.hi - t * (1 - x.hi) := by
      rw [param_aft, ha]
      simp only [level, outward, Bool.false_eq_true, if_false]
      ring
    rw [hu] at hz
    exact key _ ⟨by nlinarith, by nlinarith⟩ (Or.inr (by nlinarith)) hz

/-! ### The old legs -/

/-- **The spliced curves of the old legs** are the same, as sets of jets, in the diagram with
the mark and in the diagram with the ribbon of the cut run at the rates of its pieces, for a
splicing width below `1 / 6`. -/
theorem spliceFigure_legOld (hδ : 0 < δ) (h2 : 2 * δ < 1 / 3) (ℓ : D.graph.Leg) :
    τ.spliceFigure δ (x.legOld ℓ) = (x.tails τ).spliceFigure δ ℓ := by
  have hb := D.graph.annular_legEnd ℓ
  refine TailSystem.spliceFigure_congr
    (fun t ht => x.splice_legOld_eq τ ℓ hδ h2 (by linarith))
    (fun t ht => x.spliceFrame_legOld_eq τ ℓ hδ h2 (by linarith)) (x.lead_legOld_eq τ ℓ) ?_ ?_
  · rw [x.legEnd_legOld]
    exact x.colour_baseMap _
  · rw [x.legEnd_legOld]
    have key : ∀ a b c d : Bool, ((b == a) == true) = ((d == c) == true) →
        outward a * outward b = outward c * outward d := by
      intro a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> simp [outward]
    exact key _ _ _ _ (x.upward_baseMap hb true)

/-! ### The mark -/

/-- The size of the turn of the continuation of the bottom leg of the mark. -/
theorem turnSize_coupon : (τ x.coupon).turnSize = 1 / 12 := by
  simp only [Tail.turnSize, Tail.numBottom, x.length_legs_coupon]
  norm_num

/-- The two ribbons attached to the mark pass it in the same direction. -/
theorem dir_legEnd_legBot :
    (x.diagram.graph.dir (x.diagram.graph.legEnd x.legBot).1 ==
        (x.diagram.graph.legEnd x.legBot).2) =
      !(x.diagram.graph.dir (x.diagram.graph.legEnd x.legTop).1 ==
        (x.diagram.graph.legEnd x.legTop).2) := by
  have key : ∀ d₀ e₀ d₁ e₁ zb zt d : Bool, ((e₀ == d₀) == true) = ((zb == d) == true) →
      ((e₁ == d₁) == true) = ((zt == d) == true) → zb = !zt → (d₀ == e₀) = !(d₁ == e₁) := by
    decide
  have hz : x.zbot.2 = !x.ztop.2 := by
    unfold zbot ztop
    cases x.up <;> rfl
  have h₀ := x.upward_endMap_zbot true
  have h₁ := x.upward_endMap_ztop true
  rw [← x.legEnd_legBot] at h₀
  rw [← x.legEnd_legTop] at h₁
  exact key _ _ _ _ _ _ _ h₀ h₁ hz

/-- The two ribbons attached to the mark have the same colour. -/
theorem colour_legEnd_legTop :
    x.diagram.colouring.ribbon (x.diagram.graph.legEnd x.legTop).1 =
      x.diagram.colouring.ribbon (x.diagram.graph.legEnd x.legBot).1 := by
  rw [x.legEnd_legTop, x.legEnd_legBot, x.colour_endMap_ztop, x.colour_endMap_zbot]

/-- **The ribbon of the cut in the second cut diagram**: at the parameters of the ribbon of
`x.reparam.diagram` it is the ribbon of the diagram, in the parameter changed by the rates of
the two pieces. -/
theorem cutStrand_tails_eq_strand (hδ : 0 < δ) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : (x.tails τ).cutParam r s ∈ Icc (0 : ℝ) 1) :
    (x.tails τ).cutStrand δ r s =
        D.strand r (rescaleParam (x.rateAt (r, false)) (x.rateAt (r, true))
          ((x.tails τ).cutParam r s)) ∧
      (x.tails τ).cutFraming δ r s =
        D.framing r (rescaleParam (x.rateAt (r, false)) (x.rateAt (r, true))
          ((x.tails τ).cutParam r s)) :=
  ⟨(x.tails τ).cutPath_eq_strand hδ r (by linarith [hs.1]) (by linarith [hs.2]),
    (x.tails τ).cutFramePath_eq_framing hδ r (by linarith [hs.1]) (by linarith [hs.2])⟩

end Tails

/-! ### The inclusion of jets -/

/-- **The cut ribbons of the diagram with the mark.** Let `D` and `x.diagram` have no annuli.
For every small splicing width `δ`, let `G` have the ribbons of `x.diagram` cut along `τ`, and
`E` the ribbons of `x.reparam.diagram` cut along `x.tails τ`, over the bottom of `D` and the
respective feet. Then every jet of a ribbon of `G` that is not on the continuations of the two
legs of the mark after the splice is a jet of a ribbon of `E` outside the arc of the cut
shortened by the time `δ` at both ends, or a jet of the bridge of the mark at a height where
the bridge is the splice of a leg of the mark. -/
theorem figure_cut_subset (hD : ∀ r, D.graph.annular r = false)
    (hW : ∀ r, x.diagram.graph.annular r = false) (τ : x.diagram.TailSystem) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' A'' : Boundary C} (G : Diagram A' B)
      (E : Diagram A'' B), A'.pts = A.pts ∪ τ.feet → A''.pts = A.pts ∪ (x.tails τ).feet →
      G.HasStrands x.diagram.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) →
      E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ) →
      ∀ z ∈ G.figure.1, z.1 ∉ τ.cont x.legBot '' Ioc (2 * δ) (τ.lead x.legBot) →
        z.1 ∉ τ.cont x.legTop '' Ioc (2 * δ) (τ.lead x.legTop) →
        (z ∈ E.figure.1 ∧ z.1 ∉ D.strand x.r ''
            Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi))) ∨
          ∃ η ∈ Icc (δ * τ.legSpeed x.legBot) (2 * δ * τ.legSpeed x.legBot) ∪
              Icc (1 - 2 * δ * τ.legSpeed x.legTop) (1 - δ * τ.legSpeed x.legTop),
            z ∈ τ.bridgeJets δ x.legBot x.legTop η := by
  have hr := hD x.r
  have hsp₀ := τ.legSpeed_pos x.legBot
  have hsp₁ := τ.legSpeed_pos x.legTop
  have hlh := x.lo_lt_hi
  obtain ⟨δ₁, hδ₁, hlead⟩ := τ.exists_pos_forall_le_lead
  refine ⟨min δ₁ (min (1 / 12) (min (1 / (24 * τ.legSpeed x.legBot))
    (min (1 / (6 * τ.legSpeed x.legTop)) (x.hi - x.lo)))),
    lt_min hδ₁ (lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (by linarith)))), ?_⟩
  intro δ hδI A' A'' G E hA' hA'' hG hE z hz hbot htop
  obtain ⟨hδ, hδlt⟩ := hδI
  have h1 : δ < δ₁ := hδlt.trans_le (min_le_left _ _)
  have hδlt' := hδlt.trans_le (min_le_right _ _)
  have h2 : δ < 1 / 12 := hδlt'.trans_le (min_le_left _ _)
  have hδlt'' := hδlt'.trans_le (min_le_right _ _)
  have h3 : δ * (24 * τ.legSpeed x.legBot) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (hδlt''.trans_le (min_le_left _ _))
  have hδlt''' := hδlt''.trans_le (min_le_right _ _)
  have h4 : δ * (6 * τ.legSpeed x.legTop) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (hδlt'''.trans_le (min_le_left _ _))
  have h5 : δ < x.hi - x.lo := hδlt'''.trans_le (min_le_right _ _)
  -- the colours and the ribbons of the two cut diagrams
  have hGcol : ∀ r, G.colouring.ribbon (hG.ribbon r) = x.diagram.colouring.ribbon r :=
    fun r => τ.colouring_ribbon_of_hasStrands hδ hG hA' (fun ℓ => by linarith [hlead ℓ]) (hW r)
  have hEcol : ∀ r, E.colouring.ribbon (hE.ribbon r) = x.reparam.diagram.colouring.ribbon r :=
    fun r => (x.tails τ).colouring_ribbon_of_hasStrands hδ hE hA''
      (fun ℓ => by
        have e : (x.tails τ).lead ℓ = τ.lead (x.legOld ℓ) := (x.lead_legOld_eq τ ℓ).symm
        linarith [hlead (x.legOld ℓ)]) (hD r)
  have hEfig := (x.tails τ).figure_fst_of_hasStrands hδ hE hEcol
  have hDfig : x.reparam.diagram.figure.1 = D.figure.1 := congrArg Prod.fst x.figure_reparam
  have hwin : Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) ⊆
      Ioo x.lo x.hi := by
    intro w hw
    have hb := x.base_lt_lo
    have ha := x.hi_lt_apex
    exact ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
  -- the bridge where it is the splice of a leg of the mark
  have hbridge₀ : ∀ t, t ≤ 2 * δ →
      jetSet (τ.splice δ x.legBot) (τ.spliceFrame δ x.legBot)
          (outward (x.diagram.graph.dir (x.diagram.graph.legEnd x.legBot).1) *
            outward (x.diagram.graph.legEnd x.legBot).2)
          (x.diagram.colouring.ribbon (x.diagram.graph.legEnd x.legBot).1) t =
        τ.bridgeJets δ x.legBot x.legTop (τ.legSpeed x.legBot * t) := by
    intro t ht
    have ht' : τ.legSpeed x.legBot * t ≤ τ.legSpeed x.legBot * (2 * δ) :=
      mul_le_mul_of_nonneg_left ht hsp₀.le
    have hb1 : τ.legSpeed x.legBot * t < (τ x.coupon).turnSize := by
      rw [x.turnSize_coupon]
      linarith
    have hb2 : τ.legSpeed x.legBot * t < 1 - 2 * δ * τ.legSpeed x.legTop := by linarith
    exact τ.jetSet_splice_eq_bridgeJets_bottom (c := x.coupon) x.legBot.idx x.legTop.idx hδ
      hb1 hb2
  have hbridge₁ : ∀ t, t ≤ 2 * δ →
      jetSet (τ.splice δ x.legTop) (τ.spliceFrame δ x.legTop)
          (outward (x.diagram.graph.dir (x.diagram.graph.legEnd x.legTop).1) *
            outward (x.diagram.graph.legEnd x.legTop).2)
          (x.diagram.colouring.ribbon (x.diagram.graph.legEnd x.legTop).1) t =
        τ.bridgeJets δ x.legBot x.legTop (1 - τ.legSpeed x.legTop * t) := by
    intro t ht
    have ht' : τ.legSpeed x.legTop * t ≤ τ.legSpeed x.legTop * (2 * δ) :=
      mul_le_mul_of_nonneg_left ht hsp₁.le
    have hb1 : τ.legSpeed x.legTop * t < 1 / 3 := by linarith
    have hb2 : 2 * δ * τ.legSpeed x.legBot < 1 - τ.legSpeed x.legTop * t := by linarith
    exact τ.jetSet_splice_eq_bridgeJets_top (c := x.coupon) x.legBot.idx x.legTop.idx hδ
      hb1 hb2 x.dir_legEnd_legBot x.colour_legEnd_legTop
  rw [τ.figure_fst_of_hasStrands hδ hG hGcol] at hz
  rcases hz with hz | hz
  · rw [x.figure_diagram_fst] at hz
    exact Or.inl ⟨by rw [hEfig, hDfig]; exact Or.inl hz.1, fun h => hz.2 (image_mono hwin h)⟩
  · obtain ⟨ℓ', hz⟩ := mem_iUnion.1 hz
    rcases x.leg_cases ℓ' with rfl | rfl | ⟨ℓ, rfl⟩
    · obtain ⟨t, ht, hz⟩ := τ.mem_spliceFigure_iff.1 hz
      rcases lt_or_ge t δ with htδ | htδ
      · obtain ⟨hf, hw⟩ := x.mem_figure_of_mem_jetSet_splice τ hr x.zbot_eq x.legEnd_legBot hδ
          h5.le ht.1 htδ hz
        exact Or.inl ⟨by rw [hEfig, hDfig]; exact Or.inl hf, hw⟩
      · rcases le_or_gt t (2 * δ) with ht2 | ht2
        · refine Or.inr ⟨τ.legSpeed x.legBot * t, Or.inl ⟨by nlinarith, by nlinarith⟩, ?_⟩
          rw [← hbridge₀ t ht2]
          exact hz
        · have hzt : τ.cont x.legBot t = z.1 := by
            obtain ⟨a, -, b, -, c, rfl⟩ := hz
            exact (τ.splice_of_ge hδ _ ht2.le).symm
          exact absurd ⟨t, ⟨ht2, ht.2⟩, hzt⟩ hbot
    · obtain ⟨t, ht, hz⟩ := τ.mem_spliceFigure_iff.1 hz
      rcases lt_or_ge t δ with htδ | htδ
      · obtain ⟨hf, hw⟩ := x.mem_figure_of_mem_jetSet_splice τ hr x.ztop_eq x.legEnd_legTop hδ
          h5.le ht.1 htδ hz
        exact Or.inl ⟨by rw [hEfig, hDfig]; exact Or.inl hf, hw⟩
      · rcases le_or_gt t (2 * δ) with ht2 | ht2
        · refine Or.inr ⟨1 - τ.legSpeed x.legTop * t, Or.inr ⟨by nlinarith, by nlinarith⟩, ?_⟩
          rw [← hbridge₁ t ht2]
          exact hz
        · have hzt : τ.cont x.legTop t = z.1 := by
            obtain ⟨a, -, b, -, c, rfl⟩ := hz
            exact (τ.splice_of_ge hδ _ ht2.le).symm
          exact absurd ⟨t, ⟨ht2, ht.2⟩, hzt⟩ htop
    · rw [x.spliceFigure_legOld τ hδ (by linarith) ℓ] at hz
      refine Or.inl ⟨by rw [hEfig]; exact Or.inr (mem_iUnion.2 ⟨ℓ, hz⟩), ?_⟩
      obtain ⟨t, ht, hzt⟩ := TailSystem.exists_of_mem_spliceFigure hz
      rintro ⟨w, hw, hwz⟩
      have hw01 : w ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(hwin hw).1, x.lo_pos], by linarith [(hwin hw).2, x.hi_lt_one]⟩
      obtain ⟨v, hv, hvw⟩ := (x.reparam.bijOn x.r).surjOn hw01
      have hstr : x.reparam.diagram.strand x.r v = D.strand x.r w := by
        rw [← hvw]
        exact x.reparam.strand_eq x.r v hv
      exact (x.tails τ).splice_ne_strand_of_hasStrands hδ hE ℓ ht x.r hv
        (by rw [← hzt, hstr, hwz])

end Cut

end Diagram

end RibbonGraphB

end
