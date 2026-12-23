/-
The junction of a chord of a cut with the two legs of its mark, as strands.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordJunctionData
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordLoc
import Canon.Lemmas.RibbonGraph.EvalLaws.CutAnnular
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionStrands
import Canon.Lemmas.RibbonGraph.TailIndep.EventDip

/-!
# The junction of a chord, as strands

Let `x` be a cut of a ribbon diagram `D` without annular ribbons whose arc is a chord of its
square, and `τ` a clear system of tails of the diagram with the mark inserted at the cut. In a
diagram `E` made of the ribbons of `D` cut along the old tails, the arc of the ribbon of the cut
still crosses the square of the mark. For all small widths, the arc can be moved, by an isotopy
that fixes the ends, to the bridge between the two legs of the mark; the new ribbon is described
explicitly.

* `RibbonGraphB.Diagram.Cut.exists_bridgeStrands_of_isJunctionOf`: the statement for a junction
  matched with the two legs of the mark.
* `RibbonGraphB.Diagram.Cut.exists_bridgeStrands`: the junction of a chord, as strands.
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

/-- **The junction of a chord, as strands, from a junction matched with the two legs of the
mark.** Let `J` be a junction matched with the two legs of the mark of the cut `x`, whose arc is
the arc of the cut run from the bottom base to the top base of the square. Then for all small
widths `δ` and every diagram `E` without coupons whose ribbons are the ribbons of the diagram
cut along the old tails, there is a diagram `F` with the graph of `E`, the same class of
tangles and the same ribbons and colours, except that the ribbon of the cut is replaced by a
curve `g` framed by `f` with the following properties. Off the open window of the junction, in
the parameter of the ribbon of the cut, `g` and `f` agree with the old ribbon and framing, and
`g` with the old ribbon to first order. On the arc, `g` is the bridge of width `δ` between the
two legs of the mark run at a smooth height `φ`, framed by the framing of the bridge; the height
increases along the ribbon exactly if the cut leads upwards, and takes every height of the
bridge between its two splices at a parameter strictly inside the arc. -/
theorem exists_bridgeStrands_of_isJunctionOf (hD : ∀ r, D.graph.annular r = false)
    (τ : x.diagram.TailSystem) (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare) (hB : B.IsCentred)
    {J : ArcJunction} (hJ : J.IsJunctionOf τ x.legBot x.legTop) (hlo : J.lo = x.lo)
    (hhi : J.hi = x.hi) (hbl : J.botLen = x.botRate) (htl : J.topLen = x.topRate)
    (hγ : ∀ v, J.γ v = D.strand x.r (if x.up then v else x.lo + x.hi - v))
    (hν : ∀ v, J.ν v = D.framing x.r (if x.up then v else x.lo + x.hi - v)) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (hA' : A'.IsCentred)
      (E : Diagram A' B) (h0 : E.graph.coupons = 0)
      (hE : E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ)),
      ∃ (F : Diagram A' B) (g f : ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ)
        (h : F.HasStrands E.graph (Function.update E.strand (hE.ribbon x.r) g)
          (Function.update E.framing (hE.ribbon x.r) f)) (h0' : F.graph.coupons = 0),
        (∀ r, F.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
        F.tangleClass h0' hA' hB = E.tangleClass h0 hA' hB ∧
        (∀ s, x.cutArcParam τ s ∉
            Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) →
          g s = E.strand (hE.ribbon x.r) s ∧ deriv g s = deriv (E.strand (hE.ribbon x.r)) s ∧
            f s = E.framing (hE.ribbon x.r) s) ∧
        ContDiff ℝ ∞ φ ∧ (∀ s, 0 < outward x.up * deriv φ s) ∧
        (∀ s, x.cutArcParam τ s ∈ Icc x.lo x.hi →
          g s = τ.bridge δ x.legBot x.legTop (φ s) ∧
            f s = τ.bridgeFrame δ x.legBot x.legTop (φ s)) ∧
        ∀ η ∈ Icc (δ * τ.legSpeed x.legBot) (1 - δ * τ.legSpeed x.legTop),
          ∃ s ∈ Ioo (0 : ℝ) 1, x.cutArcParam τ s ∈ Ioo x.lo x.hi ∧ φ s = η := by
  have hlo0 := x.lo_pos
  have hhi1 := x.hi_lt_one
  have hlh := x.lo_lt_hi
  -- the reflection of the arc that runs it from the bottom base to the top base
  set a : ℝ → ℝ := fun v => if x.up then v else x.lo + x.hi - v with ha
  have haa : ∀ v, a (a v) = v := by
    intro v
    simp only [ha]
    split_ifs <;> ring
  have haff : ∀ v, a v = (if x.up then 0 else x.lo + x.hi) + outward x.up * v := by
    intro v
    simp only [ha, outward]
    split_ifs <;> ring
  have haIcc : ∀ {c : ℝ} {v : ℝ}, a v ∈ Icc (x.lo - c) (x.hi + c) ↔
      v ∈ Icc (x.lo - c) (x.hi + c) := by
    intro c v
    simp only [ha]
    split_ifs
    · exact Iff.rfl
    · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- the margin of the arc
  have hη₀ : 0 < min x.lo (1 - x.hi) / 2 := div_pos (lt_min hlo0 (by linarith)) two_pos
  obtain ⟨η, hη, hηle, hcore⟩ := hJ.exists_bridgeStrands hη₀
  have hη1 : η ≤ x.lo / 2 := hηle.trans (by
    have := min_le_left x.lo (1 - x.hi)
    linarith)
  have hη2 : η ≤ (1 - x.hi) / 2 := hηle.trans (by
    have := min_le_right x.lo (1 - x.hi)
    linarith)
  obtain ⟨ε, hε, δ₁, hδ₁, hloc⟩ := x.exists_forall_strand_cut_loc τ hτ hoff hη
  obtain ⟨δ₂, hδ₂, hcore'⟩ := hcore ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ A' hA' E h0 hE => ?_⟩
  obtain ⟨hδ0, hδlt⟩ := hδ
  have hmono := x.strictMono_cutArcParam τ
  -- the window of the parameters of the ribbon
  obtain ⟨sa, hsa, hsaθ⟩ := x.exists_cutArcParam_eq τ (θ := (x.lo - η) / 2)
    ⟨by linarith, by linarith⟩
  obtain ⟨sb, hsb, hsbθ⟩ := x.exists_cutArcParam_eq τ (θ := (x.hi + η + 1) / 2)
    ⟨by linarith, by linarith⟩
  have hwinθ : ∀ s, x.cutArcParam τ s ∈ Icc (x.lo - η) (x.hi + η) → s ∈ Ioo sa sb := by
    intro s hs
    constructor
    · rw [← hmono.lt_iff_lt, hsaθ]
      linarith [hs.1]
    · rw [← hmono.lt_iff_lt, hsbθ]
      linarith [hs.2]
  have hθ01 : ∀ s ∈ Icc sa sb, x.cutArcParam τ s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have h1 := hmono.monotone hs.1
    have h2 := hmono.monotone hs.2
    rw [hsaθ] at h1
    rw [hsbθ] at h2
    exact ⟨by linarith, by linarith⟩
  -- the change of parameter
  have hw : ContDiff ℝ ∞ fun s => a (x.cutArcParam τ s) := by
    have e : (fun s => a (x.cutArcParam τ s)) =
        fun s => (if x.up then 0 else x.lo + x.hi) + outward x.up * x.cutArcParam τ s :=
      funext fun s => haff _
    rw [e]
    exact contDiff_const.add (contDiff_const.mul (x.contDiff_cutArcParam τ))
  have hwd : ∀ s, HasDerivAt (fun s => a (x.cutArcParam τ s))
      (outward x.up * deriv (x.cutArcParam τ) s) s := by
    intro s
    have e : (fun s => a (x.cutArcParam τ s)) =
        fun s => (if x.up then 0 else x.lo + x.hi) + outward x.up * x.cutArcParam τ s :=
      funext fun s => haff _
    rw [e]
    exact ((((x.contDiff_cutArcParam τ).differentiable (by simp) s).hasDerivAt).const_mul
      (outward x.up)).const_add _
  have hout : outward x.up ≠ 0 := by
    unfold outward
    split_ifs <;> norm_num
  have hρ : E.graph.annular (hE.ribbon x.r) = false :=
    hE.annular_eq_false_of_cut (fun r => hD r) _
  -- the chart of the junction on the unit square is the square of the cut
  have hK : ∀ q ∈ unitSquare, J.K q = x.square q := by
    intro q hq
    rw [hJ.chart, (τ x.legBot.coupon).chart_eq q (by
      have := (τ x.legBot.coupon).margin_pos
      have := hq.2.1
      linarith)]
    exact congrFun x.plaque_coupon q
  obtain ⟨F, g, f, hF, hcol, hiso, hoffw, hon⟩ := hcore' δ ⟨hδ0, hδlt.trans_le (min_le_right _ _)⟩
    hA' hB E h0 (hE.ribbon x.r) hρ hw hsa.1 hsb.2
    (fun s hs => by
      rw [hγ, hν]
      show _ = D.strand x.r (a (a (x.cutArcParam τ s))) ∧
        _ = D.framing x.r (a (a (x.cutArcParam τ s)))
      rw [haa]
      exact x.strand_cut_of_mem τ hδ0 hE (hθ01 s hs))
    (fun s _ => by
      rw [(hwd s).deriv]
      exact mul_ne_zero hout (x.deriv_cutArcParam_pos τ s).ne')
    (fun s _ s' _ h => by
      have h' := congrArg a h
      simp only [haa] at h'
      exact hmono.injective h')
    (fun s hs => by
      rw [hlo, hhi] at hs
      exact hwinθ s (haIcc.1 hs))
    (fun r s hs h => by
      obtain ⟨r', rfl⟩ := hE.exists_ribbon_eq r
      have key := hloc δ ⟨hδ0, hδlt.trans_le (min_le_left _ _)⟩ E hE r' s hs (by
        rcases h with ⟨q, hq, hq'⟩ | h | h
        · exact Or.inl ⟨q, hq, by rw [← hK q hq]; exact hq'⟩
        · rw [hγ, hlo] at h
          by_cases hu : x.up
          · rw [if_pos hu] at h
            exact Or.inr (Or.inl h)
          · rw [if_neg hu] at h
            exact Or.inr (Or.inr (by
              have e : x.lo + x.hi - x.lo = x.hi := by ring
              rwa [e] at h))
        · rw [hγ, hhi] at h
          by_cases hu : x.up
          · rw [if_pos hu] at h
            exact Or.inr (Or.inr h)
          · rw [if_neg hu] at h
            exact Or.inr (Or.inl (by
              have e : x.lo + x.hi - x.hi = x.lo := by ring
              rwa [e] at h)))
      refine ⟨by rw [key.1], ?_⟩
      rw [hlo, hhi]
      exact haIcc.2 key.2)
  have h0' : F.graph.coupons = 0 := by
    rw [hF.1]
    exact h0
  refine ⟨F, g, f, fun s => J.H (a (x.cutArcParam τ s)), hF, h0', hcol,
    (tangleClass_eq_of_forall_fixedEndIsotopic rfl hF.1 h0 h0' hA' hB hiso).symm,
    fun s hs => hoffw s fun hmem => hs ?_, J.contDiff_H.comp hw, fun s => ?_, fun s hs => ?_,
    fun η' hη' => ?_⟩
  · -- the window, in the parameter of the ribbon of the cut
    rw [hlo, hhi, hbl, htl] at hmem
    unfold botRate topRate at hmem
    simp only [ha] at hmem
    by_cases hu : x.up
    · simp only [hu, if_true] at hmem
      exact hmem
    · simp only [hu, Bool.false_eq_true, if_false] at hmem
      constructor
      · linarith [hmem.2]
      · linarith [hmem.1]
  · -- the sense of the height
    have hH : HasDerivAt J.H (deriv J.H (a (x.cutArcParam τ s))) (a (x.cutArcParam τ s)) :=
      (J.contDiff_H.differentiable (by simp) _).hasDerivAt
    have hc : HasDerivAt (fun s => J.H (a (x.cutArcParam τ s)))
        (deriv J.H (a (x.cutArcParam τ s)) * (outward x.up * deriv (x.cutArcParam τ) s)) s :=
      hH.comp s (hwd s)
    rw [hc.deriv]
    have h1 := J.deriv_H_pos (a (x.cutArcParam τ s))
    have h2 := x.deriv_cutArcParam_pos τ s
    have h3 := outward_mul_self x.up
    have e : outward x.up * (deriv J.H (a (x.cutArcParam τ s)) *
        (outward x.up * deriv (x.cutArcParam τ) s)) =
        deriv J.H (a (x.cutArcParam τ s)) * deriv (x.cutArcParam τ) s := by
      linear_combination (deriv J.H (a (x.cutArcParam τ s)) * deriv (x.cutArcParam τ) s) * h3
    rw [e]
    exact mul_pos h1 h2
  · -- on the arc
    exact hon s (Ioo_subset_Icc_self (hwinθ s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  · -- every height of the bridge is taken inside the arc
    have hsp0 := τ.legSpeed_pos x.legBot
    have hsp1 := τ.legSpeed_pos x.legTop
    obtain ⟨v, hv, hHv⟩ := J.exists_H_eq (η := η')
      ⟨lt_of_lt_of_le (mul_pos hδ0 hsp0) hη'.1,
        lt_of_le_of_lt hη'.2 (by linarith [mul_pos hδ0 hsp1])⟩
    rw [hlo, hhi] at hv
    have hav : a v ∈ Ioo x.lo x.hi := by
      simp only [ha]
      split_ifs
      · exact hv
      · exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
    obtain ⟨s, hs, hsθ⟩ := x.exists_cutArcParam_eq τ (θ := a v)
      ⟨by linarith [hav.1], by linarith [hav.2]⟩
    refine ⟨s, hs, by rw [hsθ]; exact hav, ?_⟩
    show J.H (a (x.cutArcParam τ s)) = η'
    rw [hsθ, haa, hHv]

/-- **The junction of a chord, as strands.** Let the arc of the cut `x` of a diagram without
annular ribbons be a chord of its square, and let `τ` be a clear system of tails of the diagram
with the mark whose bands do not meet the squares of the coupons below the bases. Then for all
small widths `δ` and every diagram `E` without coupons whose ribbons are the ribbons of the
diagram cut along the old tails, there is a diagram `F` with the graph of `E`, the same class of
tangles and the same ribbons and colours, except that the ribbon of the cut is replaced by a
curve `g` framed by `f`: off the open window of the junction `g` and `f` agree with the old
ribbon and framing, `g` to first order; on the arc `g` is the bridge of width `δ` between the
two legs of the mark run at a smooth height `φ`, framed by the framing of the bridge, where `φ`
increases along the ribbon exactly if the cut leads upwards and takes every height of the
bridge between its two splices at a parameter strictly inside the arc. -/
theorem exists_bridgeStrands (hx : x.IsChord) (hD : ∀ r, D.graph.annular r = false)
    (τ : x.diagram.TailSystem) (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare) (hB : B.IsCentred) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (hA' : A'.IsCentred)
      (E : Diagram A' B) (h0 : E.graph.coupons = 0)
      (hE : E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ)),
      ∃ (F : Diagram A' B) (g f : ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ)
        (h : F.HasStrands E.graph (Function.update E.strand (hE.ribbon x.r) g)
          (Function.update E.framing (hE.ribbon x.r) f)) (h0' : F.graph.coupons = 0),
        (∀ r, F.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
        F.tangleClass h0' hA' hB = E.tangleClass h0 hA' hB ∧
        (∀ s, x.cutArcParam τ s ∉
            Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) →
          g s = E.strand (hE.ribbon x.r) s ∧ deriv g s = deriv (E.strand (hE.ribbon x.r)) s ∧
            f s = E.framing (hE.ribbon x.r) s) ∧
        ContDiff ℝ ∞ φ ∧ (∀ s, 0 < outward x.up * deriv φ s) ∧
        (∀ s, x.cutArcParam τ s ∈ Icc x.lo x.hi →
          g s = τ.bridge δ x.legBot x.legTop (φ s) ∧
            f s = τ.bridgeFrame δ x.legBot x.legTop (φ s)) ∧
        ∀ η ∈ Icc (δ * τ.legSpeed x.legBot) (1 - δ * τ.legSpeed x.legTop),
          ∃ s ∈ Ioo (0 : ℝ) 1, x.cutArcParam τ s ∈ Ioo x.lo x.hi ∧ φ s = η := by
  obtain ⟨J, hJ, -, -, -, hlo, hhi, hbot, htop, hγ, hν⟩ :=
    IsChord.exists_arcJunction x hx (hD x.r) τ
  exact x.exists_bridgeStrands_of_isJunctionOf hD τ hτ hoff hB hJ hlo hhi hbot htop
    (fun v => by rw [hγ]; rfl) (fun v => by rw [hν]; rfl)

end Cut

end Diagram

end RibbonGraphB

end
