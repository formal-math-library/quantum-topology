/-
The junction of a chord with the two legs of its arc, as an isotopy of a diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionBridge
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionFrame
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionInj
import Canon.Lemmas.RibbonGraph.EvalLaws.ArcFamilyComp

/-!
# The junction of a chord with its two legs, as an isotopy

Let an arc of a ribbon of a diagram without coupons cross the square of a chart along a chord
(`RibbonGraphB.ArcJunction`). If the rest of the diagram stays away from the square and from
the two corners of the arc, then for all small widths the arc can be moved, by an isotopy that
fixes the ends, to the bridge between the two legs of the arc.

* `RibbonGraphB.ArcJunction.exists_fixedEndIsotopic`: the diagram with the bridge and the
  isotopy.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace ArcJunction

variable (J : ArcJunction)

/-- **The junction of a chord with the two legs of its arc, as an isotopy.** Let `J` be an arc
that crosses the square of a chart along a chord, and suppose that at its two corners, for all
the paths of the family and all small widths, the linear forms `φb`, `φt` are positive on the
velocities of the spliced curves in the windows `ηb`, `ηt`, and the spliced framings are not
tangent to the spliced curves on the arcs of the splices. Then there is a margin `η > 0`, as
small as we please, such that for every `ε > 0` and all small widths `δ` the following holds.
Let `E` be a diagram without coupons between centred boundaries and `ρ` a ribbon of `E`, not an
annulus, that on a window `[a, b]` of its parameters is the arc of `J` run through a change of
parameter `w`, injective with non-zero derivative, where the window contains the parameters at
which `w` is within `η` of the arc. If the points of `E` in the image of the unit square or
`ε`-near one of the two ends of the arc are points of `ρ` at which `w` is within `η` of the
arc, then there is a diagram with the same graph and colours whose ribbons are those of `E`,
except that on `ρ` the arc is replaced by the bridge of width `δ` run at the height `J.H`,
framed by the framing of the bridge; and its tangles are fixed-end isotopic to those of `E`. -/
theorem exists_fixedEndIsotopic {φb φt : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ} {ηb ηt : ℝ} (hηb : 0 < ηb)
    (hηt : 0 < ηt)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηb →
      (∀ t ∈ Icc (-ηb) ηb, 0 < φb (deriv (spliced δ J.botArc
        fun t => J.K (J.path u (J.lo + t * J.botLen))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ ![deriv (spliced δ J.botArc
          fun t => J.K (J.path u (J.lo + t * J.botLen))) t,
        spliced δ J.botFrame (fun t => chartNormal J.K (J.path u (J.lo + t * J.botLen))) t])
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηt →
      (∀ t ∈ Icc (-ηt) ηt, 0 < φt (deriv (spliced δ J.topArc
        fun t => J.K (J.path u (J.hi - t * J.topLen))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ ![deriv (spliced δ J.topArc
          fun t => J.K (J.path u (J.hi - t * J.topLen))) t,
        spliced δ J.topFrame (fun t => chartNormal J.K (J.path u (J.hi - t * J.topLen))) t])
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η > (0 : ℝ), η ≤ η₀ ∧ ∀ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀,
      ∀ {A B : Boundary C} (_ : A.IsCentred) (_ : B.IsCentred) (E : Diagram A B)
        (_ : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
        (_ : E.graph.annular ρ = false) {w : ℝ → ℝ} (_ : ContDiff ℝ ∞ w) {a b : ℝ}
        (_ : 0 < a) (_ : b < 1)
        (_ : ∀ s ∈ Icc a b, E.strand ρ s = J.γ (w s) ∧ E.framing ρ s = J.ν (w s))
        (_ : ∀ s ∈ Icc a b, deriv w s ≠ 0) (_ : InjOn w (Icc a b))
        (_ : ∀ s, w s ∈ Icc (J.lo - η) (J.hi + η) → s ∈ Ioo a b)
        (_ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s ∈ J.K '' unitSquare ∨
            dist (E.strand r s) (J.γ J.lo) < ε ∨ dist (E.strand r s) (J.γ J.hi) < ε) →
          r = ρ ∧ w s ∈ Icc (J.lo - η) (J.hi + η)),
        ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph
            (Function.update E.strand ρ fun s =>
              E.strand ρ s + (J.bridge δ (J.H (w s)) - J.γ (w s)))
            (Function.update E.framing ρ fun s =>
              E.framing ρ s + (J.bridgeFrame δ (J.H (w s)) - J.ν (w s))),
          (∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
          ∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
            T.FixedEndIsotopic T' := by
  have hbl := J.botLen_pos
  have htl := J.topLen_pos
  have hroom := J.room_pos
  obtain ⟨η', hη', hF3⟩ := J.exists_forall_injOn_curve hηb hηt
    (fun u hu δ hδ h => (hb u hu δ hδ h).1) (fun u hu δ hδ h => (ht u hu δ hδ h).1)
  refine ⟨min η' η₀, lt_min hη' hη₀, min_le_right _ _, fun ε hε => ?_⟩
  obtain ⟨δ₁, hδ₁, hF3'⟩ := hF3 ε hε
  refine ⟨min δ₁ (min (min (ηb / 2) (ηt / 2))
    (min (J.room / (2 * J.botLen)) (J.room / (2 * J.topLen)))),
    lt_min hδ₁ (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))), ?_⟩
  intro δ hδ A B hA hB E h0 ρ hρ w hw a b ha hb' hstrand hw' hwinj hwin hloc
  obtain ⟨hδ0, hδlt⟩ := hδ
  have hδ1 : δ < δ₁ := hδlt.trans_le (min_le_left _ _)
  have hδb : 2 * δ < ηb := by
    have : δ < ηb / 2 := hδlt.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have hδt : 2 * δ < ηt := by
    have : δ < ηt / 2 := hδlt.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hδbl : 2 * δ * J.botLen < J.room := by
    have : δ < J.room / (2 * J.botLen) := hδlt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hδtl : 2 * δ * J.topLen < J.room := by
    have : δ < J.room / (2 * J.topLen) := hδlt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hδ' : 2 * δ * J.botLen + 2 * δ * J.topLen < J.hi - J.lo := by
    linarith [J.room_le]
  have hδb0 : 0 < δ * J.botLen := mul_pos hδ0 hbl
  have hδt0 : 0 < δ * J.topLen := mul_pos hδ0 htl
  -- the margin
  have hηle : min η' η₀ ≤ η' := min_le_left _ _
  have hηpos : 0 < min η' η₀ := lt_min hη' hη₀
  have hsub : Icc (J.lo - min η' η₀) (J.hi + min η' η₀) ⊆ Icc (J.lo - η') (J.hi + η') :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hIcc : Icc (J.lo + δ * J.botLen) (J.hi - δ * J.topLen) ⊆
      Icc (J.lo - min η' η₀) (J.hi + min η' η₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hcl : closure (Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen)) ⊆
      Icc (J.lo + δ * J.botLen) (J.hi - δ * J.topLen) :=
    closure_minimal Ioo_subset_Icc_self isClosed_Icc
  -- the last curve of the family is the bridge
  have e1 : (fun s => E.strand ρ s + (J.bridge δ (J.H (w s)) - J.γ (w s))) =
      fun s => E.strand ρ s + (J.curve δ (1, w s) - J.γ (w s)) :=
    funext fun s => by rw [J.curve_one_eq_bridge hδ0 hδbl.le hδtl.le]
  have e2 : (fun s => E.framing ρ s + (J.bridgeFrame δ (J.H (w s)) - J.ν (w s))) =
      fun s => E.framing ρ s + (J.frame δ (1, w s) - J.ν (w s)) :=
    funext fun s => by rw [J.frame_one_eq_bridgeFrame hδ0 hδbl.le hδtl.le]
  rw [e1, e2]
  refine E.exists_fixedEndIsotopic_of_arcFamily_comp hA hB h0 ρ hρ J.contDiff_γ J.contDiff_ν hw
    (J.contDiff_curve δ) (J.contDiff_frame δ) ha hb' hstrand hw' hwinj
    (J := Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen))
    (fun s hs => hwin s (hIcc (hcl hs)))
    (fun v => J.curve_of_le_half hδ0 (by norm_num) v) (J.frame_zero δ)
    (fun u _ v hv => J.curve_of_notMem hδ0 u hv)
    (fun u hu => ((hF3' δ ⟨hδ0, hδ1⟩ u hu).1.mono hsub).mono
      (Ioo_subset_Icc_self.trans hIcc))
    (fun u hu v hv => J.linearIndependent_curve_frame (fun u hu δ hδ h => (hb u hu δ hδ h).2)
      (fun u hu δ hδ h => (ht u hu δ hδ h).2) hδ0 hδb.le hδt.le hδ' u (hcl hv))
    (fun u hu v hv => ((hF3' δ ⟨hδ0, hδ1⟩ u hu).2 v hv).1) ?_
  -- the curves of the family are clear of the rest of the diagram
  intro u hu v hv r s' hs' h
  obtain ⟨hr, hws⟩ := hloc r s' hs' (by rw [h]; exact ((hF3' δ ⟨hδ0, hδ1⟩ u hu).2 v hv).2)
  refine ⟨hr, ?_⟩
  by_contra hnot
  have hs'' := hwin s' hws
  have h3 : J.curve δ (u, w s') = J.curve δ (u, v) := by
    rw [(J.curve_of_notMem hδ0 u hnot).1, ← (hstrand s' (Ioo_subset_Icc_self hs'')).1, ← hr, h]
  have h4 := (hF3' δ ⟨hδ0, hδ1⟩ u hu).1 (hsub hws) (hsub (hIcc (Ioo_subset_Icc_self hv))) h3
  exact hnot (h4 ▸ hv)

end ArcJunction

end RibbonGraphB

end
