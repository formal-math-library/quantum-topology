/-
The junction of a chord of a cut with its two legs: the figure of the bridged diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordArc
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordJunction
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkRetract
import Canon.Lemmas.RibbonGraph.Tail.StrandsFigure

/-!
# The junction of a chord: the figure of the bridged diagram

Let `x` be a cut of a ribbon diagram `D` along a chord of a square, and `τ` a system of tails of
the diagram `x.diagram` with the mark inserted at the cut. In the diagram cut along the tails
`x.tails τ`, the ribbon of the cut runs along its arc across the square.
`RibbonGraphB.Diagram.Cut.exists_bridgeStrands` replaces the arc by the bridge between the two
legs of the mark, by an isotopy that fixes the ends, and gives the new ribbon. Here its figure is
read off: the jets of the cut diagram away from the arc are still there, and so are the jets of
the bridge, with the colour and the sense of the ribbon of the cut.

* `RibbonGraphB.Diagram.Cut.exists_bridged`: the diagram with the bridge, with its figure.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-- **The junction of a chord.** Let `x` be a cut of a diagram `D` without annuli along a chord,
and `τ` a clear system of tails of the diagram with the mark whose tails do not meet the squares
of the coupons below their bases. For all small widths `δ`, a diagram `E` without coupons whose
ribbons are those of the diagram cut along the tails `x.tails τ`, over the points of `D` and the
feet of the tails, has the tangle class of a diagram `F` without coupons and without annuli
whose figure contains the jets of `E` at the points off the open arc of the ribbon of the cut
between the times `δ` of its two legs, and the jets of the bridge of width `δ` between the two
legs of the mark at every height between the heights of these two times. -/
theorem exists_bridged (hx : x.IsChord) (hD : ∀ r, D.graph.annular r = false)
    (τ : x.diagram.TailSystem) (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ x.diagram.plaque c₂ '' unitSquare) (hB : B.IsCentred) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (hA' : A'.IsCentred)
      (_ : A'.pts = A.pts ∪ (x.tails τ).feet) (E : Diagram A' B) (h0 : E.graph.coupons = 0),
      E.HasStrands x.reparam.diagram.graph.cut ((x.tails τ).cutStrand δ)
        ((x.tails τ).cutFraming δ) →
      ∃ (F : Diagram A' B) (h0' : F.graph.coupons = 0),
        F.tangleClass h0' hA' hB = E.tangleClass h0 hA' hB ∧
        (∀ r, F.graph.annular r = false) ∧
        (∀ z ∈ E.figure.1, z.1 ∉ D.strand x.r ''
            Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) → z ∈ F.figure.1) ∧
        ∀ η ∈ Icc (δ * τ.legSpeed x.legBot) (1 - δ * τ.legSpeed x.legTop),
          τ.bridgeJets δ x.legBot x.legTop η ⊆ F.figure.1 := by
  obtain ⟨δ₁, hδ₁, hstr⟩ := x.exists_bridgeStrands hx hD τ hτ hoff hB
  obtain ⟨δ₂, hδ₂, hlead⟩ := (x.tails τ).exists_pos_forall_le_lead
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ A' hA' hpts E h0 hE
  have hδ0 : 0 < δ := hδ.1
  have hδ₂' : δ < δ₂ := hδ.2.trans_le (min_le_right _ _)
  obtain ⟨F, g, f, φ, h, h0', hcol, hclass, hoffw, hφ, hφ', hon, hsurj⟩ :=
    hstr δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ hA' E h0 hE
  have hEcol : E.colouring.ribbon (hE.ribbon x.r) = D.colouring.ribbon x.r :=
    (x.tails τ).colouring_ribbon_of_hasStrands hδ0 hE hpts
      (fun ℓ => by linarith [hlead ℓ]) (hD x.r)
  have hEdir : E.graph.dir (hE.ribbon x.r) = D.graph.dir x.r := hE.dir_ribbon x.r
  have hFρ : F.strand (h.ribbon (hE.ribbon x.r)) = g := by
    rw [h.strand_ribbon, Function.update_self]
  have hFfρ : F.framing (h.ribbon (hE.ribbon x.r)) = f := by
    rw [h.framing_ribbon, Function.update_self]
  have hwin : Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) ⊆
      Ioo x.lo x.hi := by
    intro w hw
    have hb := x.base_lt_lo
    have ha := x.hi_lt_apex
    exact ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
  refine ⟨F, h0', hclass, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨r', rfl⟩ := h.exists_ribbon_eq r
    have e : F.graph.annular (h.ribbon r') = E.graph.annular r' := annular_cast h.1 r'
    rw [e]
    obtain ⟨r'', rfl⟩ := hE.exists_ribbon_eq r'
    exact (annular_cast hE.1 r'').trans (hD r'')
  · intro z hz hzn
    obtain ⟨r, s, hs, hzj⟩ := E.mem_figure_fst_iff.1 hz
    refine F.mem_figure_fst_iff.2 ⟨h.ribbon r, s, hs, ?_⟩
    have edir : F.graph.dir (h.ribbon r) = E.graph.dir r := h.dir_ribbon r
    rw [edir, hcol]
    by_cases hr : r = hE.ribbon x.r
    · subst hr
      rw [hFρ, hFfρ]
      have hθ : x.cutArcParam τ s ∉
          Ioo (x.lo + δ * (x.lo - x.base)) (x.hi - δ * (x.apex - x.hi)) := by
        intro hθ
        have hθ' := hwin hθ
        have h01 : x.cutArcParam τ s ∈ Icc (0 : ℝ) 1 :=
          ⟨(x.lo_pos.trans hθ'.1).le, (hθ'.2.trans x.hi_lt_one).le⟩
        exact hzn ⟨_, hθ, by rw [fst_eq_of_mem_jetSet hzj, (x.strand_cut_of_mem τ hδ0 hE h01).1]⟩
      obtain ⟨e1, e2, e3⟩ := hoffw s hθ
      obtain ⟨a, ha, b, hb, c, rfl⟩ := hzj
      exact ⟨a, ha, b, hb, c, by rw [e1, e2, e3]⟩
    · have e1 : F.strand (h.ribbon r) = E.strand r := by
        rw [h.strand_ribbon, Function.update_of_ne hr]
      have e2 : F.framing (h.ribbon r) = E.framing r := by
        rw [h.framing_ribbon, Function.update_of_ne hr]
      rw [e1, e2]
      exact hzj
  · intro η hη z hz
    obtain ⟨s, hs, hθ, rfl⟩ := hsurj η hη
    refine F.mem_figure_fst_iff.2 ⟨h.ribbon (hE.ribbon x.r), s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
    have edir : F.graph.dir (h.ribbon (hE.ribbon x.r)) = E.graph.dir (hE.ribbon x.r) :=
      h.dir_ribbon _
    rw [edir, hcol, hFρ, hFfρ, hEcol, hEdir]
    have hopen : ∀ᶠ s' in 𝓝 s, x.cutArcParam τ s' ∈ Ioo x.lo x.hi :=
      ((x.contDiff_cutArcParam τ).continuous.tendsto s).eventually (Ioo_mem_nhds hθ.1 hθ.2)
    have hev : g =ᶠ[𝓝 s] fun s' => τ.bridge δ x.legBot x.legTop (φ s') := by
      filter_upwards [hopen] with s' hs'
      exact (hon s' ⟨hs'.1.le, hs'.2.le⟩).1
    have hc : deriv (fun s' => τ.bridge δ x.legBot x.legTop (φ s')) s =
        deriv φ s • deriv (τ.bridge δ x.legBot x.legTop) (φ s) :=
      (((τ.contDiff_bridge δ x.legBot x.legTop).differentiable (by simp) (φ s)).hasDerivAt.scomp
        s ((hφ.differentiable (by simp) s).hasDerivAt)).deriv
    have hd : deriv g s = (outward x.up * deriv φ s * outward x.up) •
        deriv (τ.bridge δ x.legBot x.legTop) (φ s) := by
      rw [hev.deriv_eq, hc]
      congr 1
      rw [mul_comm (outward x.up), mul_assoc, outward_mul_self, mul_one]
    rw [jetSet_eq_of_deriv_eq (ε := outward (D.graph.dir x.r)) (D.colouring.ribbon x.r)
      (hon s ⟨hθ.1.le, hθ.2.le⟩).1 (hon s ⟨hθ.1.le, hθ.2.le⟩).2 hd (hφ' s)
      (outward_mul_self x.up)]
    have hz' : z ∈ jetSet (τ.bridge δ x.legBot x.legTop) (τ.bridgeFrame δ x.legBot x.legTop)
        (outward (x.diagram.graph.dir (x.diagram.graph.legEnd x.legBot).1 ==
          (x.diagram.graph.legEnd x.legBot).2))
        (x.diagram.colouring.ribbon (x.diagram.graph.legEnd x.legBot).1) (φ s) := hz
    rw [x.outward_dir_legEnd_legBot (hD x.r), x.colour_legEnd_legBot] at hz'
    rw [mul_comm]
    exact hz'

end Cut

end Diagram

end RibbonGraphB

end
