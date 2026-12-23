/-
The values of split diagrams over the two circles of a neck in algebras of foam homology.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam
import Canon.Lemmas.FurtherNotions.FoamAlgebra.NeckCircles
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Union
import Canon.Models.FurtherNotions.FoamAlgebra.DrawnSide
import Canon.Models.FurtherNotions.FoamAlgebra.SplitUnionDiagram

/-!
# Split diagrams over the circles of a neck

Over a field, the values of a split diagram over the two circles of a neck span in a lasagna
algebra read as foam homology: an isotopy of space that keeps the two sides of a plane carries the
circles to drawn links, and the diagram to one with a straight surface.

## Main results

* `FurtherNotions.FoamAlgebra.spans_of_isSplit`: the values span.
* `FurtherNotions.FoamAlgebra.isNeckCutting`: foam homology cuts necks.
-/

open Set Function Filter Metric Knot FoamCat Lasagna FurtherTheory.TreeChart Manifold
open FurtherProofs.SplitProduct
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherNotions.FoamAlgebra

variable {N : ℕ} {k : Type} [Field k] {A : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- The sign of a side. -/
private def sideSign (b : Bool) : ℝ := if b then 1 else -1

/-- **Split diagrams over the circles of a neck** have spanning values over a field. -/
theorem spans_of_isSplit (hA : IsReading A e)
    {E : Lasagna.Diagram FoldModel.sideLink FoldModel.neckLink} (hE : E.IsSplit) : Spans A E := by
  obtain ⟨M, Θ, hΘ, hfix, hM, hM0, hside⟩ := exists_neckStretch
  have hMσ : ∀ b i t, (M b).toFun i t ∈ halfSpace (sideSign b) := fun b i t => by
    show 0 < sideSign b * _
    rw [hM0]
    cases b <;> norm_num [sideSign]
  choose X G hG hX hXd hXm using fun b =>
    exists_drawnSide (by cases b <;> norm_num [sideSign]) (M b) (hMσ b)
  have hneg : ∀ x ∈ halfSpace (sideSign false), x 0 < 0 := fun x hx => by
    simpa [halfSpace, sideSign] using hx
  have hpos : ∀ x ∈ halfSpace (sideSign true), 0 < x 0 := fun x hx => by
    simpa [halfSpace, sideSign] using hx
  have hne : ∀ b, halfSpace (sideSign b) ⊆ {x | x 0 ≠ 0} := fun b x hx h0 => by
    simp [halfSpace, h0] at hx
  -- the two drawn links side by side
  obtain ⟨a, ha⟩ := exists_isBeside (X := X false) (Y := X true)
    ⟨0, Or.inl ⟨fun x hx => hneg x (hX false hx), fun x hx => hpos x (hX true hx)⟩⟩
    (fun i j s t h => lt_asymm (hneg _ (hX false (Link.mem_carrier.2 ⟨i, s, rfl⟩)))
      (h ▸ hpos _ (hX true (Link.mem_carrier.2 ⟨j, t, rfl⟩))))
    (fun j => by simpa [sideSign] using hXd false j) fun j => by simpa [sideSign] using hXd true j
  choose V hV using fun b => exists_isVerticalLink (X b)
  obtain ⟨T', hT'⟩ := exists_isVerticalLink a.toDrawnLink
  have hU := IsPair.tangents_framing ⟨ha.carrier_eq,
    ⟨⟨0, ha.sideBySide.1, ha.sideBySide.2.1⟩, ha.sideBySide.2.2⟩, ha.chart_left, ha.chart_right⟩
    (hV false) (hV true) hT'
  -- the isotopy
  have hGG := ((hG false).mono (hne _)).comp ((hG true).mono (hne _))
  obtain ⟨-, θ, -, hθi, hθ⟩ := (hΘ.mono (subset_univ _)).exists_sphereEnd
  obtain ⟨-, g, -, hgi, hg⟩ := (hGG.mono (subset_univ _)).exists_sphereEnd
  have hgM : ∀ b, (neckSide b).link.IsMappedTo g (V b) := fun b =>
    hXm b (fun i t => by
      filter_upwards [(isOpen_halfSpace _).mem_nhds (hMσ b i t)] with x hx
      rw [hg]
      cases b
      · rw [(hG true).eq_of_notMem 1 fun h => lt_asymm (hpos x h) (hneg x hx)]
      · rw [(hG false).eq_of_notMem 1 fun h =>
          lt_asymm (hneg _ h) (hpos _ ((hG true).mapsTo 1 hx))]) (hM b) (hV b)
  choose h hi hh using fun b => exists_centreShift (c := splitCentre b)
    (by rw [norm_splitCentre]; norm_num)
  choose K hKc hKx hzK hXK hK using fun b => exists_convex (X b).link.isCompact_carrier (hX b)
    (hMσ b 0 0)
  obtain ⟨E', hE', e₁, e₂, hs⟩ := exists_straightened A hE (T' := T') hKc hKx
    (fun b => ⟨_, hzK b⟩) (fun x hx => hneg x (hK _ x hx)) (fun x hx => hpos x (hK _ x hx))
    (fun b p hp => by
      obtain ⟨v, hv, rfl⟩ := hp
      rw [(hV b).1] at hv
      obtain ⟨i, t, c, -, rfl⟩ := hv
      exact ⟨(X b).link i t, hXK b (Link.mem_carrier.2 ⟨i, t, rfl⟩), rfl⟩)
    hi hh hΘ hGG hfix hθi hθ hgi hg
    ⟨by rw [neckLink_eq.1, image_union, (hgM false).1, (hgM true).1, hU.1],
      by rw [neckLink_eq.2, image_union, (hgM false).2, (hgM true).2, hU.2]⟩
    fun b => (isMappedTo_trans (hside hθ b (hh b)) (hgM b) :)
  exact Spans.of_transport e₁ e₂ hs (spans_of_isStraightSplit hA (hV false) (hV true) hT'
    ⟨fun x hx => hneg x (hX false hx), fun x hx => hpos x (hX true hx), ha.carrier_eq,
      ha.sideBySide, ha.chart_left, ha.chart_right⟩ hE')

/-- **Foam homology over a field has the properties that the two-handle formula uses.** -/
theorem isNeckCutting (hN : 0 < N) (hA : IsFoamKhRAlgebra A) : A.IsNeckCutting where
  span_split E hE := by
    obtain ⟨e, h₁, h₂, h₃⟩ := hA
    exact spans_of_isSplit ⟨h₁, h₂, h₃⟩ hE
  exists_isDot := (Theory.exists_isDot_and_spans_of_isFoamKhRAlgebra hN hA).1
  eq_zero_of_neg p y hp :=
    (Theory.exists_isDot_and_spans_of_isFoamKhRAlgebra hN hA).2 p y fun h => by
      rw [h] at hp
      exact lt_irrefl _ hp

end FurtherNotions.FoamAlgebra

end
