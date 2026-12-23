/-
Numbered diagrams of framed links, their colours and their codes.
-/
import Canon.Bridge.Proofs.Surgery.FramedImage
import Canon.DGGPR.Proofs.ClosedInvariant.TradeBands
import Canon.Lemmas.Links2.Proofs.RibbonGraph.ColouredLink
import Canon.Lemmas.Links2.Proofs.SlicedTangle.ColouredLinks
import Canon.Lemmas.Links3.Proofs.Diagram.Drawings
import Canon.Lemmas.Links3.Proofs.Knot.BlackboardDiagrams

/-!
# Numbered diagrams of framed links

A sliced diagram without coupons whose strands carry the numbers of the components of a framed link
draws the framed link (`Canon.SlicedTangle.IsNumberedDiagram`).  With colours in place of the
numbers its isotopies are isotopies of numbered diagrams, and a code with the same link diagram is a
diagram of the framed link with the blackboard framing, in which the components are matched by the
numbers.

## Main results

* `RibbonDiagramB.DrawnLink.linkDiagram_colourStrands`,
  `RibbonDiagramB.DrawnLink.crossingLabels_colourStrands`: the code of a coloured numbered diagram.
* `RibbonDiagramB.DrawnLink.exists_isNumberedDiagram_of_equivalent`: isotopies of coloured diagrams.
* `RibbonDiagramB.DrawnLink.exists_isBlackboardDiagramOf`: codes of numbered diagrams.
* `RibbonDiagramB.DrawnLink.exists_isNormalTo`: the bands to which the vectors of a framing are
  normal.
-/

universe u

open Canon Canon.SlicedTangle Diagram Diagram.PD Published3.Links Real
open Published2.Links.RibbonGraph (IsNormalTo)
open RibbonSkein.OtherBridge (frame3 isPositiveFrame_frame3_euclidean_iff)
open scoped Manifold ContDiff

noncomputable section

namespace RibbonDiagramB.DrawnLink

/-- Codes are equal when they agree under a renumbering of the crossings that keeps the numbers. -/
private theorem linkDiagram_ext {A B : LinkDiagram} (E : Fin A.numCrossings ≃ Fin B.numCrossings)
    (hE : ∀ c, (E c).1 = c.1) (hfree : A.numFreeCircles = B.numFreeCircles)
    (hpos : ∀ c, B.isPositive (E c) = A.isPositive c)
    (hedge : ∀ x, B.edge (E x.1, x.2) = (E (A.edge x).1, (A.edge x).2)) : A = B := by
  obtain ⟨⟨a, f, e, h₁, h₂⟩, p, h₃⟩ := A
  obtain ⟨⟨b, f', e', h₁', h₂'⟩, p', h₃'⟩ := B
  obtain rfl : a = b := Fin.equiv_iff_eq.1 ⟨E⟩
  obtain rfl : E = Equiv.refl _ := Equiv.ext fun c => Fin.ext (hE c)
  obtain rfl : f = f' := hfree
  obtain rfl : p = p' := funext fun c => (hpos c).symm
  obtain rfl : e = e' := Equiv.ext fun x => (hedge x).symm
  rfl

variable {V : Type u} {F : SpatialFramedLink}
  {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}

/-- Colours in place of the numbers leave the code of a numbered diagram alone. -/
theorem linkDiagram_colourStrands (hd : d.IsNumberedDiagram) (c : Fin F.numComponents → V) :
    (d.colourStrands c : SlicedTangle V (NoCoupon V) [] []).linkDiagram = d.linkDiagram := by
  obtain ⟨_, _, strand, τ, -, -, hlab, -⟩ := hd
  obtain ⟨E, hE, hfree, hpos, hedge⟩ := linkDiagram_redirect c (fun _ => false) d _ _ hlab
  rw [colourStrands_eq_redirect]
  exact (linkDiagram_ext E hE hfree (fun i => by simpa using hpos i)
    fun x => by simpa using hedge x).symm

/-- The colours of the strands at the crossings. -/
theorem crossingLabels_colourStrands {κ : Type*} (d : SlicedTangle κ (NoCoupon κ) [] [])
    (c : κ → V) :
    (d.colourStrands c : SlicedTangle V (NoCoupon V) [] []).crossingLabels =
      d.crossingLabels.map (Prod.map c c) := by
  rw [crossingLabels, crossingLabels, colourStrands, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon b => exact b.elim
  | crossing a b o => cases o <;> rfl
  | _ => rfl

/-- Every diagram isotopic to a coloured numbered diagram of a framed link is, with the same
colours, a numbered diagram of it. -/
theorem exists_isNumberedDiagram_of_equivalent {V : Type u} {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) {c : Fin F.numComponents → V}
    {w : SlicedTangle V (NoCoupon V) [] []}
    (h : Equivalent (d.colourStrands c : SlicedTangle V (NoCoupon V) [] []) w) :
    ∃ e : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
      e.IsNumberedDiagram ∧ e.colourStrands c = w := by
  obtain ⟨e, he, hde⟩ := (Published.Links.CrossBundles.exists_lift_equivalent
    (s := []) (t := []) h).1 d rfl
  obtain ⟨G, d', c', hd', hc'⟩ := exists_isNumberedDiagram_colourStrands_eq e
  have hid : (d.colourStrands _root_.id :
      SlicedTangle _ (NoCoupon (Fin F.numComponents)) [] []) = d := by
    refine SlicedTangle.ext ((List.map_congr_left fun x _ => ?_).trans (List.map_id _))
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon b => exact b.elim
    | _ => simp [Slice.colourStrands, Generator.colourStrands]
  obtain ⟨σ, hσ, hcσ⟩ := (hd.equivalent_colourStrands_iff hd' _root_.id c').1 (by rwa [hid, hc'])
  refine ⟨e, ?_, he⟩
  have := hd'.colourStrands_of_isIsotopicVia hσ.symm
  have hc : c' = σ.symm := funext fun i => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [hcσ, σ.symm_apply_apply, id_eq]
  rwa [← hc, hc'] at this

variable {n : ℕ}

/-- A code whose link diagram is that of a numbered diagram of a framed link is a diagram of the
framed link with the blackboard framing, and the strands at the crossings have the numbers of the
components that they draw. -/
theorem exists_isBlackboardDiagramOf {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {P : PD}
    {o : P.Orientation} {d : SlicedTangle (Fin K.toPeriodOneFramed.numComponents)
      (NoCoupon (Fin K.toPeriodOneFramed.numComponents)) [] []} (hd : d.IsNumberedDiagram)
    (hP : P.toLinkDiagram o = d.linkDiagram) :
    ∃ e : P.Component ≃ Fin n, P.IsBlackboardDiagramOf o K e ∧ ∀ x : P.Crossing,
      d.crossingLabels[x.1]? = some (e (P.componentOf (P.slotDart o (x, 1))),
        e (P.componentOf (P.slotDart o (x, 0)))) := by
  unfold IsNumberedDiagram at hd
  rw [← hP] at hd
  obtain ⟨M, hM, strand, τ, hs, hiso, hlab, -⟩ := hd
  obtain ⟨⟨m, L⟩, rfl⟩ := LinkBasic.link_agreement.1.2 M
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨τ⟩
  obtain ⟨D, hD, -⟩ := isProjectionOf_toLinkDiagram_iff.1 ⟨hM, strand, hs⟩
  let V : (P.toLinkDiagram o).Visits L.toPeriodOne :=
    ⟨hM, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1, fun c => (hs.2.2.1 c).2.1,
      fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩
  have hm := isMarking_strand hD V
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨K₀, hD', hK₀⟩ := FramedLinks.exists_isBlackboardProjectionOf hD hM.immersed
  have hσ : K₀.IsotopicB (K.reindex τ) := by
    have h : ∀ {F : SpatialFramedLink} (h : F = L.toPeriodOne.blackboard hM.immersed),
        F.IsIsotopicVia K.toPeriodOneFramed
          ((finCongr (congrArg (fun F => F.toLink.numComponents) h)).trans τ) := by
      rintro F rfl
      exact hiso
    exact (FramedLinks.isIsotopicVia_agreement K₀ K τ).1 (h hK₀)
  refine ⟨e.trans τ, ⟨K₀.reindex τ.symm, D.reindex τ.symm,
    fun d => τ (V.strand (d.1, P.isOver d)).1, _, ?_,
    ⟨hD'.1.reindex τ.symm, fun i t => hD'.2 (τ.symm i) t⟩, hm.reindex τ.symm,
    fun d => congrArg τ (he d)⟩, fun x => ?_⟩
  · have h : K = (K.reindex τ).reindex τ.symm := Knot.FramedLink.ext'
      (fun i t => congrArg (K.toFun · t) (τ.apply_symm_apply i).symm)
      fun i t => congrArg (K.framing · t) (τ.apply_symm_apply i).symm
    exact (Knot.FramedLink.IsotopicB.of_eq h).trans (hσ.symm.reindex τ.symm)
  · have key : ∀ s b, P.isOver (P.slotDart o (x, s)) = b →
        τ (strand (x, b)).1 = (e.trans τ) (P.componentOf (P.slotDart o (x, s))) := by
      rintro s b rfl
      exact congrArg τ (he (P.slotDart o (x, s))).symm
    exact (hlab x).trans (congrArg some (Prod.ext (key 1 true (P.isOver_slotDart o (x, 1)))
      (key 0 false (P.isOver_slotDart o (x, 0)))))

/-- A frame stays positive when its first vector is divided by a positive number. -/
private theorem isPositiveFrame_of_smul {p a v b w : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (ha : a = c • v) (h : IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun p)
      (frame3 (x := p) a b w)) :
    IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun p) (frame3 (x := p) v b w) := by
  subst ha
  refine (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 (pos_of_mul_pos_right (a := c)
    (lt_of_lt_of_eq ((isPositiveFrame_frame3_euclidean_iff _ _ _ _).1 h) ?_) hc.le)
  simp
  ring

/-- Every framed link has bands to which its vectors are normal; the bands differ from those of the
vectors by a quarter turn. -/
theorem exists_isNormalTo (N : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
      (hν : ∀ i, IsFraming (N.toPeriodOneFramed.curve i) (ν i)),
      IsNormalTo (⟨N.toPeriodOneFramed.toLink, ν, hν⟩ : SpatialFramedLink).toFramedLink N ∧
        (⟨N.toPeriodOneFramed.toLink, ν, hν⟩ : SpatialFramedLink).IsIsotopicVia
          N.toPeriodOneFramed (Equiv.refl _) := by
  set K := N.toPeriodOneFramed
  choose ν hν hhom hbent hpos using fun i => DGGPR.Spanning.exists_framing_bent (K.smooth i)
    (K.periodic i) (K.deriv_ne_zero i) (K.isFraming i) (c := fun _ => 0) contDiff_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) 0 (fun _ h => (lt_irrefl _ h).elim)
  refine ⟨ν, hν, ⟨fun i t => rfl, fun i t => isPositiveFrame_of_smul two_pi_pos
    (Knot.Link.deriv_curve_comp_const_mul (N.toFun i) (2 * π) t) (hpos i t)⟩, ⟨.refl, fun _ => .id,
    fun i t => rfl, fun i => ?_⟩⟩
  show AreFramingsHomotopic (K.curve i) _ (K.framing i)
  simpa [AmbientIsotopy.refl, CircleReparam.id] using (hhom i).symm

end RibbonDiagramB.DrawnLink

end
