/-
Kauffman triples of links over a surface are skein triples of framed links.
-/
import Canon.Bridge.Proofs.MullerSkein.Triple
import Canon.Lemmas.Skein.Bridge.Obj
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningResolution

/-!
# Kauffman triples are skein triples

`Canon.MarkedSurface.Link.IsKauffmanTriple` relates three links given by curves on a surface with
heights: a crossing and its two smoothings.  The official notions are `Skein.IsSkeinTriple` for
framed links and `Skein.StatedTangle.IsSkeinTriple` for tangles with ends over marked points.

A link over a surface lifts to a tangle of vertical ribbons in the thickened surface.  The lifts
of a Kauffman triple are isotopic to the members of a skein triple, with the smoothings in the
same order, and every crossing of a link belongs to a Kauffman triple.

## Main results

* `Published3.Links.KauffmanTriple.exists_isKauffmanTriple`
* `Published3.Links.KauffmanTriple.exists_isSkeinTriple_tangle`
* `Published3.Links.KauffmanTriple.exists_isSkeinTriple`
-/

noncomputable section

open Canon Canon.MarkedSurface Canon.Skein.Shift Set
open scoped Manifold ContDiff

namespace Published3.Links.KauffmanTriple

variable {S : Canon.MarkedSurface} {L LA LB : Link S}

/-- Every crossing of a link belongs to a Kauffman triple, whose other two members keep the other
crossings only. -/
theorem exists_isKauffmanTriple {x : S.carrier} (hx : x ∈ L.crossingPoints) :
    ∃ LA LB : Link S, L.IsKauffmanTriple LA LB ∧ LA.crossingPoints = L.crossingPoints \ {x} ∧
      LB.crossingPoints = L.crossingPoints \ {x} := by
  obtain ⟨φ, hw, rfl, hU⟩ := (crossingCalculus S).exists_window hx ((L.crossingPoints \ {x})ᶜ)
    (((L.finite_crossingPoints.sdiff).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl)
  obtain ⟨DA, DB, hr⟩ := (crossingCalculus S).exists_resolution hw
  obtain ⟨hA, hB⟩ := hr.crossingPoints_eq
  have hdis : ∀ X : CurveDiagram S, X.crossingPoints = L.crossingPoints \ {φ 0} →
      Disjoint X.crossingPoints (windowCore φ) := fun X hX => disjoint_left.2 fun y hy hy' => by
    obtain ⟨z, -, rfl⟩ := windowCore_subset_smallWindow.trans smallWindow_subset hy'
    exact hU ⟨z, rfl⟩ (hX.le hy)
  obtain ⟨LA, LB, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    Link.exists_isKauffmanTriple hr (hdis DA hA) (hdis DB hB)
  exacts [⟨LA, LB, ht, hA, hB⟩, ⟨LA, LB, ht, hB, hA⟩]

/-- **The lifts of a Kauffman triple form a skein triple of tangles.**  The marked points are on
the boundary, the three lifts have their ends in the same order at every marked point, the order
of a system `B` of boxes, and the lifts of the two smoothings are isotopic to the `A`-smoothing
and the `B`-smoothing of the lift of the crossing. -/
theorem exists_isSkeinTriple_tangle (hS : S.BoundaryMarked) (h : L.IsKauffmanTriple LA LB) :
    ∃ (B : ShiftBoxes S) (hL : Fin L.numCurves → ℝ → ℝ) (hA : Fin LA.numCurves → ℝ → ℝ)
      (hB : Fin LB.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L hL r)
      (HA : IsLiftHeight LA hA r) (HB : IsLiftHeight LB hB r)
      (TA TB : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)),
      (IsShiftHeight B L hL ∧ IsShiftHeight B LA hA ∧ IsShiftHeight B LB hB) ∧
      Skein.StatedTangle.IsSkeinTriple (Manifold.Orientation.ofOther S.orientation)
        (liftTangle hS H) TA TB ∧
      (liftTangle hS HA).IsotopicB TA ∧ (liftTangle hS HB).IsotopicB TB := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  exact ⟨B, exists_isSkeinTriple_liftTangle hS B h⟩

/-- Over a surface without boundary the end locus and the labels of a skein triple of tangles do
not matter. -/
theorem isSkeinTriple_ofLink [BoundarylessManifold (𝓡∂ 2) S.carrier]
    {o : Manifold.Orientation (𝓡∂ 2) S.carrier} {X X' : Set S.carrier} {Λ Λ' : Type*}
    {K KA KB : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)}
    (h : Skein.StatedTangle.IsSkeinTriple o (Skein.RibbonCurl.ofLink X Λ K)
      (Skein.RibbonCurl.ofLink X Λ KA) (Skein.RibbonCurl.ofLink X Λ KB)) :
    Skein.StatedTangle.IsSkeinTriple o (Skein.RibbonCurl.ofLink X' Λ' K)
      (Skein.RibbonCurl.ofLink X' Λ' KA) (Skein.RibbonCurl.ofLink X' Λ' KB) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hp, hc, hover, hunder⟩, h1, h2, h3, h4, h5, -, -⟩ := h
  obtain rfl := hp.eq_zero_of_boundaryless
  exact ⟨φ, hφ, ⟨n, 0, c, a, Skein.isTangleParam_of_isBandFamily hp.1.1 a, hc, hover, hunder⟩,
    h1, h2, h3, h4, h5, rfl, rfl⟩

/-- The framed link `K` *lies over* the link `L` of a marked surface: it is isotopic to the framed
link of vertical ribbons over the curves of `L`, at all heights compatible with the crossings. -/
def LiesOver (hS : S.BoundaryMarked) (L : Link S)
    (K : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)) : Prop :=
  ∀ (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
    ∃ K' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ),
      (K' : Set (S.carrier × ℝ)) = (liftTangle hS H).1.1 ∧ K'.IsotopicB K

/-- Over a surface without boundary it is enough to compare with the ribbons at one choice of
heights. -/
theorem liesOver_of_isotopicB (hS : S.BoundaryMarked) [BoundarylessManifold (𝓡∂ 2) S.carrier]
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r)
    {K K' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)}
    (hK : (liftTangle hS H).IsotopicB
      (Skein.RibbonCurl.ofLink (S.marked : Set S.carrier) Unit K)) (hK' : K'.IsotopicB K) :
    LiesOver hS L K' := by
  intro k w G
  obtain ⟨K₁, h₁⟩ := Skein.StatedTangle.exists_ofLink_eq Unit (liftTangle hS G)
  obtain ⟨K₂, h₂⟩ := Skein.StatedTangle.exists_ofLink_eq Unit (liftTangle hS H)
  have h12 := isotopicB_liftTangle hS G H fun i hi => by
    have hb := hS (L.isTransverse.end_mem_marked hi false)
    rw [Canon.MarkedSurface.boundary, ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty _)
  rw [← h₁, ← h₂] at h12
  rw [← h₂] at hK
  exact ⟨K₁, by rw [← h₁]; rfl, .trans _ _ _
    (.trans _ _ _ (Skein.RibbonCurl.bandIsotopic_of_ofLink h12).isotopic
      (Skein.RibbonCurl.bandIsotopic_of_ofLink hK).isotopic) (.symm _ _ hK')⟩

/-- **The lifts of a Kauffman triple form a skein triple of framed links.**  Over a surface without
boundary the links `L`, `LA`, `LB` of a Kauffman triple are covered by the members `L₊`, `L₀`, `L∞`
of a skein triple of framed links, in this order. -/
theorem exists_isSkeinTriple (hS : S.BoundaryMarked) [BoundarylessManifold (𝓡∂ 2) S.carrier]
    (h : L.IsKauffmanTriple LA LB) :
    ∃ Lp L0 Li : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ),
      Skein.IsSkeinTriple
        (Skein.thickenedOrientation (Manifold.Orientation.ofOther S.orientation)) Lp L0 Li ∧
      LiesOver hS L Lp ∧ LiesOver hS LA L0 ∧ LiesOver hS LB Li := by
  obtain ⟨-, hL, hA, hB, r, H, HA, HB, TA, TB, -, ht, iA, iB⟩ := exists_isSkeinTriple_tangle hS h
  obtain ⟨K, hK⟩ := Skein.StatedTangle.exists_ofLink_eq Unit (liftTangle hS H)
  obtain ⟨KA, rfl⟩ := Skein.StatedTangle.exists_ofLink_eq Unit TA
  obtain ⟨KB, rfl⟩ := Skein.StatedTangle.exists_ofLink_eq Unit TB
  have iL := isotopicB_liftTangle hS H H fun _ _ _ _ _ _ _ => Iff.rfl
  nth_rw 2 [← hK] at iL
  rw [← hK] at ht
  obtain ⟨Lp, L0, Li, htriple, ip, i0, ii⟩ :=
    (isSkeinTriple_ofLink ht).exists_isSkeinTriple_of_ofLink (by simp)
  exact ⟨Lp, L0, Li, htriple, liesOver_of_isotopicB hS H iL ip,
    liesOver_of_isotopicB hS HA iA i0, liesOver_of_isotopicB hS HB iB ii⟩

end Published3.Links.KauffmanTriple
