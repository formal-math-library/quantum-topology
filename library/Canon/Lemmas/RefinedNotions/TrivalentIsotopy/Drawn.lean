/-
The signed trivalent tangles that sliced pictures draw in the cube.
-/
import Canon.Lemmas.Links3.Tangle.GraphSlices
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Basic
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.CouponMap
import Canon.Lemmas.FurtherNotions.RibbonMoves

/-!
# Sliced pictures and tangles in the cube

A sliced picture of a signed trivalent tangle is drawn in the cube as a ribbon graph, whose coupons
are the vertices.  Two pictures are isotopic exactly when the tangles that they draw can be deformed
into each other.

## Main definitions and results

* `RefinedNotions.TrivalentIsotopy.IsDrawnBy`: a tangle in the cube is drawn by a picture.
* `RefinedNotions.TrivalentIsotopy.IsDrawnBy.isDeformableTo_iff`: isotopy of pictures is deformation of
  tangles.
-/

namespace RefinedNotions.TrivalentIsotopy

open CategoryTheory MonoidalCategory Published3 RibbonDiagramB RibbonGraphB

/-- The row of signed colours of a row of ends. -/
abbrev row (t : List (TangleEnd Label)) : FreeMonoidalCategory (Label × Bool) :=
  GraphSlices.row t

/-- A vertex as a coupon of ribbon graphs. -/
def Vertex.coupon (v : Vertex) : GraphSlices.Coupon Label where
  bot := v.bot
  top := v.top
  hom := ({(v.number, v.sign)} : Multiset (ℕ × Bool))

/-- A vertex is determined by its coupon. -/
theorem Vertex.coupon_injective : Function.Injective Vertex.coupon := by
  rintro ⟨n, s, a⟩ ⟨n', s', a'⟩ h
  have hn : ({(n, s)} : Multiset (ℕ × Bool)) = {(n', s')} :=
    congrArg (fun k : GraphSlices.Coupon Label => (k.hom : Multiset (ℕ × Bool))) h
  have hb : [(Label.edge, !a 0)] = [(Label.edge, !a' 0)] := congrArg GraphSlices.Coupon.bot h
  have ht : [(Label.edge, a 2), (Label.edge, a 1)] = [(Label.edge, a' 2), (Label.edge, a' 1)] :=
    congrArg GraphSlices.Coupon.top h
  simp only [Multiset.singleton_inj, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
    at hn hb ht
  obtain rfl : a = a' := by
    funext l
    fin_cases l
    exacts [Bool.not_inj hb, ht.2, ht.1]
  rw [hn.1, hn.2]

/-- The tangle `D` in the cube is **drawn by** the picture `w`. -/
def IsDrawnBy {s t : List (TangleEnd Label)} (D : Diagram (boundary (row s)) (boundary (row t)))
    (w : Picture s t) : Prop :=
  ∃ (T : RibbonDiagramB Label (row s) (row t)) (E : Diagram (boundary (row s)) (boundary (row t))),
    GraphSlices.IsSliced (mapCoupons Vertex.coupon w.1) T ∧ E.figure = T.figure ∧
      D.IsDeformableTo E

variable {s t s' t' : List (TangleEnd Label)} {w w' : Picture s t}

/-- Pictures are isotopic when they are isotopic as diagrams of ribbon graphs. -/
theorem isotopic_iff_mapCoupons (hs : s' = s) (ht : t' = t)
    (h : Diagram.Layered.IsPath TangleEnd.flip GraphSlices.Coupon.bot GraphSlices.Coupon.top s'
      (mapCoupons Vertex.coupon w.1) t')
    (h' : Diagram.Layered.IsPath TangleEnd.flip GraphSlices.Coupon.bot GraphSlices.Coupon.top s'
      (mapCoupons Vertex.coupon w'.1) t') :
    SlicedTangle.Isotopic (bot := GraphSlices.Coupon.bot) (top := GraphSlices.Coupon.top)
      ⟨_, h⟩ ⟨_, h'⟩ ↔ w.Isotopic w' := by
  subst hs ht
  have : Nonempty Vertex := ⟨⟨0, true, fun _ => true⟩⟩
  have H := Function.leftInverse_invFun Vertex.coupon_injective
  refine ⟨fun e => ?_, fun e => ((e.mapCoupons (g := Vertex.coupon)
    (bot' := GraphSlices.Coupon.bot) (top' := GraphSlices.Coupon.top)).2 fun k _ =>
      ⟨rfl, rfl⟩).2.2⟩
  obtain ⟨h₁, h₂, e⟩ := (e.mapCoupons (g := Function.invFun Vertex.coupon) (bot' := Vertex.bot)
    (top' := Vertex.top)).2 fun k hk => by
      rw [couponsOf_mapCoupons] at hk
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hk
      exact ⟨congrArg Vertex.bot (H v), congrArg Vertex.top (H v)⟩
  have e₁ : w = ⟨_, h₁⟩ := Subtype.ext (mapCoupons_leftInverse H w.1).symm
  have e₂ : w' = ⟨_, h₂⟩ := Subtype.ext (mapCoupons_leftInverse H w'.1).symm
  rw [e₁, e₂]
  exact e

/-- **Isotopy of pictures is deformation of tangles.** -/
theorem IsDrawnBy.isDeformableTo_iff {D D' : Diagram (boundary (row s)) (boundary (row t))}
    (h : IsDrawnBy D w) (h' : IsDrawnBy D' w') : D.IsDeformableTo D' ↔ w.Isotopic w' := by
  obtain ⟨T, E, ⟨hw, hT⟩, hE, hD⟩ := h
  obtain ⟨T', E', ⟨hw', hT'⟩, hE', hD'⟩ := h'
  calc D.IsDeformableTo D' ↔ E.IsDeformableTo E' :=
        ⟨fun h => (hD.symm.trans h).trans hD', fun h => (hD.trans h).trans hD'.symm⟩
    _ ↔ IsotopicB T T' :=
        (FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hE hE').symm
    _ ↔ GraphSlices.slice T = GraphSlices.slice T' :=
        ⟨GraphSlices.slice_eq_of_isotopic, GraphSlices.isotopicB_of_slice_eq⟩
    _ ↔ _ := hT ▸ hT' ▸ Quotient.eq
    _ ↔ w.Isotopic w' :=
        isotopic_iff_mapCoupons (GraphSlices.ends_row s) (GraphSlices.ends_row t) hw hw'

end RefinedNotions.TrivalentIsotopy
