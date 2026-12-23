/-
The lifts of the pieces to a covering of the link complement.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Pieces
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Topology.Covering.Deck

/-!
# Lifted pieces and their meridians

In a covering of the complement of a fundamental shadow link every piece lifts through every
point over it.  Across the hexagon opposite to a corner a lifted piece meets the lift of the other
layer, across the triangle at a corner the lift of the glued piece, and no other piece otherwise.
If the total space is simply connected, each lifted piece has six meridians: the deck
transformations that carry it to the piece found across one hexagon and back across another.

## Main definitions

* `FundamentalShadowLink.PieceLift`, with the action of the deck transformations.
* `FundamentalShadowLink.PieceLift.hexFlip`, `FundamentalShadowLink.PieceLift.cross`: the two
  kinds of neighbours.
* `FundamentalShadowLink.PieceLift.meridian`.

## Main results

* `FundamentalShadowLink.PieceLift.neighbours`: which lifted pieces share a point.
* `FundamentalShadowLink.PieceLift.isOpen_iff`, `continuous_iff`: the lifts give the topology.
* `FundamentalShadowLink.PieceLift.meridian_mul`, `meridian_inv`, `meridian_cross`,
  `meridian_hexFlip`: the relations of the meridians.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g}

/-- The change of layer along an edge commutes with the change of layer. -/
theorem flipLayer_not (e : Fin g × Fin 4) (b : Bool) :
    D.flipLayer e (!b) = !D.flipLayer e b := by
  unfold flipLayer
  split_ifs <;> rfl

variable (D) in
/-- A lift of a piece to a space over the complement. -/
structure PieceLift {E : Type*} [TopologicalSpace E] (p : E → D.Complement) where
  /-- The vertex of the piece. -/
  vertex : Fin g
  /-- The layer of the piece. -/
  layer : Bool
  /-- The lifted map. -/
  toMap : C(OpenPiece, E)
  proj : ∀ q, p (toMap q) = D.pieceMap vertex layer q

namespace PieceLift

variable {E : Type*} [TopologicalSpace E] {p : E → D.Complement} (hp : IsCoveringMap p)

include hp in
/-- A lifted piece is determined by one of its points. -/
theorem ext_point {L L' : D.PieceLift p} (hv : L.vertex = L'.vertex) (hb : L.layer = L'.layer)
    (q : OpenPiece) (h : L.toMap q = L'.toMap q) : L = L' := by
  obtain ⟨v, b, F, hF⟩ := L
  obtain ⟨w, c, G, hG⟩ := L'
  simp only at hv hb h
  subst hv hb
  obtain rfl : F = G := ContinuousMap.ext fun r => congrFun (hp.eq_of_comp_eq F.continuous
    G.continuous (funext fun r => (hF r).trans (hG r).symm) q h) r
  rfl

include hp in
/-- A piece lifts through every point over it. -/
theorem exists_lift (v : Fin g) (b : Bool) (q : OpenPiece) {e : E}
    (he : p e = D.pieceMap v b q) :
    ∃ L : D.PieceLift p, L.vertex = v ∧ L.layer = b ∧ L.toMap q = e := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (D.pieceMap v b) q e he
  exact ⟨⟨v, b, F, congrFun hF⟩, rfl, rfl, hF0⟩

/-- The lift of a piece through a point over it. -/
def lift (v : Fin g) (b : Bool) (q : OpenPiece) (e : E) (he : p e = D.pieceMap v b q) :
    D.PieceLift p :=
  (exists_lift hp v b q he).choose

section lift

variable {v : Fin g} {b : Bool} {q : OpenPiece} {e : E} (he : p e = D.pieceMap v b q)

@[simp] theorem lift_vertex : (lift hp v b q e he).vertex = v :=
  (exists_lift hp v b q he).choose_spec.1

@[simp] theorem lift_layer : (lift hp v b q e he).layer = b :=
  (exists_lift hp v b q he).choose_spec.2.1

@[simp] theorem lift_toMap : (lift hp v b q e he).toMap q = e :=
  (exists_lift hp v b q he).choose_spec.2.2

end lift

include hp in
/-- Every point of the covering lies in a lifted piece. -/
theorem exists_toMap_eq (e : E) : ∃ (L : D.PieceLift p) (q : OpenPiece), L.toMap q = e :=
  let ⟨v, b, q, hq⟩ := D.exists_pieceMap_eq (p e)
  ⟨lift hp v b q e hq.symm, q, lift_toMap hp hq.symm⟩

/-- The lift of the other layer across the hexagon opposite to the corner `j`. -/
def hexFlip (L : D.PieceLift p) (j : Fin 4) : D.PieceLift p :=
  lift hp L.vertex (!L.layer) (hexCentre j) (L.toMap (hexCentre j))
    ((L.proj _).trans (D.pieceMap_not_eq (hexCentre_mem j)).symm)

/-- The lift of the glued piece across the triangle at the corner `i`. -/
def cross (L : D.PieceLift p) (i : Fin 4) : D.PieceLift p :=
  lift hp (D.partner (L.vertex, i)).1 (D.flipLayer (L.vertex, i) L.layer)
    (permPiece (D.gluing (L.vertex, i)) (triCentre i)) (L.toMap (triCentre i))
    ((L.proj _).trans (D.pieceMap_flipLayer_permPiece (triCentre_mem i)).symm)

variable {L : D.PieceLift p} {i j k l m : Fin 4}

@[simp] theorem hexFlip_vertex : (hexFlip hp L j).vertex = L.vertex := lift_vertex hp _

@[simp] theorem hexFlip_layer : (hexFlip hp L j).layer = !L.layer := lift_layer hp _

@[simp] theorem cross_vertex : (cross hp L i).vertex = (D.partner (L.vertex, i)).1 :=
  lift_vertex hp _

@[simp] theorem cross_layer : (cross hp L i).layer = D.flipLayer (L.vertex, i) L.layer :=
  lift_layer hp _

/-- The two lifts agree on their hexagon. -/
theorem hexFlip_toMap {q : OpenPiece} (hq : q ∈ hexagon j) :
    (hexFlip hp L j).toMap q = L.toMap q := by
  refine hp.eqOn_of_comp_eqOn (isPreconnected_hexagon j) (g₁ := (hexFlip hp L j).toMap)
    (g₂ := L.toMap) (ContinuousMap.continuous _).continuousOn
    (ContinuousMap.continuous _).continuousOn (fun r hr => ?_) (hexCentre_mem j) (lift_toMap hp _) hq
  show p _ = p _
  rw [(hexFlip hp L j).proj, L.proj, hexFlip_vertex, hexFlip_layer, D.pieceMap_not_eq hr]

/-- The two lifts agree on their triangle. -/
theorem cross_toMap {q : OpenPiece} (hq : q ∈ triangle i) :
    (cross hp L i).toMap (permPiece (D.gluing (L.vertex, i)) q) = L.toMap q := by
  refine hp.eqOn_of_comp_eqOn (isPreconnected_triangle i)
    (g₁ := fun r => (cross hp L i).toMap (permPiece (D.gluing (L.vertex, i)) r))
    (((cross hp L i).toMap.comp (permPiece _)).continuous.continuousOn)
    L.toMap.continuous.continuousOn (fun r hr => ?_) (triCentre_mem i) (lift_toMap hp _) hq
  show p _ = p _
  rw [(cross hp L i).proj, L.proj, cross_vertex, cross_layer,
    D.pieceMap_flipLayer_permPiece hr]

/-- The lift across a hexagon is the only lift of the other layer through a point of it. -/
theorem eq_hexFlip {L' : D.PieceLift p} {q : OpenPiece} (hq : q ∈ hexagon j)
    (hv : L'.vertex = L.vertex) (hb : L'.layer = !L.layer) (h : L'.toMap q = L.toMap q) :
    L' = hexFlip hp L j :=
  ext_point hp (by rw [hv, hexFlip_vertex]) (by rw [hb, hexFlip_layer]) q
    (h.trans (hexFlip_toMap hp hq).symm)

/-- The lift across a triangle is the only lift of the glued piece through a point of it. -/
theorem eq_cross {L' : D.PieceLift p} {q : OpenPiece} (hq : q ∈ triangle i)
    (hv : L'.vertex = (D.partner (L.vertex, i)).1)
    (hb : L'.layer = D.flipLayer (L.vertex, i) L.layer)
    (h : L'.toMap (permPiece (D.gluing (L.vertex, i)) q) = L.toMap q) :
    L' = cross hp L i :=
  ext_point hp (by rw [hv, cross_vertex]) (by rw [hb, cross_layer]) _
    (h.trans (cross_toMap hp hq).symm)

/-- Crossing a hexagon twice returns. -/
@[simp] theorem hexFlip_hexFlip : hexFlip hp (hexFlip hp L j) j = L :=
  (eq_hexFlip hp (hexCentre_mem j) (by simp) (by simp)
    (hexFlip_toMap hp (hexCentre_mem j)).symm).symm

/-- A permuted hexagon is the hexagon at the image of its corner. -/
theorem permPiece_mem_hexagon {σ : Equiv.Perm (Fin 4)} {q : OpenPiece} (hq : q ∈ hexagon j) :
    permPiece σ q ∈ hexagon (σ j) := by
  simpa [hexagon] using hq

/-- Crossing a hexagon and then a triangle is crossing the triangle and then the glued hexagon. -/
theorem cross_hexFlip (h : i ≠ j) :
    cross hp (hexFlip hp L j) i = hexFlip hp (cross hp L i) (D.gluing (L.vertex, i) j) := by
  refine eq_hexFlip hp (permPiece_mem_hexagon (sideCentre_mem_hexagon h))
    (by simp) (by simp [flipLayer_not]) ?_
  rw [cross_toMap hp (sideCentre_mem_triangle h)]
  have := cross_toMap hp (L := hexFlip hp L j) (sideCentre_mem_triangle h)
  rw [hexFlip_vertex] at this
  rw [this, hexFlip_toMap hp (sideCentre_mem_hexagon h)]

include hp in
/-- **Which lifted pieces share a point**: a piece itself, the one across a hexagon, the one
across a triangle, and on the side of a triangle the one across both. -/
theorem neighbours {L' : D.PieceLift p} {q q' : OpenPiece} (h : L.toMap q = L'.toMap q') :
    (L' = L ∧ q' = q) ∨ (∃ j, q ∈ hexagon j ∧ L' = hexFlip hp L j ∧ q' = q) ∨
      ∃ i, q ∈ triangle i ∧ q' = permPiece (D.gluing (L.vertex, i)) q ∧
        (L' = cross hp L i ∨
          ∃ j, q ∈ hexagon j ∧ L' = hexFlip hp (cross hp L i) (D.gluing (L.vertex, i) j)) := by
  have h0 : D.pieceMap L.vertex L.layer q = D.pieceMap L'.vertex L'.layer q' := by
    rw [← L.proj, ← L'.proj, h]
  rcases D.pieceMap_eq_iff.1 h0 with ⟨hv, rfl, hb⟩ | ⟨i, hi, hv, rfl, hb⟩
  · rcases Bool.eq_or_eq_not L'.layer L.layer with hl | hl
    · exact Or.inl ⟨ext_point hp hv.symm hl q h.symm, rfl⟩
    · obtain ⟨j, hj⟩ := hb.resolve_left (by simp [hl])
      exact Or.inr (Or.inl ⟨j, hj, eq_hexFlip hp hj hv.symm hl h.symm, rfl⟩)
  · refine Or.inr (Or.inr ⟨i, hi, rfl, ?_⟩)
    rcases Bool.eq_or_eq_not L'.layer (D.flipLayer (L.vertex, i) L.layer) with hl | hl
    · exact Or.inl (eq_cross hp hi hv.symm hl h.symm)
    · obtain ⟨j, hj⟩ := hb.resolve_left (by simp [hl])
      refine Or.inr ⟨j, hj, eq_hexFlip hp (permPiece_mem_hexagon hj) ?_ ?_ ?_⟩
      · rw [cross_vertex, hv]
      · rw [cross_layer, hl]
      · rw [cross_toMap hp hi, h]

include hp in
/-- The lifted pieces give the topology of the covering. -/
theorem isOpen_iff {U : Set E} : IsOpen U ↔ ∀ L : D.PieceLift p, IsOpen (L.toMap ⁻¹' U) := by
  refine ⟨fun h L => h.preimage L.toMap.continuous, fun h => isOpen_iff_mem_nhds.2 fun e he => ?_⟩
  obtain ⟨f, hef, hpf⟩ := hp.isLocalHomeomorph e
  have hO : IsOpen (p '' (U ∩ f.source)) := by
    refine D.isOpen_iff_pieceMap.2 fun v b => isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨w, hw, hwq⟩ := hq
    have hL : (lift hp v b q w hwq).toMap q = w := lift_toMap hp hwq
    filter_upwards [((h (lift hp v b q w hwq)).inter (f.open_source.preimage
      (lift hp v b q w hwq).toMap.continuous)).mem_nhds
        (show q ∈ _ ∩ _ from ⟨by rw [mem_preimage, hL]; exact hw.1,
          by rw [mem_preimage, hL]; exact hw.2⟩)] with r hr
    exact ⟨_, ⟨hr.1, hr.2⟩, by rw [(lift hp v b q w hwq).proj, lift_vertex, lift_layer]⟩
  filter_upwards [(hO.preimage hp.continuous).mem_nhds (mem_image_of_mem p ⟨he, hef⟩),
    f.open_source.mem_nhds hef] with x ⟨w, hw, hwx⟩ hx
  have : f w = f x := by rw [← hpf]; exact hwx
  exact f.injOn hw.2 hx this ▸ hw.1

include hp in
/-- A map out of the covering is continuous when it is so on every lifted piece. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {F : E → Z} :
    Continuous F ↔ ∀ L : D.PieceLift p, Continuous (F ∘ L.toMap) :=
  ⟨fun h L => h.comp L.toMap.continuous, fun h => continuous_def.2 fun _U hU =>
    (isOpen_iff hp).2 fun L => hU.preimage (h L)⟩

/-- Deck transformations move lifted pieces. -/
instance : SMul (deckTransformations p) (D.PieceLift p) :=
  ⟨fun φ L => ⟨L.vertex, L.layer, (φ.1 : C(E, E)).comp L.toMap,
    fun q => (congrFun φ.2 (L.toMap q)).trans (L.proj q)⟩⟩

variable {φ ψ : deckTransformations p}

@[simp] theorem smul_vertex : (φ • L).vertex = L.vertex := rfl

@[simp] theorem smul_layer : (φ • L).layer = L.layer := rfl

@[simp] theorem smul_toMap (q : OpenPiece) : (φ • L).toMap q = φ.1 (L.toMap q) := rfl

/-- The action of the deck group. -/
instance : MulAction (deckTransformations p) (D.PieceLift p) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Deck transformations commute with crossing a hexagon. -/
theorem hexFlip_smul : hexFlip hp (φ • L) j = φ • hexFlip hp L j :=
  (eq_hexFlip hp (hexCentre_mem j) (by simp) (by simp)
    (by simp [hexFlip_toMap hp (hexCentre_mem j)])).symm

/-- Deck transformations commute with crossing a triangle. -/
theorem cross_smul : cross hp (φ • L) i = φ • cross hp L i :=
  (eq_cross hp (triCentre_mem i) (by simp) (by simp)
    (by simp [cross_toMap hp (triCentre_mem i)])).symm

variable [SimplyConnectedSpace E]

include hp in
/-- Two points over one point differ by a deck transformation. -/
theorem exists_deck (e e' : E) (h : p e = p e') : ∃ φ : deckTransformations p, φ.1 e = e' := by
  have := hp.locallyPathConnectedSpace
  obtain ⟨φ, hφ, hφe⟩ := hp.exists_homeomorph_of_simplyConnected hp e e' h
  exact ⟨⟨φ, hφ⟩, hφe⟩

include hp in
/-- A deck transformation is determined by one point. -/
theorem deck_ext (e : E) (h : φ.1 e = ψ.1 e) : φ = ψ :=
  Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq φ.1.continuous ψ.1.continuous
    (φ.2.trans ψ.2.symm) e h)))

include hp in
/-- A deck transformation is determined by one lifted piece. -/
theorem smul_right_cancel (h : φ • L = ψ • L) : φ = ψ :=
  deck_ext hp (L.toMap (hexCentre 0)) (congrArg (fun K => K.toMap (hexCentre 0)) h)

include hp in
/-- Two lifts of one piece differ by a deck transformation. -/
theorem exists_smul_eq (L L' : D.PieceLift p) (hv : L'.vertex = L.vertex)
    (hb : L'.layer = L.layer) : ∃ φ : deckTransformations p, φ • L = L' := by
  obtain ⟨φ, hφ⟩ := exists_deck hp (L.toMap (hexCentre 0)) (L'.toMap (hexCentre 0))
    (by rw [L.proj, L'.proj, hv, hb])
  exact ⟨φ, ext_point hp hv.symm hb.symm _ hφ⟩

/-- The meridian of the edge on the hexagons opposite to `k` and `l`: across the first and back
across the second. -/
def meridian (L : D.PieceLift p) (k l : Fin 4) : deckTransformations p :=
  (exists_smul_eq hp L (hexFlip hp (hexFlip hp L k) l) (by simp) (by simp)).choose

/-- The defining property of the meridian. -/
theorem meridian_smul : meridian hp L k l • L = hexFlip hp (hexFlip hp L k) l :=
  (exists_smul_eq hp L (hexFlip hp (hexFlip hp L k) l) (by simp) (by simp)).choose_spec

/-- The meridian is the only deck transformation with its property. -/
theorem eq_meridian (h : φ • L = hexFlip hp (hexFlip hp L k) l) : φ = meridian hp L k l :=
  smul_right_cancel hp (h.trans (meridian_smul hp).symm)

/-- Going across one hexagon and back is trivial. -/
@[simp] theorem meridian_self : meridian hp L k k = 1 :=
  (eq_meridian hp (by simp)).symm

/-- **The corner relation**: the meridians of the three edges at a corner have product one. -/
theorem meridian_mul :
    meridian hp L k l * meridian hp L l m = meridian hp L k m :=
  eq_meridian hp <| by
    rw [mul_smul, meridian_smul, ← hexFlip_smul, ← hexFlip_smul, meridian_smul, hexFlip_hexFlip]

/-- The meridian taken the other way round is the inverse. -/
theorem meridian_inv : (meridian hp L k l)⁻¹ = meridian hp L l k :=
  inv_eq_of_mul_eq_one_right (by rw [meridian_mul, meridian_self])

/-- The meridians of the piece across a hexagon. -/
theorem meridian_hexFlip :
    meridian hp (hexFlip hp L j) k l = meridian hp L j k * meridian hp L l j :=
  (eq_meridian hp <| by
    rw [← hexFlip_smul, mul_smul, meridian_smul, ← hexFlip_smul, ← hexFlip_smul, meridian_smul,
      hexFlip_hexFlip]).symm

/-- The meridians of the piece across a triangle are the glued ones. -/
theorem meridian_cross (hk : i ≠ k) (hl : i ≠ l) :
    meridian hp (cross hp L i) (D.gluing (L.vertex, i) k) (D.gluing (L.vertex, i) l) =
      meridian hp L k l :=
  (eq_meridian hp <| by
    rw [← cross_smul, meridian_smul, cross_hexFlip hp hl, hexFlip_vertex, cross_hexFlip hp hk]).symm

/-- The meridians of a moved piece are the conjugates. -/
theorem meridian_smul_lift :
    meridian hp (φ • L) k l = φ * meridian hp L k l * φ⁻¹ :=
  (eq_meridian hp <| by
    rw [hexFlip_smul, hexFlip_smul, ← meridian_smul (L := L), mul_smul, mul_smul,
      inv_smul_smul]).symm

end PieceLift

end FundamentalShadowLink
