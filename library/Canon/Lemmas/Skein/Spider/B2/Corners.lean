/-
Rules for the corners of a face of a B2 web.
-/
import Canon.Lemmas.WebCategory.Bends
import Canon.Skein.Spider.B2Web

/-!
# Corners of faces

A tetravalent corner `H - A` of a face is a trivalent corner with a fork outside, minus a pair of
parallel strands that cuts the corner off.  The rules are proved for a face closed by an arbitrary
`r` and the two values that start the recursion are computed: a lollipop is zero in both
orientations and a bigon of trivalent corners is a multiple of a double cup.

* `Skein.B2.face`: a face with two corners, closed by `r`.
* `Skein.B2.face_double_cross`, `Skein.B2.face_cross`: the corner rules.
* `Skein.B2.side_cross`: the rule for a third corner.
* `Skein.B2.face_triangle`, `Skein.B2.face_bigon_cross`: small faces with trivalent corners.
* `Skein.B2.crossWeb_cap`, `Skein.B2.crossWeb_bigon`: a capped tetravalent vertex and a bigon of
  two of them.
-/

universe u

open PresentedBicategory

namespace Skein.B2

open PlanarWebSignature PlanarWebCategory QuantumGroup Strand

variable (K : Type u) [CommRing K]

/-- A layer of a B2 web. -/
abbrev slab (l : List Strand) (p : signature.Piece) (r : List Strand) : signature.Diagram K :=
  layer K l p r

/-- The fork that splits a double strand into two single strands, turned on the left. -/
def forkLeft : signature.Diagram K :=
  slab K [] (.vertex 0) [double] * slab K [single, single] (.cap double) []

/-- The fork that splits a double strand into two single strands, turned on the right. -/
def forkRight : signature.Diagram K :=
  slab K [double] (.vertex 2) [] * slab K [] (.cap double) [single, single]

/-- Two corners side by side and the arc between them, closed by `r`.  The left corner has the
outer legs `oa` and the right one `oc`. -/
def face (oa oc : List signature.Colour) (x y r : signature.Diagram K) : signature.Diagram K :=
  x * whisk K oa [] (whisk K [single, single] [] y *
    whisk K [] oc (slab K [single] (.cap single) [single] * r))

/-- The closing of a face by a third corner `z` with the outer legs `om`. -/
def side (om : List signature.Colour) (z : signature.Diagram K) : signature.Diagram K :=
  whisk K [single] [single] z * slab K [] (.cap single) (om ++ [single, single]) *
    slab K om (.cap single) []

variable {K}

/-- The webs of a face. -/
theorem face_mem {oa oc w : List signature.Colour} {x y r : signature.Diagram K}
    (hx : x ∈ webSpan K [] (oa ++ [single, single]))
    (hy : y ∈ webSpan K [] ([single, single] ++ oc))
    (hr : r ∈ webSpan K [single, single] w) :
    face K oa oc x y r ∈ webSpan K [] (oa ++ w ++ oc) := by
  refine mul_mem_cells (y := oa ++ [single, single]) hx ?_
  refine whisk_mem_webSpan (S := signature) (x := [single, single]) (y := w ++ oc) oa []
    (mul_mem_cells (y := [single, single, single, single] ++ oc)
      (whisk_mem_webSpan (S := signature) _ _ hy rfl (by simp)) ?_) (by simp) (by simp)
  exact whisk_mem_webSpan (S := signature) _ _ (mul_mem_cells (y := [single, single])
    (layer_mem_webSpan rfl rfl) hr) (by simp [Piece.dom]) (by simp)

variable (v : Kˣ)

/-- A face respects equality of webs. -/
theorem face_congr {oa oc w : List signature.Colour} {x x' y y' r r' : signature.Diagram K}
    (hx : DiagEq (relations v) [] (oa ++ [single, single]) x x')
    (hy : DiagEq (relations v) [] ([single, single] ++ oc) y y')
    (hr : DiagEq (relations v) [single, single] w r r') :
    DiagEq (relations v) [] (oa ++ w ++ oc) (face K oa oc x y r) (face K oa oc x' y' r') := by
  refine hx.mul ?_
  have h1 := (hy.whisk [single, single] []).mul
    (((DiagEq.refl (layer_mem_webSpan (K := K) (S := signature)
      (l := [single]) (r := [single]) (p := .cap single) rfl rfl)).mul hr).whisk [] oc |>.cast
        (by simp [Piece.dom]) rfl)
  exact ((h1.cast (x' := [single, single]) (y' := w ++ oc) (by simp) (by simp)).whisk oa []).cast
    (by simp) (by simp)

/-- A strand that turns first at a cup on its left is straight, between other strands. -/
theorem straight_left (c : Strand) (a b : List Strand) :
    DiagEq (relations v) (a ++ [c] ++ b) (a ++ [c] ++ b)
      (slab K a (.cup c) (c :: b) * slab K (a ++ [c]) (.cap c) b) 1 := by
  have h := (diagEq_zigzagLeft (relations v) (c : signature.Colour)).whisk a b
  simpa [map_mul, layer] using h.trans (DiagEq.of_eq h.mem_right (map_one _))

/-- A strand that turns first at a cup on its right is straight, between other strands. -/
theorem straight_right (c : Strand) (a b : List Strand) :
    DiagEq (relations v) (a ++ [c] ++ b) (a ++ [c] ++ b)
      (slab K (a ++ [c]) (.cup c) b * slab K a (.cap c) (c :: b)) 1 := by
  have h := (diagEq_zigzagRight (relations v) (c : signature.Colour)).whisk a b
  simpa [map_mul, layer] using h.trans (DiagEq.of_eq h.mem_right (map_one _))

/-- The rotation of `H - A` is `H - A`. -/
theorem diagEq_rotated_crossWeb :
    DiagEq (relations v) [] [single, single, single, single] (rotated K (crossWeb K))
      (crossWeb K) := by
  have hX : crossWeb K ∈ webSpan K (S := signature) [] [single, single, single, single] :=
    expandPiece_mem (.vertex none)
  refine diagEq_of_rel (rel := relations v) (show Relation v [] _ _ from Relation.flip) ?_ hX
  refine mul_mem_cells (y := [single, single, single, single, single, single]) ?_ ?_
  · exact mul_mem_cells (y := [single, single]) (layer_mem_webSpan rfl rfl)
      (whisk_mem_webSpan (S := signature) (x := []) (y := [single, single, single, single]) [single]
        [single] hX
        rfl rfl)
  · exact layer_mem_webSpan rfl rfl

/-- `H - A` as a trivalent vertex on the left, forked upwards, minus two cups. -/
theorem crossWeb_left :
    DiagEq (relations v) [] [single, single, single, single] (crossWeb K)
      (slab K [] (.vertex 2) [] * whisk K [] [single, single] (forkLeft K) -
        slab K [] (.cup single) [] * slab K [single, single] (.cup single) []) := by
  have e := (diagEq_exchange (rel := relations v)
      (layer_mem_webSpan (K := K) (S := signature) (x := []) (y := [double, single, single])
        (l := []) (r := []) (p := .vertex 2) rfl rfl)
      (layer_mem_webSpan (K := K) (S := signature) (x := []) (y := [single, single, double])
        (l := []) (r := []) (p := .vertex 0) rfl rfl)).mul
    (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature)
      (x := [single, single, double, double, single, single])
      (y := [single, single, single, single])
      (l := [single, single]) (r := [single, single]) (p := .cap double) rfl rfl))
  have hA : slab K [] (.cup single) [] * slab K [single, single] (.cup single) [] ∈
      webSpan K (S := signature) [] [single, single, single, single] :=
    mul_mem_cells (y := [single, single]) (layer_mem_webSpan rfl rfl) (layer_mem_webSpan rfl rfl)
  simp only [List.nil_append] at e
  refine (DiagEq.of_eq (expandPiece_mem (.vertex none)) ?_).trans
    ((e.sub (DiagEq.refl hA)).trans (DiagEq.of_eq (Submodule.sub_mem _ e.mem_right hA) ?_))
  · simp [expandPiece, crossWeb, layerProd, hLayers, aLayers, layer, mul_assoc]
  · simp [forkLeft, layer, mul_assoc]

/-- `H - A` as a trivalent vertex on the right, forked upwards, minus two cups. -/
theorem crossWeb_right :
    crossWeb K = slab K [] (.vertex 0) [] * whisk K [single, single] [] (forkRight K) -
      slab K [] (.cup single) [] * slab K [single, single] (.cup single) [] := by
  simp [crossWeb, layerProd, hLayers, aLayers, layer, forkRight]

/-- `H - A` as a trivalent vertex below, forked upwards, minus two nested cups. -/
theorem crossWeb_middle :
    DiagEq (relations v) [] [single, single, single, single] (crossWeb K)
      (slab K [] (.vertex 1) [] * whisk K [single] [single] (forkRight K) -
        slab K [] (.cup single) [] * slab K [single] (.cup single) [single]) := by
  have hcup : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hv0 : slab K [single] (.vertex 0) [single] ∈
      webSpan K (S := signature) [single, single] [single, single, single, double, single] :=
    layer_mem_webSpan rfl rfl
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hf : whisk K [single] [single] (forkRight K) ∈
      webSpan K (S := signature) [single, double, single] [single, single, single, single] := by
    refine whisk_mem_webSpan (S := signature) (x := [double]) (y := [single, single]) _ _
      (mul_mem_cells (y := [double, double, single, single]) ?_ ?_) rfl rfl <;>
      exact layer_mem_webSpan rfl rfl
  -- the `H` part
  have hex := (diagEq_exchange (rel := relations v) hf hcap).symm
  have hturn : DiagEq (relations v) [] [single, double, single]
      (slab K [] (.cup single) [] * slab K [single] (.vertex 0) [single] *
        slab K [] (.cap single) [single, double, single])
      (slab K [] (.vertex 1) []) := by
    have h1 := mul_mem_cells (mul_mem_cells hcup hv0)
      (layer_mem_webSpan (K := K) (S := signature)
        (y := [single, double, single]) (l := []) (r := [single, double, single])
        (p := .cap single) rfl rfl)
    have h2 : slab K [] (.vertex 1) [] ∈ webSpan K (S := signature) [] [single, double, single] :=
      layer_mem_webSpan rfl rfl
    refine ⟨h1, h2, mem_ideal_of_mem (Or.inl ⟨_, _, IsotopyMove.turn (S := signature) 0 single
      [single, double] rfl, ?_⟩) (Submodule.sub_mem _ h1 h2)⟩
    simp [layerProd, layer, mul_assoc]
  have hH := ((DiagEq.refl (mul_mem_cells hcup hv0)).mul (hex.cast rfl rfl)).trans
    ((DiagEq.of_eq (m' := slab K [] (.cup single) [] * slab K [single] (.vertex 0) [single] *
        slab K [] (.cap single) [single, double, single] * whisk K [single] [single] (forkRight K))
      (((DiagEq.refl (mul_mem_cells hcup hv0)).mul (hex.cast rfl rfl)).mem_right)
      (by simp [layer, mul_assoc])).trans (hturn.mul (DiagEq.refl hf)))
  -- the `A` part
  have hzig : DiagEq (relations v) [single, single] [single, single]
      (slab K [single] (.cup single) [single] * slab K [] (.cap single) [single, single]) 1 :=
    (straight_right v single [] [single]).cast rfl rfl
  have hc : slab K [single] (.cup single) [single] ∈
      webSpan K (S := signature) [single, single] [single, single, single, single] :=
    layer_mem_webSpan rfl rfl
  have hexA := (diagEq_exchange (rel := relations v) hc hcap).symm
  have hA1 := (DiagEq.refl (mul_mem_cells hcup hc)).mul (hexA.cast rfl rfl)
  have hA2 := ((DiagEq.refl (rel := relations v) hcup).mul hzig).mul (DiagEq.refl hc)
  have hA := hA1.trans ((DiagEq.of_eq hA1.mem_right (by simp [layer, mul_assoc])).trans
    (hA2.trans (DiagEq.of_eq hA2.mem_right (by rw [mul_one]))))
  refine (diagEq_rotated_crossWeb v).symm.trans
    ((DiagEq.of_eq (diagEq_rotated_crossWeb v).mem_left ?_).trans (hH.sub hA))
  simp [rotated, crossWeb, layerProd, hLayers, aLayers, forkRight, layer, layer, mul_sub,
    sub_mul, mul_assoc]

/-- An arc that leaves a cup on the left. -/
theorem cup_left_inner :
    DiagEq (relations v) [single, single] [single, single]
      (slab K [] (.cup single) [single, single] * slab K [single] (.cap single) [single]) 1 :=
  (straight_left v single [] [single]).cast rfl rfl

/-- An arc that leaves a cup on the right. -/
theorem cup_right_inner :
    DiagEq (relations v) [single, single] [single, single]
      (slab K [single, single] (.cup single) [] * slab K [single] (.cap single) [single]) 1 :=
  (straight_right v single [single] []).cast rfl rfl

/-- The rule for a tetravalent right corner. -/
theorem face_double_cross {w : List signature.Colour} {r : signature.Diagram K}
    (hr : r ∈ webSpan K [single, single] w) :
    DiagEq (relations v) [] ([double] ++ w ++ [single, single])
      (face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K) r)
      (face K [double] [double] (slab K [] (.vertex 2) []) (slab K [] (.vertex 0) []) r *
          whisk K ([double] ++ w) [] (forkRight K) -
        slab K [] (.vertex 2) [] * whisk K [double] [] r *
          whisk K ([double] ++ w) [] (slab K [] (.cup single) [])) := by
  have hv : slab K [] (.vertex 2) [] ∈
      webSpan K (S := signature) [] [double, single, single] := layer_mem_webSpan rfl rfl
  have hn : slab K [single] (.cap single) [single] * r ∈
      webSpan K (S := signature) [single, single, single, single] w :=
    mul_mem_cells (y := [single, single]) (layer_mem_webSpan rfl rfl) hr
  have hy : whisk K [single, single] [] (slab K [] (.vertex 0) []) ∈
      webSpan K (S := signature) [single, single] [single, single, single, single, double] :=
    whisk_mem_webSpan (S := signature) (x := []) (y := [single, single, double]) _ _
      (layer_mem_webSpan rfl rfl) rfl rfl
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  -- the fork passes above the arcs
  have h1 := (DiagEq.refl (rel := relations v) hy).mul
    ((diagEq_exchange (rel := relations v) hf hn).symm.cast rfl rfl)
  -- so does the outer cup
  have h2a := (DiagEq.refl (rel := relations v) (whisk_mem_webSpan (S := signature) (x := [])
    (x' := [single, single]) (y' := [single, single, single, single]) [single, single] [] hc
      rfl rfl)).mul ((diagEq_exchange (rel := relations v) hc hn).symm.cast rfl rfl)
  have h2b := ((cup_right_inner v).mul (DiagEq.refl hr)).mul
    (DiagEq.refl (whisk_mem_webSpan (S := signature) (x := []) (y' := w ++ [single, single]) w [] hc
      (by simp) (by simp)))
  have h2 := h2a.trans ((DiagEq.of_eq h2a.mem_right (by simp [layer, mul_assoc])).trans
    (h2b.trans (DiagEq.of_eq h2b.mem_right (by rw [one_mul]))))
  have h3 := (DiagEq.refl (rel := relations v) hv).mul
    ((((h1.sub h2)).whisk [double] []).cast (x' := [double, single, single])
      (y' := [double] ++ w ++ [single, single]) rfl (by simp))
  refine (DiagEq.of_eq ?_ ?_).trans (h3.trans (DiagEq.of_eq h3.mem_right ?_))
  · exact face_mem (oa := [double]) hv (expandPiece_mem (.vertex none)) hr
  · simp [face, crossWeb_right, map_mul, map_sub, whisk_whisk, layer, sub_mul, mul_sub,
      mul_assoc]
  · simp [face, map_mul, map_sub, whisk_whisk, layer, mul_sub, mul_assoc]

/-- A cup cuts a corner off a face. -/
theorem cup_close {oc w : List signature.Colour} {y r : signature.Diagram K}
    (hy : y ∈ webSpan K [] ([single, single] ++ oc)) (hr : r ∈ webSpan K [single, single] w) :
    DiagEq (relations v) [] (w ++ oc)
      (slab K [] (.cup single) [] * (whisk K [single, single] [] y *
        whisk K [] oc (slab K [single] (.cap single) [single] * r)))
      (y * whisk K [] oc r) := by
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hn : whisk K [] oc (slab K [single] (.cap single) [single] * r) ∈
      webSpan K (S := signature) ([single, single] ++ ([single, single] ++ oc)) (w ++ oc) :=
    whisk_mem_webSpan (S := signature) (x := [single, single, single, single]) _ _
      (mul_mem_cells (y := [single, single]) (layer_mem_webSpan rfl rfl) hr) (by simp) (by simp)
  have h0 : DiagEq (relations v) [] ([single, single] ++ ([single, single] ++ oc)) _ _ :=
    (diagEq_exchange (rel := relations v) hy hc).cast (List.append_nil _) rfl
  have h1 := h0.mul (DiagEq.refl hn)
  have h2 := (DiagEq.refl (rel := relations v) hy).mul
    ((((cup_left_inner v).mul (DiagEq.refl hr)).whisk [] oc).cast (x' := [single, single] ++ oc)
      (y' := w ++ oc) rfl rfl)
  refine (DiagEq.of_eq ?_ ?_).trans (h1.trans ((DiagEq.of_eq h1.mem_right ?_).trans
    (h2.trans (DiagEq.of_eq h2.mem_right ?_))))
  · exact mul_mem_cells (y := [single, single]) hc
      (mul_mem_cells (y := [single, single] ++ ([single, single] ++ oc))
        (whisk_mem_webSpan (S := signature) (x := []) (y := [single, single] ++ oc) [single, single]
          [] hy
          rfl (List.append_nil _)) hn)
  · simp [mul_assoc]
  · simp [map_mul, layer, mul_assoc]
  · simp

/-- The rule for a tetravalent left corner. -/
theorem face_cross {oc w : List signature.Colour} {y r : signature.Diagram K}
    (hy : y ∈ webSpan K [] ([single, single] ++ oc)) (hr : r ∈ webSpan K [single, single] w) :
    DiagEq (relations v) [] ([single, single] ++ w ++ oc)
      (face K [single, single] oc (crossWeb K) y r)
      (face K [double] oc (slab K [] (.vertex 2) []) y r * whisk K [] (w ++ oc) (forkLeft K) -
        slab K [] (.cup single) [] * whisk K [single, single] [] (y * whisk K [] oc r)) := by
  have hm : whisk K [single, single] [] y *
      whisk K [] oc (slab K [single] (.cap single) [single] * r) ∈
        webSpan K (S := signature) [single, single] (w ++ oc) := by
    refine mul_mem_cells (whisk_mem_webSpan (S := signature) _ _ hy rfl rfl) ?_
    exact whisk_mem_webSpan (S := signature) (x := [single, single, single, single]) _ _
      (mul_mem_cells (y := [single, single]) (layer_mem_webSpan rfl rfl) hr) (by simp) (by simp)
  have hcl := cup_close v hy hr
  generalize hg : whisk K [single, single] [] y *
      whisk K [] oc (slab K [single] (.cap single) [single] * r) = m at hm hcl
  have hf : forkLeft K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hv : slab K [] (.vertex 2) [] ∈
      webSpan K (S := signature) [] ([double] ++ [single, single]) := layer_mem_webSpan rfl rfl
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hm' : whisk K [single, single] [] m ∈
      webSpan K (S := signature) [single, single, single, single] ([single, single] ++ (w ++ oc)) :=
    whisk_mem_webSpan (S := signature) _ _ hm (by simp) (by simp)
  have h1 := (crossWeb_left v).mul (DiagEq.refl hm')
  have h2 := (DiagEq.refl (rel := relations v) hv).mul (diagEq_exchange hm hf)
  have h3 := (DiagEq.refl (rel := relations v) hc).mul
    ((hcl.whisk [single, single] []).cast (x' := [single, single])
      (y' := [single, single] ++ (w ++ oc)) (by simp) (by simp))
  refine (DiagEq.of_eq ?_ ?_).trans ((h1.cast rfl (List.append_assoc _ _ _).symm).trans
    ((DiagEq.of_eq ?_ ?_).trans (((h2.sub h3).cast rfl (List.append_assoc _ _ _).symm).trans
      (DiagEq.of_eq ?_ ?_))))
  · exact face_mem (oa := [single, single]) (expandPiece_mem (.vertex none)) hy hr
  · simp [face, ← hg, map_mul, whisk_whisk]
  · exact List.append_assoc [single, single] w oc ▸ h1.mem_right
  · simp [sub_mul, map_mul, layer, mul_assoc]
  · exact List.append_assoc [single, single] w oc ▸ (h2.sub h3).mem_right
  · simp [face, ← hg, map_mul, whisk_whisk, mul_assoc]

/-- The closing by a third corner. -/
theorem side_mem {om : List signature.Colour} {z : signature.Diagram K}
    (hz : z ∈ webSpan K [] ([single] ++ om ++ [single])) :
    side K om z ∈ webSpan K [single, single] om := by
  refine mul_mem_cells (mul_mem_cells
    (y := [single, single] ++ om ++ [single, single]) (whisk_mem_webSpan (S := signature) _ _ hz rfl
      (by simp))
    (layer_mem_webSpan (y := om ++ [single, single]) ?_ ?_)) (layer_mem_webSpan ?_ ?_)
  all_goals simp [Piece.dom, Piece.cod]

/-- The rule for a tetravalent third corner. -/
theorem side_cross :
    DiagEq (relations v) [single, single] [single, single]
      (side K [single, single] (crossWeb K))
      (side K [double] (slab K [] (.vertex 1) []) * forkRight K -
        slab K [] (.cap single) [] * slab K [] (.cup single) []) := by
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hv : whisk K [single] [single] (slab K [] (.vertex 1) []) ∈
      webSpan K (S := signature) [single, single] [single, single, double, single, single] :=
    whisk_mem_webSpan (S := signature) (x := []) (y := [single, double, single]) _ _
      (layer_mem_webSpan rfl rfl) rfl rfl
  have hcaps : slab K [] (.cap single) [single, single, single, single] *
      slab K [single, single] (.cap single) [] ∈ webSpan K (S := signature)
        [single, single, single, single, single, single] [single, single] :=
    mul_mem_cells (y := [single, single, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have h0 := (((crossWeb_middle v).whisk [single] [single]).cast rfl rfl).mul
    (DiagEq.refl hcaps)
  -- the fork passes above the two caps
  have hfr : whisk K [] [single, single] (forkRight K) ∈ webSpan K
      (S := signature) [double, single, single] [single, single, single, single] :=
    whisk_mem_webSpan (S := signature) _ _ hf rfl rfl
  have h1 := ((DiagEq.refl (rel := relations v) hv).mul
    (((diagEq_exchange (rel := relations v) hfr hcap).symm.cast
      (x' := [single, single, double, single, single])
      (y' := [single, single, single, single]) rfl rfl).mul
      (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature) (l := [single, single]) (r := [])
        (p := .cap single) (y := [single, single]) rfl rfl))))
  have h1' := (DiagEq.refl (rel := relations v) hv).mul
    ((DiagEq.refl (layer_mem_webSpan (K := K) (S := signature)
      (x := [single, single, double, single, single]) (y := [double, single, single])
      (l := []) (r := [double, single, single]) (p := .cap single) rfl rfl)).mul
        ((diagEq_exchange (rel := relations v) hcap hf).cast rfl rfl))
  -- the inner cup passes above the two caps
  have hcu : whisk K [] [single, single] (slab K [] (.cup single) []) ∈ webSpan K
      (S := signature) [single, single] [single, single, single, single] :=
    whisk_mem_webSpan (S := signature) _ _ hc rfl rfl
  have hco : slab K [single] (.cup single) [single] ∈
      webSpan K (S := signature) [single, single] [single, single, single, single] :=
    layer_mem_webSpan rfl rfl
  have h2 := ((DiagEq.refl (rel := relations v) hco).mul
    (((diagEq_exchange (rel := relations v) hcu hcap).symm.cast
      (x' := [single, single, single, single])
      (y' := [single, single, single, single]) rfl rfl).mul
      (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature) (l := [single, single]) (r := [])
        (p := .cap single) (y := [single, single]) rfl rfl))))
  have hzig : DiagEq (relations v) [single, single] [single, single]
      (slab K [single] (.cup single) [single] * slab K [] (.cap single) [single, single]) 1 :=
    (straight_right v single [] [single]).cast rfl rfl
  have h2' := hzig.mul ((diagEq_exchange (rel := relations v) hcap hc).cast rfl rfl)
  refine (DiagEq.of_eq ?_ ?_).trans (h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans
    ((h1.sub h2).trans ((DiagEq.of_eq (h1.sub h2).mem_right ?_).trans
      ((h1'.sub h2').trans (DiagEq.of_eq (h1'.sub h2').mem_right ?_))))))
  · exact side_mem (expandPiece_mem (.vertex none))
  · simp [side, mul_assoc]
  · simp [map_mul, map_sub, whisk_whisk, layer, sub_mul, mul_assoc]
  · simp [layer, mul_assoc]
  · simp [side, layer, mul_assoc]

/-- The turn of a vertex, in the algebra of diagrams. -/
theorem diagEq_turn (i : Fin 3) (c : Strand) (t : List signature.Colour)
    (h : signature.legs i = c :: t)
    (hm : slab K [] (.cup c) [] * (slab K [c] (.vertex i) [c] * slab K [] (.cap c) (t ++ [c])) ∈
      webSpan K (S := signature) [] (t ++ [c]))
    (hm' : slab K [] (.vertex (i + 1)) [] ∈ webSpan K (S := signature) [] (t ++ [c])) :
    DiagEq (relations v) [] (t ++ [c])
      (slab K [] (.cup c) [] * (slab K [c] (.vertex i) [c] * slab K [] (.cap c) (t ++ [c])))
      (slab K [] (.vertex (i + 1)) []) := by
  refine ⟨hm, hm', mem_ideal_of_mem
    (Or.inl ⟨_, _, IsotopyMove.turn (S := signature) i c t h, ?_⟩)
    (Submodule.sub_mem _ hm hm')⟩
  simp [layerProd, layer]

/-- Closing by a trivalent corner is closing the right corner of a bigon. -/
theorem side_vertex :
    DiagEq (relations v) [single, single] [double]
      (side K [double] (slab K [] (.vertex 1) []))
      (whisk K [single, single] [] (slab K [] (.vertex 0) []) *
        whisk K [] [double] (slab K [single] (.cap single) [single] *
          slab K [] (.cap single) [])) := by
  have hv1 : slab K [] (.vertex 1) [] ∈ webSpan K (S := signature) [] [single, double, single] :=
    layer_mem_webSpan rfl rfl
  have hturn := (diagEq_turn v 0 single [single, double] rfl (mul_mem_cells
    (y := [single, single]) (layer_mem_webSpan rfl rfl) (mul_mem_cells
      (y := [single, single, single, double, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl))) hv1).cast (y' := [single, double, single]) rfl rfl
  have hcaps : slab K [] (.cap single) [double, single, single] *
      slab K [double] (.cap single) [] ∈ webSpan K (S := signature)
        [single, single, double, single, single] [double] :=
    mul_mem_cells (y := [double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have h0 := ((hturn.symm.whisk [single] [single]).cast rfl rfl).mul (DiagEq.refl hcaps)
  -- the left part after the cup
  have hn : slab K [single, single] (.vertex 0) [] *
      slab K [single] (.cap single) [single, double] * slab K [] (.cap single) [double] ∈
        webSpan K (S := signature) [single, single] [double] := by
    refine mul_mem_cells (y := [single, single, double]) (mul_mem_cells
      (y := [single, single, single, single, double]) ?_ ?_) ?_ <;>
      exact layer_mem_webSpan rfl rfl
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hco : slab K [single] (.cup single) [single] ∈
      webSpan K (S := signature) [single, single] [single, single, single, single] :=
    layer_mem_webSpan rfl rfl
  have h1 := (DiagEq.refl (rel := relations v) hco).mul
    ((diagEq_exchange (rel := relations v) hcap hn).cast rfl rfl)
  have hzig : DiagEq (relations v) [single, single] [single, single]
      (slab K [single] (.cup single) [single] * slab K [single, single] (.cap single) []) 1 :=
    (straight_left v single [single] []).cast rfl rfl
  have h2 := hzig.mul (DiagEq.refl hn)
  refine (DiagEq.of_eq ?_ ?_).trans (h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans
    (h1.trans ((DiagEq.of_eq h1.mem_right ?_).trans (h2.trans (DiagEq.of_eq h2.mem_right ?_))))))
  · exact side_mem hv1
  · simp [side, mul_assoc]
  · simp [map_mul, layer, mul_assoc]
  · simp [map_mul, layer, mul_assoc]
  · simp [map_mul, layer, mul_assoc]

/-- The left part of the turn into the vertex `[2, 1, 1]`. -/
theorem turn_two :
    DiagEq (relations v) [] [double, single, single]
      (slab K [] (.cup single) [] * (slab K [single] (.vertex 1) [single] *
        slab K [] (.cap single) [double, single, single]))
      (slab K [] (.vertex 2) []) :=
  (diagEq_turn v 1 single [double, single] rfl (mul_mem_cells
    (y := [single, single]) (layer_mem_webSpan rfl rfl) (mul_mem_cells
      (y := [single, single, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl))) (layer_mem_webSpan rfl rfl)).cast rfl rfl

/-- The mirror of a lollipop is zero. -/
theorem lollipop_left :
    DiagEq (relations v) [] [double]
      (slab K [] (.vertex 2) [] * slab K [double] (.cap single) []) 0 := by
  have hcap : slab K [double] (.cap single) [] ∈
      webSpan K (S := signature) [double, single, single] [double] := layer_mem_webSpan rfl rfl
  have hcup : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have h0 := ((turn_two v).mul (DiagEq.refl hcap)).symm
  have h1 := (DiagEq.refl (rel := relations v) hcup).mul (side_vertex v)
  have h2 := cup_close v (oc := [double]) (w := [])
    (y := slab K [] (.vertex 0) []) (r := slab K [] (.cap single) [])
    (layer_mem_webSpan rfl rfl) (layer_mem_webSpan rfl rfl)
  have hl : DiagEq (relations v) [] [double]
      (slab K [] (.vertex 0) [] * slab K [] (.cap single) [double]) 0 := by
    refine diagEq_of_rel (rel := relations v) ?_ ?_ (zero_mem _)
    · show Relation v _ _ _
      rw [sub_zero, show slab K [] (.vertex 0) [] * slab K [] (.cap single) [double] =
        layerProd K lollipopLayers by simp [lollipopLayers, layerProd, layer]]
      exact .lollipop
    · exact mul_mem_cells (y := [single, single, double]) (layer_mem_webSpan rfl rfl)
        (layer_mem_webSpan rfl rfl)
  refine h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans (h1.trans ((h2.cast rfl rfl).trans
    ((DiagEq.of_eq h2.mem_right ?_).trans hl))))
  · simp [side, layer, mul_assoc]
  · simp [layer]

/-- Cutting the trivalent third corner off a triangle leaves a bigon. -/
theorem face_double_cap {oc : List signature.Colour} {y : signature.Diagram K}
    (hy : y ∈ webSpan K [] ([single, single] ++ oc)) :
    DiagEq (relations v) [] ([double] ++ oc)
      (y * whisk K [] oc (side K [double] (slab K [] (.vertex 1) [])))
      (face K [double] oc (slab K [] (.vertex 2) []) y (slab K [] (.cap single) [])) := by
  have hv1 : slab K [] (.vertex 1) [] ∈ webSpan K (S := signature) [] [single, double, single] :=
    layer_mem_webSpan rfl rfl
  have hcup : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  -- the bend of the turned vertex
  have hb : slab K [single] (.vertex 1) [] * slab K [] (.cap single) [double, single] ∈
      webSpan K (S := signature) [single] [double, single] :=
    mul_mem_cells (y := [single, single, double, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hwb : whisk K [] [single] (slab K [single] (.vertex 1) [] *
      slab K [] (.cap single) [double, single]) ∈
        webSpan K (S := signature) [single, single] [double, single, single] :=
    whisk_mem_webSpan (S := signature) _ _ hb rfl rfl
  have hin : slab K [] (.cap single) [single] ∈
      webSpan K (S := signature) [single, single, single] [single] := layer_mem_webSpan rfl rfl
  have hr : slab K [double] (.cap single) [] ∈
      webSpan K (S := signature) [double, single, single] [double] := layer_mem_webSpan rfl rfl
  have h0 := (cup_close v hy (side_mem (om := [double]) hv1)).symm
  have h1 := ((diagEq_exchange (rel := relations v) hin hb).mul
    (DiagEq.refl hr)).symm.cast (x' := [single, single, single, single]) (y' := [double]) rfl rfl
  have h2 := (DiagEq.refl (rel := relations v) hcup).mul
    ((DiagEq.refl (rel := relations v) (whisk_mem_webSpan (S := signature) (x' := [single, single])
      (y' := [single, single] ++ ([single, single] ++ oc)) [single, single] [] hy
        rfl (by simp))).mul ((h1.whisk [] oc).cast (by simp) rfl))
  have h3 := (((diagEq_exchange (rel := relations v) hy hwb).symm.mul (DiagEq.refl
    (whisk_mem_webSpan (S := signature) (x := [double, single, single, single, single]) (y :=
      [double])
      (y' := [double] ++ oc) [] oc (mul_mem_cells (y := [double, single, single])
        (layer_mem_webSpan (K := K) (S := signature) (l := [double, single]) (r := [single])
          (p := .cap single) rfl rfl) hr) (by simp) (by simp)))).cast rfl rfl)
  have h3' := (DiagEq.refl (rel := relations v) hcup).mul (h3.cast (by simp) rfl)
  have h4 := (turn_two v).mul ((DiagEq.refl (rel := relations v)
    (whisk_mem_webSpan (S := signature) (x := [single, single]) (y := oc)
      (x' := [double, single, single]) (y' := [double] ++ oc) [double] []
      (mul_mem_cells (y := [single, single] ++ ([single, single] ++ oc))
        (whisk_mem_webSpan (S := signature) (x := []) (y := [single, single] ++ oc) [single, single]
          [] hy
          rfl (List.append_nil _))
        (whisk_mem_webSpan (S := signature) (x := [single, single, single, single]) (y := []) [] oc
          (mul_mem_cells (y := [single, single]) (layer_mem_webSpan (K := K) (S := signature)
            (l := [single]) (r := [single]) (p := .cap single) rfl rfl)
            (layer_mem_webSpan (K := K) (S := signature) (l := []) (r := [])
              (p := .cap single) rfl rfl)) (by simp) (by simp))) (by simp) (by simp))).cast
      (x' := [double, single, single]) (by simp) rfl)
  refine h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans (h2.trans ((DiagEq.of_eq h2.mem_right
    ?_).trans (h3'.trans ((DiagEq.of_eq h3'.mem_right ?_).trans
      (h4.trans (DiagEq.of_eq h4.mem_right ?_)))))))
  · simp [side, map_mul, layer, mul_assoc]
  · simp [map_mul, layer, mul_assoc]
  · simp [map_mul, whisk_whisk, layer, mul_assoc]
  · simp [face, map_mul, whisk_whisk, layer]

/-- A bigon of two trivalent corners. -/
theorem face_bigon :
    DiagEq (relations v) [] [double, double]
      (face K [double] [double] (slab K [] (.vertex 2) []) (slab K [] (.vertex 0) [])
        (slab K [] (.cap single) []))
      (-(qInt v 2 ^ 2) • slab K [] (.cup double) []) := by
  have hv : slab K [] (.vertex 2) [] ∈
      webSpan K (S := signature) [] (double :: [single, single]) := layer_mem_webSpan rfl rfl
  have hrest : slab K [double, single, single] (.vertex 0) [] *
      (slab K [double, single] (.cap single) [single, double] *
        slab K [double] (.cap single) [double]) ∈
        webSpan K (S := signature) [double, single, single] [double, double] := by
    refine mul_mem_cells (y := [double, single, single, single, single, double]) ?_
      (mul_mem_cells (y := [double, single, single, double]) ?_ ?_) <;>
      exact layer_mem_webSpan rfl rfl
  have h1 := ((cup_bend (relations v) (a := (double : signature.Colour)) hv).mul
    (DiagEq.refl hrest)).symm
  have hbig : DiagEq (relations v) [double] [double] (layerProd K bigonLayers)
      (-(qInt v 2 ^ 2) • (1 : signature.Diagram K)) := by
    refine diagEq_of_rel (rel := relations v) ?_ (prod_mem_cells ?_)
      (Submodule.smul_mem _ _ (one_mem_cells () _))
    · show Relation v _ _ _
      rw [neg_smul, sub_neg_eq_add]
      exact .bigon
    · repeat' constructor
  have h2 := (DiagEq.refl (rel := relations v) (layer_mem_webSpan (K := K) (S := signature)
    (x := []) (y := [double, double]) (l := []) (r := []) (p := .cup double) rfl rfl)).mul
      ((hbig.whisk [double] []).cast rfl rfl)
  refine (DiagEq.of_eq ?_ ?_).trans (h1.trans ((DiagEq.of_eq h1.mem_right ?_).trans
    (h2.trans (DiagEq.of_eq h2.mem_right ?_))))
  · exact face_mem (oa := [double]) (oc := [double]) (w := []) hv (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  · simp [face, map_mul, layer]
  · simp [bigonLayers, layerProd, layer, map_mul, mul_assoc]
  · simp [map_smul]

/-- A cup of double strands with both ends forked is `H`. -/
theorem cup_forks :
    DiagEq (relations v) [] [single, single, single, single]
      (slab K [] (.cup double) [] * whisk K [double] [] (forkRight K) *
        whisk K [] [single, single] (forkLeft K))
      (layerProd K hLayers) := by
  have hc : slab K [] (.cup double) [] ∈ webSpan K (S := signature) [] [double, double] :=
    layer_mem_webSpan rfl rfl
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hg : forkLeft K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hv0 : slab K [] (.vertex 0) [] ∈ webSpan K (S := signature) [] [single, single, double] :=
    layer_mem_webSpan rfl rfl
  have hv0f : whisk K [single, single] [] (forkRight K) ∈ webSpan K
      (S := signature) [single, single, double] [single, single, single, single] :=
    whisk_mem_webSpan (S := signature) _ _ hf rfl rfl
  have h1 := (DiagEq.refl (rel := relations v) hc).mul
    ((diagEq_exchange (rel := relations v) hf hg).symm.cast rfl rfl)
  have h2 := ((diagEq_exchange (rel := relations v) hc hv0).symm.mul
    (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature)
      (y := [single, single, double]) (l := [single, single]) (r := [double])
      (p := .cap double) rfl rfl))).mul (DiagEq.refl hv0f)
  have hzig : DiagEq (relations v) [single, single, double] [single, single, double]
      (slab K [single, single, double] (.cup double) [] *
        slab K [single, single] (.cap double) [double]) 1 :=
    (straight_right v double [single, single] []).cast rfl rfl
  have h3 := ((DiagEq.refl (rel := relations v) hv0).mul hzig).mul (DiagEq.refl hv0f)
  refine (DiagEq.of_eq ?_ ?_).trans (h1.trans ((DiagEq.of_eq h1.mem_right ?_).trans (h2.trans
    ((DiagEq.of_eq h2.mem_right ?_).trans (h3.trans (DiagEq.of_eq h3.mem_right ?_))))))
  · exact mul_mem_cells (mul_mem_cells hc (whisk_mem_webSpan (S := signature) _ _ hf rfl rfl))
      (whisk_mem_webSpan (S := signature) _ _ hg rfl rfl)
  · simp [mul_assoc]
  · simp [forkLeft, map_mul, layer, mul_assoc]
  · simp [layer, mul_assoc]
  · simp [forkRight, hLayers, layerProd, layer, map_mul]

/-- The value of a single loop with its sign changed, `v⁴ + v² + v⁻² + v⁻⁴`. -/
abbrev loopValue : K :=
  ((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
    ((v ^ (-4 : ℤ) : Kˣ) : K)

/-- An arc on two neighbouring legs of a tetravalent vertex leaves a multiple of an arc. -/
theorem crossWeb_cap :
    DiagEq (relations v) [] [single, single]
      (crossWeb K * slab K [] (.cap single) [single, single])
      (loopValue v • slab K [] (.cup single) []) := by
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hv0 : slab K [] (.vertex 0) [] ∈ webSpan K (S := signature) [] [single, single, double] :=
    layer_mem_webSpan rfl rfl
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hl : DiagEq (relations v) [] [double]
      (slab K [] (.vertex 0) [] * slab K [] (.cap single) [double]) 0 := by
    refine diagEq_of_rel (rel := relations v) ?_ ?_ (zero_mem _)
    · show Relation v _ _ _
      rw [sub_zero, show slab K [] (.vertex 0) [] * slab K [] (.cap single) [double] =
        layerProd K lollipopLayers by simp [lollipopLayers, layerProd, layer]]
      exact .lollipop
    · exact mul_mem_cells (y := [single, single, double]) hv0 (layer_mem_webSpan rfl rfl)
  have hloop : DiagEq (relations v) [] []
      (slab K [] (.cup single) [] * slab K [] (.cap single) [])
      (-loopValue v • (1 : signature.Diagram K)) := by
    refine diagEq_of_rel (rel := relations v) ?_ (mul_mem_cells hc hcap)
      (Submodule.smul_mem _ _ (one_mem_cells () _))
    show Relation v _ _ _
    rw [neg_smul, sub_neg_eq_add]
    exact .singleLoop
  have h0 := (DiagEq.refl (rel := relations v) hv0).mul
    ((diagEq_exchange (rel := relations v) hf hcap).symm.cast (x' := [single, single, double])
      (y' := [single, single]) rfl rfl)
  have h1 := h0.trans ((DiagEq.of_eq (m' := slab K [] (.vertex 0) [] *
      slab K [] (.cap single) [double] * forkRight K) h0.mem_right
      (by simp [layer, mul_assoc])).trans (hl.mul (DiagEq.refl hf)))
  have h2 := (DiagEq.refl (rel := relations v) hc).mul
    ((diagEq_exchange (rel := relations v) hc hcap).symm.cast (x' := [single, single])
      (y' := [single, single]) rfl rfl)
  have h3 := h2.trans ((DiagEq.of_eq h2.mem_right (by simp [layer, mul_assoc])).trans
    (hloop.mul (DiagEq.refl hc)))
  refine (DiagEq.of_eq ?_ ?_).trans ((h1.sub h3).trans (DiagEq.of_eq (h1.sub h3).mem_right ?_))
  · exact mul_mem_cells (y := [single, single, single, single])
      (expandPiece_mem (.vertex none)) (layer_mem_webSpan rfl rfl)
  · simp [crossWeb_right, layer, sub_mul, mul_assoc]
  · rw [zero_mul, zero_sub, smul_mul_assoc, one_mul, neg_smul, neg_neg]

/-- A trivalent triangle with the first corner on the left, the last on the right, is zero. -/
theorem face_triangle :
    DiagEq (relations v) [] [double, double, double]
      (face K [double] [double] (slab K [] (.vertex 2) []) (slab K [] (.vertex 0) [])
        (side K [double] (slab K [] (.vertex 1) []))) 0 := by
  have e : face K [double] [double] (slab K [] (.vertex 2) []) (slab K [] (.vertex 0) [])
      (side K [double] (slab K [] (.vertex 1) [])) = layerProd K triangleLayers := by
    simp [face, side, triangleLayers, layerProd, layer, map_mul, mul_assoc]
  rw [e]
  refine diagEq_of_rel (rel := relations v) ?_ (prod_mem_cells (by repeat' constructor))
    (zero_mem _)
  show Relation v _ _ _
  rw [sub_zero]
  exact .triangle

/-- A bigon of a trivalent and a tetravalent corner is a multiple of a forked double cup. -/
theorem face_bigon_cross :
    DiagEq (relations v) [] [double, single, single]
      (face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K)
        (slab K [] (.cap single) []))
      (-(qInt v 2 ^ 2) • (slab K [] (.cup double) [] * whisk K [double] [] (forkRight K))) := by
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hcu : whisk K [double] [] (forkRight K) ∈
      webSpan K (S := signature) [double, double] [double, single, single] :=
    whisk_mem_webSpan (S := signature) (x := [double]) (y := [single, single]) _ _
      (mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
        (layer_mem_webSpan rfl rfl)) rfl rfl
  have hc : whisk K [double] [] (slab K [] (.cup single) []) ∈
      webSpan K (S := signature) [double] [double, single, single] :=
    whisk_mem_webSpan (S := signature) (x := []) (y := [single, single]) _ _
      (layer_mem_webSpan rfl rfl) rfl rfl
  have h0 := (face_double_cross v hcap).cast (y' := [double, single, single]) rfl rfl
  have h1 := ((face_bigon v).mul (DiagEq.refl hcu)).sub
    ((lollipop_left v).mul (DiagEq.refl hc))
  refine h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans
    (h1.trans (DiagEq.of_eq h1.mem_right ?_)))
  · simp [layer]
  · rw [zero_mul, sub_zero, smul_mul_assoc]

/-- Two tetravalent vertices joined by two arcs are a combination of one of them and the pairing
of the legs of each with each other. -/
theorem crossWeb_bigon :
    DiagEq (relations v) [] [single, single, single, single]
      (face K [single, single] [single, single] (crossWeb K) (crossWeb K)
        (slab K [] (.cap single) []))
      (-(qInt v 2 ^ 2) • crossWeb K - (qInt v 2 ^ 2 + loopValue v) • layerProd K aLayers) := by
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hX : crossWeb K ∈ webSpan K (S := signature) [] [single, single, single, single] :=
    expandPiece_mem (.vertex none)
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hg : whisk K [] [single, single] (forkLeft K) ∈
      webSpan K (S := signature) [double, single, single] [single, single, single, single] :=
    whisk_mem_webSpan (S := signature) (x := [double]) (y := [single, single]) _ _
      (mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
        (layer_mem_webSpan rfl rfl)) rfl rfl
  have hfirst : DiagEq (relations v) [] [single, single, single, single]
      (face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K)
        (slab K [] (.cap single) []) * whisk K [] [single, single] (forkLeft K))
      (-(qInt v 2 ^ 2) • layerProd K hLayers) := by
    have h := (face_bigon_cross v).mul (DiagEq.refl hg)
    refine (h.trans (DiagEq.of_eq h.mem_right ?_)).trans ((cup_forks v).smul _)
    rw [smul_mul_assoc]
  -- the arc cut off
  have hsecond : DiagEq (relations v) [] [single, single, single, single]
      (slab K [] (.cup single) [] * whisk K [single, single] []
        (crossWeb K * slab K [] (.cap single) [single, single]))
      (loopValue v • layerProd K aLayers) := by
    have h := (DiagEq.refl (rel := relations v) hc).mul
      (((crossWeb_cap v).whisk [single, single] []).cast (x' := [single, single])
        (y' := [single, single, single, single]) rfl rfl)
    refine h.trans (DiagEq.of_eq h.mem_right ?_)
    rw [map_smul, mul_smul_comm]
    simp [aLayers, layerProd, layer]
  have h : DiagEq (relations v) [] [single, single, single, single]
      (face K [single, single] [single, single] (crossWeb K) (crossWeb K)
        (slab K [] (.cap single) []))
      (face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K)
          (slab K [] (.cap single) []) * whisk K [] [single, single] (forkLeft K) -
        slab K [] (.cup single) [] * whisk K [single, single] []
          (crossWeb K * slab K [] (.cap single) [single, single])) := by
    have h := (face_cross v (oc := [single, single]) (w := []) hX hcap).cast
      (y' := [single, single, single, single]) rfl rfl
    refine h.trans (DiagEq.of_eq h.mem_right ?_)
    simp [layer]
  refine (h.trans (hfirst.sub hsecond)).trans (DiagEq.of_eq (hfirst.sub hsecond).mem_right ?_)
  simp only [crossWeb, smul_sub, add_smul, neg_smul]
  abel

end Skein.B2
