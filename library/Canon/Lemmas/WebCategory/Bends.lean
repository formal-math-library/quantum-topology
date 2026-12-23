/-
Vertices with two legs and their bends in a category of planar webs.
-/
import Canon.Lemmas.WebCategory.DiagEq

/-!
# Bending vertices with two legs

* `Skein.PlanarWebCategory.bendLeft`, `Skein.PlanarWebCategory.bendRight`: a vertex with two
  legs, one of them bent down on the left or on the right.
* `Skein.PlanarWebCategory.cup_bend`, `Skein.PlanarWebCategory.cup_bendLeft`: bending back gives
  the diagram, the vertex.
* `Skein.PlanarWebCategory.bendRight_diagEq`: the right bend is the left bend of the turn.
* `Skein.PlanarWebCategory.cup_bendLeft_cap`: a bend behind a zigzag.
-/

universe u

open PresentedBicategory Skein Skein.PlanarWebSignature

namespace Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (rel : S.Relations K)

/-- A member of the webs given by one layer. -/
theorem layer_mem_webSpan {l r x y : List S.Colour} {p : S.Piece} (hx : x = l ++ p.dom ++ r)
    (hy : y = l ++ p.cod ++ r) : layer K l p r ∈ webSpan K x y :=
  ι_mem_cells ⟨rfl, rfl, hx, hy.symm⟩

/-- A combination of diagrams with strands beside it. -/
theorem whisk_mem_webSpan {x y x' y' : List S.Colour} {m : S.Diagram K} (u v : List S.Colour)
    (h : m ∈ webSpan K x y) (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') :
    PresentedBicategory.whisk K u v m ∈ webSpan K x' y' := by
  subst hx hy
  exact whisk_mem_cells u v h

/-- A layer with strands beside it. -/
theorem whisk_layer (u w l r : List S.Colour) (p : S.Piece) :
    PresentedBicategory.whisk K u w (layer K l p r) = layer K (u ++ l) p (r ++ w) :=
  whisk_ι u w _

/-- The zigzag with a cup on the left is straight. -/
theorem diagEq_zigzagLeft (c : S.Colour) : DiagEq rel [c] [c]
    (layer K [] (.cup c) [c] * layer K [c] (.cap (S.dual c)) []) 1 := by
  refine ⟨?_, one_mem_cells_of_eq () rfl, ?_⟩
  · exact mul_mem_cells (y := [c, S.dual c, c]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl)
  · refine mem_ideal_of_mem (Or.inl ⟨_, _, .zigzagLeft c, by simp [layerProd, layer]⟩) ?_
    exact Submodule.sub_mem _ (mul_mem_cells (y := [c, S.dual c, c]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl)) (one_mem_cells_of_eq () rfl)

/-- The zigzag with a cup on the right is straight. -/
theorem diagEq_zigzagRight (c : S.Colour) : DiagEq rel [c] [c]
    (layer K [c] (.cup (S.dual c)) [] * layer K [] (.cap c) [c]) 1 := by
  have h : layer K [c] (.cup (S.dual c)) [] * layer K [] (.cap c) [c] ∈ webSpan K [c] [c] :=
    mul_mem_cells (y := [c, S.dual c, c])
      (layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual])) (layer_mem_webSpan rfl rfl)
  refine ⟨h, one_mem_cells_of_eq () rfl, mem_ideal_of_mem
    (Or.inl ⟨_, _, .zigzagRight c, by simp [layerProd, layer]⟩)
    (Submodule.sub_mem _ h (one_mem_cells_of_eq () rfl))⟩

variable (K) in
/-- A vertex with legs `a`, `b` and the leg `a` bent down on the left. -/
def bendLeft (v : S.Vertex) (a b : S.Colour) : S.Diagram K :=
  layer K [S.dual a] (.vertex v) [] * layer K [] (.cap (S.dual a)) [b]

variable (K) in
/-- A vertex with legs `a`, `b` and the leg `b` bent down on the right. -/
def bendRight (v : S.Vertex) (a b : S.Colour) : S.Diagram K :=
  layer K [] (.vertex v) [S.dual b] * layer K [a] (.cap b) []

/-- The boundary words of a left bend. -/
theorem bendLeft_mem {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    bendLeft K v a b ∈ webSpan K [S.dual a] [b] :=
  mul_mem_cells (y := [S.dual a, a, b]) (layer_mem_webSpan rfl (by simp [Piece.cod, hv]))
    (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl)

/-- The boundary words of a right bend. -/
theorem bendRight_mem {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    bendRight K v a b ∈ webSpan K [S.dual b] [a] :=
  mul_mem_cells (y := [a, b, S.dual b]) (layer_mem_webSpan rfl (by simp [Piece.cod, hv]))
    (layer_mem_webSpan (by simp [Piece.dom]) (by simp [Piece.cod]))

/-- A first strand bent down on the left and up again by a cup is straight. -/
theorem cup_bend {a : S.Colour} {x w : List S.Colour} {m : S.Diagram K}
    (hm : m ∈ webSpan K x (a :: w)) :
    DiagEq rel x (a :: w)
      (layer K [] (.cup a) x *
        PresentedBicategory.whisk K [a] []
          (PresentedBicategory.whisk K [S.dual a] [] m * layer K [] (.cap (S.dual a)) w)) m := by
  have hcm : layer K [] (.cup a) [] ∈ webSpan K [] [a, S.dual a] := layer_mem_webSpan rfl rfl
  have hcap : layer K [a] (.cap (S.dual a)) w ∈
      webSpan K ([a, S.dual a] ++ (a :: w)) (a :: w) :=
    layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod])
  have e2 := (diagEq_exchange (rel := rel) hm hcm).mul (DiagEq.refl (rel := rel) hcap)
  simp only [whisk_nil, whisk_layer, List.nil_append] at e2
  have e3 := (DiagEq.refl (rel := rel) hm).mul ((diagEq_zigzagLeft rel a).whisk [] w)
  simp only [map_mul, map_one, whisk_layer, List.nil_append, List.append_nil,
    List.cons_append] at e3
  refine (DiagEq.of_eq ?_ ?_).trans (e2.trans (DiagEq.trans (DiagEq.of_eq e2.mem_right ?_)
    (e3.trans (DiagEq.of_eq e3.mem_right (mul_one _)))))
  · refine mul_mem_cells (y := [a, S.dual a] ++ x) (layer_mem_webSpan (by simp [Piece.dom])
      (by simp [Piece.cod])) (whisk_mem_webSpan (x := S.dual a :: x) (y := w) [a] []
        (mul_mem_cells (y := S.dual a :: a :: w) (whisk_mem_webSpan _ _ hm (by simp) (by simp))
          (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod])))
        (by simp) (by simp))
  · simp [map_mul, whisk_whisk, whisk_layer, mul_assoc]
  · simp [mul_assoc]

/-- A cup and a left bend give back the vertex. -/
theorem cup_bendLeft {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    DiagEq rel [] [a, b]
      (layer K [] (.cup a) [] * PresentedBicategory.whisk K [a] [] (bendLeft K v a b))
      (layer K [] (.vertex v) []) := by
  have hvm : layer K [] (.vertex v) [] ∈ webSpan K [] (a :: [b]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, hv])
  have h := cup_bend rel hvm
  simp only [whisk_layer, List.append_nil] at h
  exact h

/-- The right bend of a vertex is the left bend of the turned vertex. -/
theorem bendRight_diagEq {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    DiagEq rel [S.dual b] [a] (bendRight K v a b) (bendLeft K (S.turn v) b a) := by
  have hw : S.legs (S.turn v) = [b, a] := by rw [S.legs_turn, hv]; rfl
  have hww : S.turn (S.turn v) = v := by
    have h := S.turn_iterate v
    rw [hv] at h
    exact h
  have hd : S.dual (S.dual b) = b := S.dual_dual b
  -- the turn of the turned vertex
  have hwm : layer K [S.dual b] (.vertex (S.turn v)) [b] ∈
      webSpan K [S.dual b, b] [S.dual b, b, a, b] :=
    layer_mem_webSpan (by simp [Piece.dom]) (by simp [Piece.cod, hw])
  have hc : layer K [] (.cup (S.dual b)) [] ∈ webSpan K [] [S.dual b, b] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, hd])
  have hp : layer K [] (.cap (S.dual b)) [a, b] ∈ webSpan K [S.dual b, b, a, b] [a, b] :=
    layer_mem_webSpan (by simp [Piece.dom, hd]) rfl
  have t : DiagEq rel [] [a, b]
      (layer K [] (.cup (S.dual b)) [] *
        (layer K [S.dual b] (.vertex (S.turn v)) [b] * layer K [] (.cap (S.dual b)) [a, b]))
      (layer K [] (.vertex v) []) := by
    have hmove := IsotopyMove.turn (S := S) (S.turn v) b [a] hw
    rw [hww] at hmove
    have h1 := mul_mem_cells hc (mul_mem_cells hwm hp)
    have h2 : layer K [] (.vertex v) [] ∈ webSpan K [] [a, b] :=
      layer_mem_webSpan rfl (by simp [Piece.cod, hv])
    refine ⟨h1, h2, mem_ideal_of_mem (Or.inl ⟨_, _, hmove, ?_⟩) (Submodule.sub_mem _ h1 h2)⟩
    simp [layerProd, layer]
  have hcap : layer K [a] (.cap b) [] ∈ webSpan K [a, b, S.dual b] [a] :=
    layer_mem_webSpan (by simp [Piece.dom]) (by simp [Piece.cod])
  have t2 := (t.whisk [] [S.dual b]).mul (DiagEq.refl (rel := rel) hcap)
  simp only [map_mul, whisk_layer, List.nil_append, List.cons_append] at t2
  -- move the vertex and the cap on the left above the cap on the right
  have hA : bendLeft K (S.turn v) b a ∈ webSpan K [S.dual b] [a] := by
    have h := bendLeft_mem (K := K) hw
    exact h
  have hB : layer K [] (.cap b) [] ∈ webSpan K [b, S.dual b] [] := layer_mem_webSpan rfl rfl
  have e1 := diagEq_exchange (rel := rel) hB hA
  simp only [bendLeft, map_mul, whisk_layer, List.nil_append, List.append_nil,
    List.cons_append] at e1
  have hcup' : layer K [] (.cup (S.dual b)) [S.dual b] ∈
      webSpan K [S.dual b] ([S.dual b] ++ [b, S.dual b]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, hd])
  have e2 := (DiagEq.refl (rel := rel) hcup').mul e1
  have e3 := (diagEq_zigzagLeft rel (S.dual b)).mul
    (DiagEq.refl (rel := rel) hA)
  simp only [hd] at e3
  have hbr := bendRight_mem (K := K) hv
  refine ((DiagEq.of_eq hbr ?_).trans (t2.symm.trans (DiagEq.of_eq t2.mem_left ?_))).trans
    ((e2.cast rfl rfl).trans ((DiagEq.of_eq e2.mem_right ?_).trans
      (e3.trans (DiagEq.of_eq e3.mem_right (one_mul _)))))
  · simp [bendRight]
  · simp [mul_assoc]
  · simp [bendLeft, mul_assoc]

/-- A bend followed by the pairing with a bent strand is a bend behind a zigzag. -/
theorem cup_bendLeft_cap {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    DiagEq rel [S.dual a] [b]
      (layer K [] (.cup b) [S.dual a] *
        PresentedBicategory.whisk K [b] []
          (PresentedBicategory.whisk K [S.dual b] [] (bendLeft K v a b) *
            layer K [] (.cap (S.dual b)) []))
      (bendLeft K v a b) := by
  have hA := bendLeft_mem (K := K) hv
  have hC : layer K [] (.cup b) [] ∈ webSpan K [] [b, S.dual b] := layer_mem_webSpan rfl rfl
  have hP : layer K [b] (.cap (S.dual b)) [] ∈ webSpan K ([b, S.dual b] ++ [b]) [b] :=
    layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod])
  have e1 := (diagEq_exchange (rel := rel) hA hC).mul (DiagEq.refl (rel := rel) hP)
  simp only [whisk_nil, whisk_layer, List.nil_append] at e1
  have e2 := (DiagEq.refl (rel := rel) hA).mul (diagEq_zigzagLeft rel b)
  refine ((DiagEq.of_eq ?_ ?_).trans (e1.trans (DiagEq.of_eq e1.mem_right ?_))).trans
    (e2.trans (DiagEq.of_eq e2.mem_right (mul_one _)))
  · refine mul_mem_cells (y := [b, S.dual b, S.dual a]) (layer_mem_webSpan rfl rfl)
      (whisk_mem_webSpan (x := [S.dual b, S.dual a]) (y := []) [b] [] ?_ rfl rfl)
    exact mul_mem_cells (y := [S.dual b, b]) (whisk_mem_webSpan _ _ hA rfl rfl)
      (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl)
  · simp [map_mul, whisk_layer, whisk_whisk, mul_assoc]
  · simp [mul_assoc]

/-- A cup under a vertex with the first leg bent down turns the vertex. -/
theorem cup_turn {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    DiagEq rel [] [b, a]
      (layer K [] (.cup (S.dual a)) [] * PresentedBicategory.whisk K [] [a] (bendLeft K v a b))
      (layer K [] (.vertex (S.turn v)) []) := by
  have h1 : layer K [] (.cup (S.dual a)) [] *
      PresentedBicategory.whisk K [] [a] (bendLeft K v a b) ∈ webSpan K [] [b, a] :=
    mul_mem_cells (y := [S.dual a, a]) (layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual]))
      (whisk_mem_webSpan [] [a] (bendLeft_mem hv) rfl rfl)
  have h2 : layer K [] (.vertex (S.turn v)) [] ∈ webSpan K [] [b, a] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, S.legs_turn, hv])
  refine ⟨h1, h2, mem_ideal_of_mem (Or.inl ⟨_, _, IsotopyMove.turn (S := S) v a [b] hv, ?_⟩)
    (Submodule.sub_mem _ h1 h2)⟩
  simp [layerProd, bendLeft, map_mul, layer]

/-- A bend under a cap moves to the other strand of the cap and turns. -/
theorem bend_cap {v : S.Vertex} {a b : S.Colour} (hv : S.legs v = [a, b]) :
    DiagEq rel [S.dual a, S.dual b] []
      (PresentedBicategory.whisk K [] [S.dual b] (bendLeft K v a b) * layer K [] (.cap b) [])
      (PresentedBicategory.whisk K [S.dual a] [] (bendLeft K (S.turn v) b a) *
        layer K [] (.cap (S.dual a)) []) := by
  have hcb : layer K [] (.cap b) [] ∈ webSpan K [b, S.dual b] [] := layer_mem_webSpan rfl rfl
  have hca : layer K [] (.cap (S.dual a)) [] ∈ webSpan K [S.dual a, a] [] :=
    layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl
  have hV : layer K [S.dual a] (.vertex v) [S.dual b] ∈
      webSpan K [S.dual a, S.dual b] ([S.dual a, a] ++ [b, S.dual b]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, hv])
  have e1 := (DiagEq.refl (rel := rel) hV).mul (diagEq_exchange (rel := rel) hcb hca)
  simp only [whisk_layer, List.nil_append, List.append_nil] at e1
  have e2 := ((bendRight_diagEq rel hv (K := K)).whisk [S.dual a] []).mul
    (DiagEq.refl (rel := rel) hca)
  refine ((DiagEq.of_eq ?_ ?_).trans (e1.trans (DiagEq.of_eq e1.mem_right ?_))).trans e2
  · exact mul_mem_cells (y := [b, S.dual b])
      (whisk_mem_webSpan [] [S.dual b] (bendLeft_mem hv) rfl rfl) hcb
  · simp [bendLeft, map_mul, whisk_layer, mul_assoc]
  · simp [bendRight, map_mul, whisk_layer, mul_assoc]

end Skein.PlanarWebCategory
