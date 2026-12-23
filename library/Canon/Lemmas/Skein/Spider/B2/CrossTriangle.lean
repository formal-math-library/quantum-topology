/-
A triangle of three tetravalent vertices of the B2 spider.
-/
import Canon.Lemmas.Skein.Spider.B2.Corners
import Mathlib.Tactic.Ring

/-!
# A triangle of three tetravalent vertices

Expanding each corner of a triangle of tetravalent vertices leaves a triangle of trivalent
corners, which is zero, bigons, lollipops and a loop.

* `Skein.B2.crossWeb_triangle`: the combination of a tetravalent vertex beside an arc, in the
  three positions, and of three arcs.
-/

universe u

open PresentedBicategory

namespace Skein.B2

open PlanarWebSignature PlanarWebCategory QuantumGroup Strand

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- A fork turned on the left is the fork turned on the right. -/
theorem forkLeft_diagEq_forkRight :
    DiagEq (relations v) [double] [single, single] (forkLeft K) (forkRight K) := by
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hcap : slab K [] (.cap double) [] ∈ webSpan K (S := signature) [double, double] [] :=
    layer_mem_webSpan rfl rfl
  have ht := (diagEq_turn v 2 double [single, single] rfl
    (mul_mem_cells (y := [double, double]) (layer_mem_webSpan rfl rfl) (mul_mem_cells
      (y := [double, double, single, single, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl))) (layer_mem_webSpan rfl rfl)).symm.cast
        (y' := [single, single, double]) rfl rfl
  have h1 := ((ht.whisk [] [double]).cast (x' := [double])
    (y' := [single, single, double, double]) rfl rfl).mul
      (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature) (y := [single, single])
        (l := [single, single]) (r := []) (p := .cap double) rfl rfl))
  have h2 := (DiagEq.refl (rel := relations v) (layer_mem_webSpan (K := K) (S := signature)
    (x := [double]) (y := [double, double, double]) (l := []) (r := [double])
      (p := .cup double) rfl rfl)).mul
    ((diagEq_exchange (rel := relations v) hcap hf).cast (x' := [double, double, double])
      (y' := [single, single]) rfl rfl)
  have hzig : DiagEq (relations v) [double] [double]
      (slab K [] (.cup double) [double] * slab K [double] (.cap double) []) 1 :=
    (straight_left v double [] []).cast rfl rfl
  have h3 := hzig.mul (DiagEq.refl hf)
  refine (DiagEq.of_eq ?_ ?_).trans (h1.trans ((DiagEq.of_eq h1.mem_right ?_).trans
    (h2.trans ((DiagEq.of_eq h2.mem_right ?_).trans (h3.trans (DiagEq.of_eq h3.mem_right ?_))))))
  · exact mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  · simp [forkLeft, layer]
  · simp [forkRight, map_mul, layer, mul_assoc]
  · simp [forkRight, layer, mul_assoc]
  · rw [one_mul]

/-- A triangle of two trivalent corners and a tetravalent right one. -/
theorem face_double_cross_third :
    DiagEq (relations v) [] [double, double, single, single]
      (face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K)
        (side K [double] (slab K [] (.vertex 1) [])))
      (qInt v 2 ^ 2 •
        (slab K [] (.cup double) [] *
          whisk K [double, double] [] (slab K [] (.cup single) []))) := by
  have hX : crossWeb K ∈ webSpan K (S := signature) [] [single, single, single, single] :=
    expandPiece_mem (.vertex none)
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hv2 : slab K [] (.vertex 2) [] ∈ webSpan K (S := signature) [] [double, single, single] :=
    layer_mem_webSpan rfl rfl
  have hz : slab K [] (.vertex 1) [] ∈ webSpan K (S := signature) [] [single, double, single] :=
    layer_mem_webSpan rfl rfl
  have hS := side_mem (om := [double]) hz
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hcr : whisk K [double, double] [] (slab K [] (.cup single) []) ∈
      webSpan K (S := signature) [double, double] [double, double, single, single] :=
    whisk_mem_webSpan (S := signature) (x := []) (y := [single, single]) _ _ hc rfl rfl
  have h0 := (face_double_cross v hS).cast (y' := [double, double, single, single]) rfl rfl
  have hb : DiagEq (relations v) [] [double, double]
      (slab K [] (.vertex 2) [] *
        whisk K [double] [] (side K [double] (slab K [] (.vertex 1) [])))
      (-(qInt v 2 ^ 2) • slab K [] (.cup double) []) := by
    have h := (DiagEq.refl (rel := relations v) hv2).mul
      ((side_vertex v).whisk [double] [] |>.cast (x' := [double, single, single])
        (y' := [double, double]) rfl rfl)
    refine (h.trans (DiagEq.of_eq h.mem_right ?_)).trans (face_bigon v)
    simp [face]
  have h1 := ((face_triangle v).mul (DiagEq.refl (rel := relations v)
    (whisk_mem_webSpan (S := signature) (x' := [double, double, double])
      (y' := [double, double, single, single]) [double, double] [] hf rfl rfl))).sub
    (hb.mul (DiagEq.refl hcr))
  refine h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans
    (h1.trans (DiagEq.of_eq h1.mem_right ?_)))
  · simp
  · rw [zero_mul, zero_sub, smul_mul_assoc, neg_smul, neg_neg]

/-- The forks of a double cup beside an arc on the right. -/
theorem forks_right :
    DiagEq (relations v) [] [single, single, single, single, single, single]
      (slab K [] (.cup double) [] * whisk K [double, double] [] (slab K [] (.cup single) []) *
        whisk K [] [double, single, single] (forkLeft K) *
        whisk K [single, single] [single, single] (forkRight K))
      (layerProd K hLayers * slab K [single, single, single, single] (.cup single) []) := by
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hg : forkLeft K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hcd : slab K [] (.cup double) [] ∈ webSpan K (S := signature) [] [double, double] :=
    layer_mem_webSpan rfl rfl
  have hfm : whisk K [single, single] [single, single] (forkRight K) ∈ webSpan K (S := signature)
      [single, single, double, single, single] [single, single, single, single, single, single] :=
    whisk_mem_webSpan (S := signature) (x := [double]) (y := [single, single]) _ _ hf rfl rfl
  have hcr : whisk K [double, double] [] (slab K [] (.cup single) []) ∈
      webSpan K (S := signature) [double, double] [double, double, single, single] :=
    whisk_mem_webSpan (S := signature) (x := []) (y := [single, single]) _ _ hc rfl rfl
  have hn1 : whisk K [] [double] (forkLeft K) ∈
      webSpan K (S := signature) [double, double] [single, single, double] :=
    whisk_mem_webSpan (S := signature) _ _ hg rfl rfl
  have hn2 : whisk K [single, single] [] (forkRight K) ∈
      webSpan K (S := signature) [single, single, double] [single, single, single, single] :=
    whisk_mem_webSpan (S := signature) _ _ hf rfl rfl
  have e1 := ((DiagEq.refl (rel := relations v) hcd).mul
    ((diagEq_exchange (rel := relations v) hc hn1).symm.cast (x' := [double, double])
      (y' := [single, single, double, single, single]) rfl rfl)).mul
        (DiagEq.refl hfm)
  have e2 := (DiagEq.refl (rel := relations v) (mul_mem_cells hcd hn1)).mul
    ((diagEq_exchange (rel := relations v) hc hn2).symm.cast (x' := [single, single, double])
      (y' := [single, single, single, single, single, single]) rfl rfl)
  have e3 := (((DiagEq.refl (rel := relations v) hcd).mul
    ((diagEq_exchange (rel := relations v) hf hg).cast (x' := [double, double])
      (y' := [single, single, single, single]) rfl rfl)).trans
        ((DiagEq.of_eq ?_ ?_).trans (cup_forks v))).mul
    (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature)
      (x := [single, single, single, single])
      (y := [single, single, single, single, single, single])
      (l := [single, single, single, single]) (r := []) (p := .cup single) rfl rfl))
  refine (DiagEq.of_eq ?_ ?_).trans (e1.trans ((DiagEq.of_eq e1.mem_right ?_).trans
    (e2.trans ((DiagEq.of_eq e2.mem_right ?_).trans e3))))
  · exact mul_mem_cells (mul_mem_cells (mul_mem_cells hcd hcr)
      (whisk_mem_webSpan (S := signature) (x' := [double, double, single, single]) _ _ hg
        rfl rfl)) hfm
  · simp [whisk_whisk, mul_assoc]
  · simp [whisk_whisk, mul_assoc]
  · simp [layer, whisk_whisk, mul_assoc]
  · exact mul_mem_cells hcd (mul_mem_cells
      (whisk_mem_webSpan (S := signature) (y' := [double, single, single]) _ _ hf rfl rfl)
      (whisk_mem_webSpan (S := signature) (x' := [double, single, single]) _ _ hg rfl rfl))
  · simp [mul_assoc]

/-- The forks of a double cup beside an arc on the left. -/
theorem forks_left :
    DiagEq (relations v) [] [single, single, single, single, single, single]
      (slab K [] (.cup single) [] *
          whisk K [single, single] [] (slab K [] (.cup double) [] *
            whisk K [double] [] (forkRight K)) *
        whisk K [single, single] [single, single] (forkRight K))
      (slab K [] (.cup single) [] * whisk K [single, single] [] (layerProd K hLayers)) := by
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hg : forkLeft K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hcd : slab K [] (.cup double) [] ∈ webSpan K (S := signature) [] [double, double] :=
    layer_mem_webSpan rfl rfl
  have hfm : whisk K [single, single] [single, single] (forkRight K) ∈ webSpan K (S := signature)
      [single, single, double, single, single] [single, single, single, single, single, single] :=
    whisk_mem_webSpan (S := signature) (x := [double]) (y := [single, single]) _ _ hf rfl rfl
  have hd : whisk K [double] [] (forkRight K) ∈
      webSpan K (S := signature) [double, double] [double, single, single] :=
    whisk_mem_webSpan (S := signature) _ _ hf rfl rfl
  have e := ((DiagEq.refl (rel := relations v) (mul_mem_cells hcd hd)).mul
    (((forkLeft_diagEq_forkRight v).symm.whisk [] [single, single]).cast
      (x' := [double, single, single]) (y' := [single, single, single, single]) rfl rfl)).trans
    ((DiagEq.of_eq ?_ rfl).trans (cup_forks v))
  have h := (DiagEq.refl (rel := relations v) hc).mul
    ((e.whisk [single, single] []).cast (x' := [single, single])
      (y' := [single, single, single, single, single, single]) rfl rfl)
  refine (DiagEq.of_eq ?_ ?_).trans h
  · exact mul_mem_cells (mul_mem_cells hc (whisk_mem_webSpan (S := signature) (x := [])
      (x' := [single, single]) _ _ (mul_mem_cells hcd hd) rfl rfl)) hfm
  · simp [map_mul, whisk_whisk, mul_assoc]
  · exact mul_mem_cells (mul_mem_cells hcd hd)
      (whisk_mem_webSpan (S := signature) (x' := [double, single, single])
        (y' := [single, single, single, single]) _ _ hg rfl rfl)

/-- A triangle of tetravalent corners, the third forked from a trivalent one. -/
theorem face_cross_cross :
    DiagEq (relations v) [] [single, single, single, single, single, single]
      (face K [single, single] [single, single] (crossWeb K) (crossWeb K)
          (side K [double] (slab K [] (.vertex 1) [])) *
        whisk K [single, single] [single, single] (forkRight K))
      (qInt v 2 ^ 2 •
          (layerProd K hLayers * slab K [single, single, single, single] (.cup single) []) +
        qInt v 2 ^ 2 •
          (slab K [] (.cup single) [] * whisk K [single, single] [] (layerProd K hLayers))) := by
  have hX : crossWeb K ∈ webSpan K (S := signature) [] [single, single, single, single] :=
    expandPiece_mem (.vertex none)
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hz : slab K [] (.vertex 1) [] ∈ webSpan K (S := signature) [] [single, double, single] :=
    layer_mem_webSpan rfl rfl
  have hS := side_mem (om := [double]) hz
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hg : forkLeft K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hfm : whisk K [single, single] [single, single] (forkRight K) ∈ webSpan K (S := signature)
      [single, single, double, single, single] [single, single, single, single, single, single] :=
    whisk_mem_webSpan (S := signature) (x := [double]) (y := [single, single]) _ _ hf rfl rfl
  have h0' : DiagEq (relations v) [] [single, single, double, single, single] _ _ :=
    (face_cross v (oc := [single, single]) hX hS).cast rfl rfl
  have h0 := h0'.mul (DiagEq.refl (rel := relations v) hfm)
  have hp := ((face_double_cross_third v).mul (DiagEq.refl (rel := relations v)
    (whisk_mem_webSpan (S := signature) (x' := [double, double, single, single])
      (y' := [single, single, double, single, single]) [] [double, single, single] hg
        rfl rfl))).mul (DiagEq.refl hfm)
  have hq := ((DiagEq.refl (rel := relations v) hc).mul
    ((((face_double_cap v (oc := [single, single]) hX).trans
      ((face_bigon_cross v).cast rfl rfl)).whisk [single, single] []).cast
        (x' := [single, single]) (y' := [single, single, double, single, single]) rfl rfl)).mul
      (DiagEq.refl hfm)
  have h1 := hp.sub hq
  have h2 := ((forks_right v).smul (qInt v 2 ^ 2)).add ((forks_left v).smul (qInt v 2 ^ 2))
  refine h0.trans ((DiagEq.of_eq h0.mem_right ?_).trans
    (h1.trans ((DiagEq.of_eq h1.mem_right ?_).trans h2)))
  · simp [sub_mul]
  · simp only [map_neg, map_smul, mul_smul_comm, smul_mul_assoc, neg_smul, neg_mul, mul_neg,
      sub_neg_eq_add]

/-- Three tetravalent vertices joined in a triangle are `(q + 2 + q⁻¹)` times the sum of a
tetravalent vertex beside an arc, in the three positions, plus `q² + 4q + 6 + 4q⁻¹ + q⁻²` times
three arcs, each joining the two legs of a vertex, in the source's `q = v ^ 2`. -/
theorem crossWeb_triangle :
    DiagEq (relations v) [] [single, single, single, single, single, single]
      (face K [single, single] [single, single] (crossWeb K) (crossWeb K)
        (side K [single, single] (crossWeb K)))
      (qInt v 2 ^ 2 •
          (crossWeb K * slab K [] (.cup single) [single, single, single, single] +
            crossWeb K * slab K [single, single] (.cup single) [single, single] +
            crossWeb K * slab K [single, single, single, single] (.cup single) []) +
        (3 * qInt v 2 ^ 2 + loopValue v) •
          (layerProd K aLayers * slab K [single, single, single, single] (.cup single) [])) := by
  have hX : crossWeb K ∈ webSpan K (S := signature) [] [single, single, single, single] :=
    expandPiece_mem (.vertex none)
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  -- the third corner cut off
  have hM := (crossWeb_bigon v).mul (DiagEq.refl (layer_mem_webSpan (K := K) (S := signature)
    (x := [single, single, single, single]) (y := [single, single, single, single, single, single])
    (l := [single, single]) (r := [single, single]) (p := .cup single) rfl rfl))
  have hT := (face_congr v (DiagEq.refl (rel := relations v) (m := crossWeb K) hX)
    (DiagEq.refl (rel := relations v) hX) (side_cross v) :
      DiagEq (relations v) [] ([single, single] ++ [single, single] ++ [single, single]) _ _).cast
        (y' := [single, single, single, single, single, single]) rfl rfl
  -- arcs in the standard order
  have hA : DiagEq (relations v) [] [single, single, single, single, single, single]
      (slab K [] (.cup single) [] * slab K [single, single] (.cup single) [] *
        slab K [single, single] (.cup single) [single, single])
      (layerProd K aLayers * slab K [single, single, single, single] (.cup single) []) := by
    have h := (DiagEq.refl (rel := relations v) hc).mul
      (((diagEq_exchange (rel := relations v) hc hc).symm.whisk [single, single] []).cast
        (x' := [single, single]) (y' := [single, single, single, single, single, single]) rfl rfl)
    refine (DiagEq.of_eq ?_ ?_).trans (h.trans (DiagEq.of_eq h.mem_right ?_))
    · exact mul_mem_cells (mul_mem_cells hc (layer_mem_webSpan rfl rfl))
        (layer_mem_webSpan rfl rfl)
    · simp [map_mul, layer, mul_assoc]
    · simp [map_mul, aLayers, layerProd, layer, mul_assoc]
  have hXl : DiagEq (relations v) [] [single, single, single, single, single, single]
      (slab K [] (.cup single) [] * whisk K [single, single] [] (crossWeb K))
      (crossWeb K * slab K [] (.cup single) [single, single, single, single]) := by
    have h := (diagEq_exchange (rel := relations v) hX hc).cast (x' := [])
      (y' := [single, single, single, single, single, single]) rfl rfl
    refine (DiagEq.of_eq ?_ ?_).trans (h.trans (DiagEq.of_eq h.mem_right ?_))
    · exact mul_mem_cells hc (whisk_mem_webSpan (S := signature) _ _ hX rfl rfl)
    · simp
    · simp [layer]
  have hsplit : face K [single, single] [single, single] (crossWeb K) (crossWeb K)
      (side K [double] (slab K [] (.vertex 1) []) * forkRight K -
        slab K [] (.cap single) [] * slab K [] (.cup single) []) =
      face K [single, single] [single, single] (crossWeb K) (crossWeb K)
          (side K [double] (slab K [] (.vertex 1) [])) *
        whisk K [single, single] [single, single] (forkRight K) -
      face K [single, single] [single, single] (crossWeb K) (crossWeb K)
          (slab K [] (.cap single) []) *
        slab K [single, single] (.cup single) [single, single] := by
    simp [face, layer, map_mul, map_sub, whisk_whisk, mul_sub, mul_assoc]
  have hLft : DiagEq (relations v) [] [single, single, single, single, single, single]
      (slab K [] (.cup single) [] * whisk K [single, single] [] (layerProd K hLayers))
      (crossWeb K * slab K [] (.cup single) [single, single, single, single] +
        layerProd K aLayers * slab K [single, single, single, single] (.cup single) []) := by
    have hA2 : DiagEq (relations v) [] [single, single, single, single, single, single]
        (layerProd K aLayers * slab K [single, single, single, single] (.cup single) [])
        (layerProd K aLayers * slab K [single, single, single, single] (.cup single) []) :=
      DiagEq.refl hA.mem_right
    refine (DiagEq.of_eq ?_ ?_).trans (hXl.add hA2)
    · exact mul_mem_cells hc (whisk_mem_webSpan (S := signature) (x := [])
        (y := [single, single, single, single]) _ _ (prod_mem_cells (by repeat' constructor))
        rfl rfl)
    · simp [crossWeb, aLayers, layerProd, layer, map_mul, map_sub, mul_sub, mul_assoc]
  have hRt : DiagEq (relations v) [] [single, single, single, single, single, single]
      (layerProd K hLayers * slab K [single, single, single, single] (.cup single) [])
      (crossWeb K * slab K [single, single, single, single] (.cup single) [] +
        layerProd K aLayers * slab K [single, single, single, single] (.cup single) []) := by
    refine DiagEq.of_eq (mul_mem_cells (prod_mem_cells (by repeat' constructor))
      (layer_mem_webSpan rfl rfl)) ?_
    simp [crossWeb, sub_mul]
  have hfirst := (face_cross_cross v).trans
    ((hRt.smul (qInt v 2 ^ 2)).add (hLft.smul (qInt v 2 ^ 2)))
  have hXm : DiagEq (relations v) [] [single, single, single, single, single, single]
      (crossWeb K * slab K [single, single] (.cup single) [single, single])
      (crossWeb K * slab K [single, single] (.cup single) [single, single]) :=
    DiagEq.refl (mul_mem_cells hX (layer_mem_webSpan rfl rfl))
  have hA' := (DiagEq.of_eq (hM.mem_right) ?_).trans
    ((hXm.smul (-(qInt v 2 ^ 2))).sub (hA.smul (qInt v 2 ^ 2 + loopValue v)))
  · refine hT.trans ((DiagEq.of_eq hT.mem_right hsplit).trans
      ((hfirst.sub (hM.trans hA')).trans (DiagEq.of_eq (hfirst.sub (hM.trans hA')).mem_right ?_)))
    simp only [neg_smul, smul_add, add_smul]
    rw [show (3 : K) * qInt v 2 ^ 2 = qInt v 2 ^ 2 + qInt v 2 ^ 2 + qInt v 2 ^ 2 by ring, add_smul,
      add_smul]
    abel
  · simp [sub_mul, aLayers, layerProd, layer, mul_assoc]

end Skein.B2
