/-
The two zigzags through the edge labelled n in the spider of SL_n.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.WebCategory.Bends
import Canon.Lemmas.WebCategory.CKM.Webs

/-!
# Zigzags through an edge labelled `n`

A strand `1⁺` that turns around through two tags is a sign times the straight strand. The second
bigon gives one composite of a tag and a cotag; turning vertices and switching tags gives the two
zigzags.

* `Skein.CKM.zigzag_split_merge`: `(C ⊗ 1) (1 ⊗ D)` on one strand.
* `Skein.CKM.zigzag_split_merge'`: `(1 ⊗ C) (D ⊗ 1)` on one strand.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ) (hn : 1 < n)

/-- The label one. -/
def oneLabel : Label n := ⟨1, Nat.one_pos, hn⟩

/-- The tag is a bend of its vertex. -/
theorem tagWebRight_eq_bendLeft (k : Label n) :
    tagWebRight K k =
      bendLeft K (S := signature n) ⟨.tagIn k.compl, 1⟩ (downward k) (downward k.compl) := by
  simp [tagWebRight, bendLeft, vertexLayer, signature]

/-- The cotag is a bend of its vertex. -/
theorem cotagWebRight_eq_bendLeft (k : Label n) :
    cotagWebRight K k =
      bendLeft K (S := signature n) ⟨.tagOut k.compl, 1⟩ (upward k) (upward k.compl) := by
  simp [cotagWebRight, bendLeft, vertexLayer, signature]

/-- The legs of a turned tag between strands pointing into it. -/
theorem legs_tagIn (k : Label n) :
    (signature n).legs ⟨.tagIn k.compl, 1⟩ = [downward k, downward k.compl] := by
  simp [signature, VertexKind.baseLegs, k.compl_compl]
  rfl

/-- The legs of a turned tag between strands pointing away from it. -/
theorem legs_tagOut (k : Label n) :
    (signature n).legs ⟨.tagOut k.compl, 1⟩ = [upward k, upward k.compl] := by
  simp [signature, VertexKind.baseLegs, k.compl_compl]
  rfl

/-- The split of `n` into the labels `k` and `n - k` is a vertex. -/
theorem splitWeb_compl (k : Label n) :
    DiagEq (relations n v) [] [upward k, upward k.compl] (splitWeb K k.1 k.compl.1)
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k.compl, 1⟩) []) := by
  have h := cup_bendLeft (rel := relations n v) (legs_tagOut k)
  have e : splitWeb K k.1 k.compl.1 =
      layer K [] (.cup (upward k)) [] * whisk K [upward k] [] (cotagWebRight K k) := by
    have hk := k.2
    have hc : k.compl.1 = n - k.1 := rfl
    rw [splitWeb, if_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
  rw [e, cotagWebRight_eq_bendLeft]
  exact h

/-- The merge of the labels `k` and `n - k` into `n`. -/
theorem mergeWeb_compl (k : Label n) :
    mergeWeb K k.compl.1 k.1 =
      whisk K [upward k.compl] [] (tagWebRight K k) * layer K [] (.cap (upward k.compl)) [] := by
  have hk := k.2
  have hc : k.compl.1 = n - k.1 := rfl
  rw [mergeWeb, if_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]

/-- A tag followed by a cotag on the opposite side of the picture is the identity. -/
theorem tag_cotag (k : Label n) :
    DiagEq (relations n v) [upward k] [upward k]
      (tagWebRight K k * cotagWebRight K k.compl) 1 := by
  have hk := k.2
  have hl : k.compl.1 = n - k.1 := rfl
  have hs : strand n k.1 = [upward k] := strand_of_mem k.2
  have hs0 : strand n (k.compl.1 + k.1) = [] := strand_of_le (by omega)
  have hsl : strand n k.compl.1 = [upward k.compl] := strand_of_mem k.compl.2
  have hm := mergeWeb_mem (n := n) (K := K) k.compl.1 k.1
  have hsp := splitWeb_mem (n := n) (K := K) k.compl.1 k.1
  rw [hs, hs0, hsl] at hm hsp
  have hcup : layer K [] (.cup (downward k.compl)) [upward k] ∈
      webSpan K [upward k] [downward k.compl, upward k.compl, upward k] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, signature]; rfl)
  have hcap : layer K [] (.cap (downward k.compl)) [upward k] ∈
      webSpan K [downward k.compl, upward k.compl, upward k] [upward k] :=
    layer_mem_webSpan (by simp [Piece.dom, signature]; rfl) rfl
  have hlhs := mul_mem_cells (mul_mem_cells (mul_mem_cells hcup
    (whisk_mem [downward k.compl] [] hm rfl rfl))
    (whisk_mem [downward k.compl] [] hsp rfl rfl)) hcap
  have hb : qBinomial v (n - k.1) k.compl.1 = 1 := by rw [hl, qBinomial_self]
  have hbase := baseRelation.bigon' (v := v) k.1 k.compl (by omega)
  rw [hs, hb] at hbase
  have e0 : DiagEq (relations n v) [upward k] [upward k] _ ((1 : K) • 1) :=
    baseRelation_diagEq v hbase hlhs (Submodule.smul_mem _ _ (one_mem_webSpan rfl))
  rw [one_smul] at e0
  -- the left half is the tag
  have e1 := cup_bendLeft_cap (rel := relations n v) (legs_tagIn (n := n) k)
  rw [← tagWebRight_eq_bendLeft] at e1
  have e1' : DiagEq (relations n v) [upward k] [downward k.compl]
      (layer K [] (.cup (downward k.compl)) [upward k] *
        whisk K [downward k.compl] [] (mergeWeb K k.compl.1 k.1)) (tagWebRight K k) := by
    rw [mergeWeb_compl]
    simpa [signature] using e1
  -- the right half is the cotag
  have hsplit := splitWeb_compl (K := K) v k.compl
  rw [Label.compl_compl] at hsplit
  have e2 := ((hsplit.whisk [downward k.compl] []).cast rfl rfl).mul
    (DiagEq.refl (rel := relations n v) hcap)
  have e3 := e1'.mul e2
  refine DiagEq.trans ?_ e0
  refine ((DiagEq.of_eq ?_ ?_).trans e3.symm).trans (DiagEq.of_eq e3.mem_left ?_)
  · exact mul_mem_cells (tagWebRight_mem_webSpan k)
      (by simpa [Label.compl_compl] using cotagWebRight_mem (K := K) k.compl)
  · rw [cotagWebRight_eq_bendLeft, Label.compl_compl]
    unfold bendLeft
    erw [whisk_layer]
    rfl
  · simp [mul_assoc]

/-- Reversing the arrows of one layer. -/
theorem reverseArrows_layer (l r : List (signature n).Colour) (p : (signature n).Piece) :
    reverseArrows K (layer K l p r) =
      layer K (l.map (signature n).dual) (reversePiece p) (r.map (signature n).dual) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Switching the side of a cotag. -/
theorem cotag_switch (k : Label n) :
    DiagEq (relations n v) [downward k] [upward k.compl]
      (bendLeft K (S := signature n) ⟨.tagOut k, 0⟩ (upward k) (upward k.compl))
      ((-1 : K) ^ (k.1 * (n - k.1)) • cotagWebRight K k) := by
  have hmem : bendLeft K (S := signature n) ⟨.tagOut k, 0⟩ (upward k) (upward k.compl) ∈
      webSpan K [downward k] [upward k.compl] :=
    bendLeft_mem (K := K) (S := signature n) (v := ⟨.tagOut k, 0⟩) (a := upward k)
      (b := upward k.compl) (by simp [signature, VertexKind.baseLegs])
  refine diagEq_of_rel (Or.inr (Or.inr (Or.inl
    ⟨_, _, _, baseRelation.switchTag (v := v) k, ?_, ?_, ?_⟩))) hmem
    (Submodule.smul_mem _ _ (cotagWebRight_mem k))
  · simp [signature]
  · simp [signature]
  · simp only [tagWeb, tagWebRight, cotagWebRight, bendLeft, vertexLayer, map_sub, map_mul,
      map_smul, reverseArrows_layer]
    rfl

/-- The first zigzag through an edge labelled `n`. -/
theorem zigzag_split_merge :
    DiagEq (relations n v) [upward (oneLabel hn)] [upward (oneLabel hn)]
      (whisk K [] [upward (oneLabel hn)] (splitWeb K 1 (n - 1)) *
        whisk K [upward (oneLabel hn)] [] (mergeWeb K (n - 1) 1))
      ((-1 : K) ^ ((n - 1) * 1) • 1) := by
  set o := oneLabel hn with ho
  have hl : o.compl.1 = n - 1 := rfl
  have hsplit := splitWeb_compl (K := K) v o
  have hv := legs_tagOut (n := n) o
  have htag := tagWebRight_mem_webSpan (K := K) o
  have hu : layer K [] (.vertex (S := signature n) ⟨.tagOut o.compl, 1⟩) [] ∈
      webSpan K [] [upward o, upward o.compl] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, hv])
  have hcap : layer K [upward o] (.cap (upward o.compl)) [] ∈
      webSpan K ([upward o, upward o.compl] ++ [downward o.compl]) [upward o] :=
    layer_mem_webSpan (by simp [Piece.dom, signature]; rfl) (by simp [Piece.cod])
  have hm := mergeWeb_mem (n := n) (K := K) o.compl.1 o.1
  rw [strand_of_mem o.compl.2, strand_of_mem o.2, strand_of_le (show n ≤ o.compl.1 + o.1 by
    have := o.2; omega)] at hm
  have e1 := ((hsplit.whisk [] [upward o]).mul
    (DiagEq.refl (rel := relations n v) (whisk_mem [upward o] [] hm rfl rfl)))
  rw [mergeWeb_compl] at e1
  have e2 := (diagEq_exchange (rel := relations n v) htag hu).mul
    (DiagEq.refl (rel := relations n v) hcap)
  have e3 := (DiagEq.refl (rel := relations n v) htag).mul
    (bendRight_diagEq (rel := relations n v) hv)
  have ht : (signature n).turn ⟨.tagOut o.compl, 1⟩ = ⟨.tagOut o.compl, 0⟩ := by
    simp [signature]; rfl
  rw [ht] at e3
  have e4 := (DiagEq.refl (rel := relations n v) htag).mul (cotag_switch (K := K) v o.compl)
  rw [Label.compl_compl, hl, show n - (n - 1) = 1 by omega] at e4
  have e5 := (tag_cotag (K := K) v o).smul ((-1 : K) ^ ((n - 1) * 1))
  refine ((DiagEq.of_eq ?_ ?_).trans (e1.trans (DiagEq.of_eq e1.mem_right ?_))).trans
    (e2.trans ((DiagEq.of_eq e2.mem_right ?_).trans (e3.trans (e4.trans
      ((DiagEq.of_eq e4.mem_right ?_).trans e5)))))
  · exact mul_mem_cells (whisk_mem _ _ hsplit.mem_left rfl rfl) (whisk_mem [upward o] [] hm rfl rfl)
  · rw [← mergeWeb_compl]; rfl
  · simp [map_mul, whisk_whisk, whisk_layer, mul_assoc]
  · erw [whisk_nil, whisk_layer]
    rw [mul_assoc]
    rfl
  · rw [mul_smul_comm]

/-- The second zigzag through an edge labelled `n`. -/
theorem zigzag_split_merge' :
    DiagEq (relations n v) [upward (oneLabel hn)] [upward (oneLabel hn)]
      (whisk K [upward (oneLabel hn)] [] (splitWeb K (n - 1) 1) *
        whisk K [] [upward (oneLabel hn)] (mergeWeb K 1 (n - 1)))
      ((-1 : K) ^ (1 * (n - 1)) • 1) := by
  set o := oneLabel hn with ho
  have hl : o.compl.1 = n - 1 := rfl
  have hk := o.compl.2
  have hsplit : splitWeb K (n - 1) 1 =
      layer K [] (.cup (upward o.compl)) [] *
        whisk K [upward o.compl] [] (cotagWebRight K o.compl) := by
    rw [splitWeb, if_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    rfl
  have hmerge : mergeWeb K 1 (n - 1) =
      whisk K [upward o] [] (tagWebRight K o.compl) * layer K [] (.cap (upward o)) [] := by
    rw [mergeWeb, if_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    rfl
  have hcot := cotagWebRight_mem (K := K) o.compl
  rw [Label.compl_compl] at hcot
  have htag := tagWebRight_mem_webSpan (K := K) o.compl
  rw [Label.compl_compl] at htag
  have hcap : layer K [] (.cap (upward o)) [] ∈ webSpan K [upward o, downward o] [] :=
    layer_mem_webSpan rfl rfl
  have hn' : whisk K [upward o] [] (tagWebRight K o.compl) * layer K [] (.cap (upward o)) [] ∈
      webSpan K [upward o, upward o.compl] [] :=
    mul_mem_cells (whisk_mem [upward o] [] htag rfl rfl) hcap
  have hcup : layer K [upward o] (.cup (upward o.compl)) [] ∈
      webSpan K [upward o] ([upward o, upward o.compl] ++ [downward o.compl]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, signature]; rfl)
  have e1 := (DiagEq.refl (rel := relations n v) hcup).mul
    (diagEq_exchange (rel := relations n v) hcot hn').symm
  -- the cup and the tag make the turned vertex
  have hw := legs_tagIn (n := n) o.compl
  rw [Label.compl_compl] at hw
  have hturn : DiagEq (relations n v) [] [downward o, downward o.compl]
      (layer K [] (.cup (upward o.compl)) [] *
        whisk K [] [downward o.compl] (tagWebRight K o.compl))
      (layer K [] (.vertex (S := signature n) ⟨.tagIn o, 0⟩) []) := by
    have hmove := IsotopyMove.turn (S := signature n) ⟨.tagIn o, 1⟩ (downward o.compl)
      [downward o] hw
    have h1 : layer K [] (.cup (upward o.compl)) [] *
        whisk K [] [downward o.compl] (tagWebRight K o.compl) ∈
          webSpan K [] [downward o, downward o.compl] :=
      mul_mem_cells (y := [upward o.compl] ++ [downward o.compl])
        (layer_mem_webSpan rfl (by simp [Piece.cod, signature]; rfl))
        (whisk_mem [] [downward o.compl] htag rfl rfl)
    have h2 : layer K [] (.vertex (S := signature n) ⟨.tagIn o, 0⟩) [] ∈
        webSpan K [] [downward o, downward o.compl] :=
      layer_mem_webSpan rfl (by simp [Piece.cod, signature, VertexKind.baseLegs]; rfl)
    refine ⟨h1, h2, mem_ideal_of_mem (Or.inl ⟨_, _, hmove, ?_⟩) (Submodule.sub_mem _ h1 h2)⟩
    simp only [layerProd, tagWebRight, vertexLayer, Label.compl_compl, map_mul, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    erw [whisk_layer, whisk_layer]
    have hv : (⟨.tagIn o.compl.compl, 1⟩ : Vertex n) = ⟨.tagIn o, 1⟩ :=
      congrArg (fun j : Label n => (⟨.tagIn j, 1⟩ : Vertex n)) o.compl_compl
    have hd : ∀ j : Label n, (signature n).dual (downward j) = upward j := fun j =>
      Prod.ext rfl (neg_neg _)
    have ht : (signature n).turn (⟨.tagIn o, 1⟩ : Vertex n) = ⟨.tagIn o, 0⟩ := by
      simp [signature]; rfl
    rw [hv, hd, ht]
    rfl
  have hcapl : layer K [] (.cap (upward o)) [downward o.compl] ∈
      webSpan K ([upward o] ++ [downward o, downward o.compl] ++ []) [downward o.compl] :=
    layer_mem_webSpan (by simp [Piece.dom, signature]; rfl) rfl
  have e2 := ((hturn.whisk [upward o] []).mul
    (DiagEq.refl (rel := relations n v) hcapl)).mul (DiagEq.refl (rel := relations n v) hcot)
  have hsw : DiagEq (relations n v) [upward o] [downward o.compl] (tagWeb K o)
      ((-1 : K) ^ (o.1 * (n - o.1)) • tagWebRight K o) := by
    refine baseRelation_diagEq v (.switchTag o) ?_ (Submodule.smul_mem _ _ (tagWebRight_mem_webSpan o))
    exact mul_mem_cells (y := [upward o, downward o, downward o.compl])
      (layer_mem_webSpan rfl (by simp [Piece.cod, signature, VertexKind.baseLegs]; rfl))
      (layer_mem_webSpan rfl rfl)
  have e3 := hsw.mul (DiagEq.refl (rel := relations n v) hcot)
  have e4 := (tag_cotag (K := K) v o).smul ((-1 : K) ^ (1 * (n - 1)))
  refine ((DiagEq.of_eq ?_ ?_).trans (e1.trans ((DiagEq.of_eq e1.mem_right ?_).trans
    (e2.trans (DiagEq.of_eq e2.mem_right ?_))))).trans
    (e3.trans ((DiagEq.of_eq e3.mem_right ?_).trans e4))
  · rw [hsplit, hmerge]
    refine mul_mem_cells (y := [upward o, upward o.compl, upward o]) ?_ ?_
    · exact whisk_mem (x := []) [upward o] []
        (mul_mem_cells (y := [upward o.compl, downward o.compl]) (layer_mem_webSpan rfl rfl)
          (whisk_mem [upward o.compl] [] hcot rfl rfl)) rfl rfl
    · exact whisk_mem [] [upward o] hn' rfl rfl
  · rw [hsplit, hmerge]; simp [map_mul, whisk_whisk, whisk_layer, mul_assoc]
  · simp [map_mul, whisk_whisk, whisk_layer, mul_assoc]
  · simp [tagWeb, vertexLayer, whisk_layer, mul_assoc]
  · rw [smul_mul_assoc]; rfl

end Skein.CKM
