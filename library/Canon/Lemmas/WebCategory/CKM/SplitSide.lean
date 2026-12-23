/-
The side of the tag in a split of the label n is forced.
-/
import Canon.Lemmas.WebCategory.Bends
import Canon.Lemmas.WebCategory.CKM.Tags

/-!
# The side of the tag in a split of `n`

A strand labelled `n` is erased and leaves a tag where it split into `k` and `n - k`.
`Skein.CKM.splitWeb` puts this tag above the arc of the two strands, as `Skein.CKM.mergeWeb` does.
On the other side it would be inconsistent with the other relations, and so would an arrow reversal
that keeps the sides of tags: reversing the arrows of the associativity of merges gives the
coassociativity of the splits as they are, and moving a tag costs the sign `(-1) ^ (k (n - k))`.
For `n = 4` the empty web would be annihilated by `2 [3] [4]`.

## Main results

* `Skein.PlanarWebCategory.rotate_left`, `Skein.PlanarWebCategory.rotate_right`: rotating a tree of
  two vertices.
* `Skein.CKM.SplitSide.collapse`: the relations with the tag on the other side annihilate the empty
  web.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (rel : S.Relations K)

/-- Bending the first leg of a vertex over to the last place turns the vertex. -/
theorem diagEq_turn {v : S.Vertex} {c : S.Colour} {t : List S.Colour} (h : S.legs v = c :: t) :
    DiagEq rel [] (t ++ [c])
      (layer K [] (.cup (S.dual c)) [] * layer K [S.dual c] (.vertex v) [c] *
        layer K [] (.cap (S.dual c)) (t ++ [c]))
      (layer K [] (.vertex (S.turn v)) []) := by
  have h1 : layer K [] (.cup (S.dual c)) [] * layer K [S.dual c] (.vertex v) [c] *
      layer K [] (.cap (S.dual c)) (t ++ [c]) ∈ webSpan K [] (t ++ [c]) :=
    mul_mem_cells (y := S.dual c :: c :: (t ++ [c]))
      (mul_mem_cells (y := [S.dual c, c])
        (layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual]))
        (layer_mem_webSpan rfl (by simp [Piece.cod, h])))
      (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl)
  have h2 : layer K [] (.vertex (S.turn v)) [] ∈ webSpan K [] (t ++ [c]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, S.legs_turn, h])
  refine ⟨h1, h2, mem_ideal_of_mem (Or.inl ⟨_, _, IsotopyMove.turn (S := S) v c t h, ?_⟩)
    (Submodule.sub_mem _ h1 h2)⟩
  simp [layerProd, layer, mul_assoc]

variable (K) in
/-- A vertex with legs `b`, `a`, `t`, the first two bent down on the left. -/
def bendTwo (v : S.Vertex) (a b : S.Colour) (t : List S.Colour) : S.Diagram K :=
  layer K [S.dual a, S.dual b] (.vertex v) [] * layer K [S.dual a] (.cap (S.dual b)) (a :: t) *
    layer K [] (.cap (S.dual a)) t

theorem bendTwo_mem {v : S.Vertex} {a b : S.Colour} {t : List S.Colour}
    (h : S.legs v = b :: a :: t) : bendTwo K v a b t ∈ webSpan K [S.dual a, S.dual b] t :=
  mul_mem_cells (y := S.dual a :: a :: t) (mul_mem_cells (y := S.dual a :: S.dual b :: b :: a :: t)
    (layer_mem_webSpan rfl (by simp [Piece.cod, h]))
    (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod])))
    (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod]))

/-- Bent back on the right they turn the vertex twice. -/
theorem cups_bendTwo {v : S.Vertex} {a b : S.Colour} {t : List S.Colour}
    (h : S.legs v = b :: a :: t) :
    DiagEq rel [] (t ++ [b, a])
      (layer K [] (.cup (S.dual a)) [] * layer K [S.dual a] (.cup (S.dual b)) [a] *
        PresentedBicategory.whisk K [] [b, a] (bendTwo K v a b t))
      (layer K [] (.vertex (S.turn (S.turn v))) []) := by
  have h' : S.legs (S.turn v) = a :: (t ++ [b]) := by rw [S.legs_turn, h]; simp
  have hc : layer K [] (.cup (S.dual a)) [] ∈ webSpan K [] [S.dual a, a] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual])
  have hp : layer K [] (.cap (S.dual a)) (t ++ [b, a]) ∈
      webSpan K (S.dual a :: a :: (t ++ [b, a])) (t ++ [b, a]) :=
    layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) rfl
  have e1 := ((DiagEq.refl (rel := rel) hc).mul
    (((diagEq_turn rel h (K := K)).whisk [S.dual a] [a]).cast rfl
      (y' := S.dual a :: a :: (t ++ [b, a])) (by simp))).mul (DiagEq.refl (rel := rel) hp)
  have e2 := (diagEq_turn rel h' (K := K)).cast rfl (y' := t ++ [b, a]) (by simp)
  simp only [map_mul, whisk_layer, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc, mul_assoc] at e1 e2
  simpa only [bendTwo, map_mul, whisk_layer, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc, mul_assoc] using e1.trans e2

variable (K) in
/-- A vertex with legs `d`, `t`, the first one bent down on the left. -/
def bendOne (v : S.Vertex) (d : S.Colour) (t : List S.Colour) : S.Diagram K :=
  layer K [S.dual d] (.vertex v) [] * layer K [] (.cap (S.dual d)) t

theorem bendOne_mem {v : S.Vertex} {d : S.Colour} {t : List S.Colour} (h : S.legs v = d :: t) :
    bendOne K v d t ∈ webSpan K [S.dual d] t :=
  mul_mem_cells (y := S.dual d :: d :: t) (layer_mem_webSpan rfl (by simp [Piece.cod, h]))
    (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod]))

/-- Bent back by a cup it is the vertex. -/
theorem cup_bendOne {v : S.Vertex} {d : S.Colour} {t : List S.Colour} (h : S.legs v = d :: t) :
    DiagEq rel [] (d :: t)
      (layer K [] (.cup d) [] * PresentedBicategory.whisk K [d] [] (bendOne K v d t))
      (layer K [] (.vertex v) []) := by
  have hv : layer K [] (.vertex v) [] ∈ webSpan K [] (d :: t) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, h])
  have e := cup_bend rel hv
  simp only [whisk_layer, List.append_nil] at e
  exact e

/-- **Rotating a tree on the left.**  The composite of two bent vertices, its ends bent up on the
right, is the tree of the turned vertices. -/
theorem rotate_left {w τ : S.Vertex} {a b c d : S.Colour} (hw : S.legs w = [b, a, d])
    (hτ : S.legs τ = [c, S.dual d]) :
    DiagEq rel [] [c, b, a]
      (layer K [] (.cup (S.dual a)) [] * layer K [S.dual a] (.cup (S.dual b)) [a] *
        layer K [S.dual a, S.dual b] (.cup (S.dual c)) [b, a] *
        PresentedBicategory.whisk K [] [S.dual c, c, b, a] (bendTwo K w a b [d]) *
        PresentedBicategory.whisk K [] [c, b, a] (bendTwo K τ (S.dual d) c []))
      (layer K [] (.vertex τ) [] *
        PresentedBicategory.whisk K [c] [] (bendOne K (S.turn (S.turn w)) d [b, a])) := by
  have hv : S.legs (S.turn (S.turn w)) = [d, b, a] := by
    rw [S.legs_turn, S.legs_turn, hw]
    rfl
  have hττ : S.turn (S.turn τ) = τ := by
    have h := S.turn_iterate τ
    rw [hτ] at h
    exact h
  have hN := bendTwo_mem (K := K) hw
  have hT := bendTwo_mem (K := K) hτ
  rw [S.dual_dual] at hT
  have hV := bendOne_mem (K := K) hv
  have hc : layer K [] (.cup (S.dual c)) [] ∈ webSpan K [] [S.dual c, c] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual])
  have hcups : layer K [] (.cup (S.dual a)) [] * layer K [S.dual a] (.cup (S.dual b)) [a] ∈
      webSpan K [] [S.dual a, S.dual b, b, a] :=
    mul_mem_cells (y := [S.dual a, a]) (layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual]))
      (layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual]))
  have hT' : PresentedBicategory.whisk K [] [c, b, a] (bendTwo K τ (S.dual d) c []) ∈
      webSpan K [d, S.dual c, c, b, a] [c, b, a] := whisk_mem_webSpan [] [c, b, a] hT rfl rfl
  have hcd : layer K [d] (.cup (S.dual c)) [b, a] ∈ webSpan K [d, b, a] [d, S.dual c, c, b, a] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual])
  -- the third cup moves above the first vertex
  have e1 := ((DiagEq.refl (rel := rel) hcups).mul
    ((diagEq_exchange (rel := rel) hc hN).symm.whisk [] [b, a])).mul (DiagEq.refl (rel := rel) hT')
  -- the first vertex turns twice and is bent again
  have e2 := (((cups_bendTwo rel hw).trans (cup_bendOne rel hv).symm).mul
    (DiagEq.refl (rel := rel) hcd)).mul (DiagEq.refl (rel := rel) hT')
  -- and moves above the second one
  have hn : layer K [d] (.cup (S.dual c)) [] *
      PresentedBicategory.whisk K [] [c] (bendTwo K τ (S.dual d) c []) ∈ webSpan K [d] [c] :=
    mul_mem_cells (y := [d, S.dual c, c]) (layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual]))
      (whisk_mem_webSpan [] [c] hT rfl rfl)
  have hd : layer K [] (.cup d) [] ∈ webSpan K [] [d, S.dual d] := layer_mem_webSpan rfl rfl
  have e3 := (DiagEq.refl (rel := rel) hd).mul (diagEq_exchange (rel := rel) hV hn).symm
  have e4 := (cups_bendTwo rel hτ).mul
    (DiagEq.refl (rel := rel) (whisk_mem_webSpan [c] [] hV rfl rfl))
  rw [hττ, S.dual_dual] at e4
  simp only [map_mul, whisk_layer, whisk_whisk, List.append_nil, List.nil_append, List.cons_append,
    mul_assoc, PresentedBicategory.whisk_nil] at e1 e2 e3 e4 ⊢
  exact e1.trans (e2.trans (e3.trans e4))

/-- **Rotating a tree on the right.** -/
theorem rotate_right {w τ : S.Vertex} {a b c d : S.Colour} (hw : S.legs w = [c, b, d])
    (hτ : S.legs τ = [S.dual d, a]) :
    DiagEq rel [] [c, b, a]
      (layer K [] (.cup (S.dual a)) [] * layer K [S.dual a] (.cup (S.dual b)) [a] *
        layer K [S.dual a, S.dual b] (.cup (S.dual c)) [b, a] *
        PresentedBicategory.whisk K [S.dual a] [c, b, a] (bendTwo K w b c [d]) *
        PresentedBicategory.whisk K [] [c, b, a] (bendTwo K τ a (S.dual d) []))
      (layer K [] (.vertex τ) [] *
        PresentedBicategory.whisk K [] [a] (bendOne K (S.turn (S.turn w)) d [c, b])) := by
  have hv : S.legs (S.turn (S.turn w)) = [d, c, b] := by
    rw [S.legs_turn, S.legs_turn, hw]
    rfl
  have hττ : S.turn (S.turn τ) = τ := by
    have h := S.turn_iterate τ
    rw [hτ] at h
    exact h
  have hT := bendTwo_mem (K := K) hτ
  rw [S.dual_dual] at hT
  have hV := bendOne_mem (K := K) hv
  have ha : layer K [] (.cup (S.dual a)) [] ∈ webSpan K [] [S.dual a, a] :=
    layer_mem_webSpan rfl (by simp [Piece.cod, S.dual_dual])
  have hT' : PresentedBicategory.whisk K [] [c, b, a] (bendTwo K τ a (S.dual d) []) ∈
      webSpan K [S.dual a, d, c, b, a] [c, b, a] := whisk_mem_webSpan [] [c, b, a] hT rfl rfl
  -- the first vertex turns twice and is bent again
  have e1 := ((DiagEq.refl (rel := rel) ha).mul
    (((cups_bendTwo rel hw).trans (cup_bendOne rel hv).symm).whisk [S.dual a] [a])).mul
      (DiagEq.refl (rel := rel) hT')
  -- it moves above the second one
  have hd : layer K [] (.cup (S.dual a)) [] * layer K [S.dual a] (.cup d) [a] ∈
      webSpan K [] [S.dual a, d, S.dual d, a] := mul_mem_cells ha (layer_mem_webSpan rfl rfl)
  have e2 := (DiagEq.refl (rel := rel) hd).mul
    ((diagEq_exchange (rel := rel) hV hT).symm.whisk [] [a])
  have e3 := (cups_bendTwo rel hτ).mul
    (DiagEq.refl (rel := rel) (whisk_mem_webSpan [] [a] hV rfl rfl))
  rw [hττ, S.dual_dual] at e3
  simp only [map_mul, whisk_layer, whisk_whisk, List.append_nil, List.nil_append, List.cons_append,
    mul_assoc, PresentedBicategory.whisk_nil] at e1 e2 e3 ⊢
  exact e1.trans (e2.trans e3)

end Skein.PlanarWebCategory

namespace Skein.CKM.SplitSide

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

variable (n) in
/-- Relations of the spider, with the tag of a split of `n` on the other side of its arc. -/
inductive Relation :
    List (signature n).Colour → List (signature n).Colour → (signature n).Diagram K → Prop
  /-- Merging is associative. -/
  | mergeAssoc (a b c : ℕ) (h : a + b + c ≤ n) :
      Relation (strand n a ++ strand n b ++ strand n c) (strand n (a + b + c))
        (whisk K [] (strand n c) (mergeWeb K a b) * mergeWeb K (a + b) c -
          whisk K (strand n a) [] (mergeWeb K b c) * mergeWeb K a (b + c))
  /-- The bigons on a strand `a + b < n`. -/
  | bigon (a b : ℕ) (h : a + b < n) : Relation (strand n (a + b)) (strand n (a + b))
      (splitWeb K a b * mergeWeb K a b - qBinomial v (a + b) a • 1)
  /-- The bigons on the erased strand `n`, the tag of the split on the other side. -/
  | bigonTop (k : Label n) : Relation [] []
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k, 0⟩) [] * mergeWeb K k.1 k.compl.1 -
        qBinomial v n k.1 • 1)
  /-- The switch of a tag. -/
  | switchTag (k : Label n) : Relation [upward k] [downward k.compl]
      (tagWeb K k - (-1 : K) ^ (k.1 * (n - k.1)) • tagWebRight K k)

variable (n) in
/-- These relations and their arrow reversals. -/
def relations : (signature n).Relations K := fun s t =>
  {m | Relation n v s t m ∨
    ∃ x y m₀, Relation n v x y m₀ ∧ s = x.map (signature n).dual ∧
      t = y.map (signature n).dual ∧ m = reverseArrows K m₀}

/-- Moving an outgoing tag to the other side of its arc. -/
theorem tagOut_switch (k : Label n) :
    DiagEq (relations n v) [] [upward k, upward k.compl]
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k, 0⟩) [])
      ((-1 : K) ^ (k.1 * (n - k.1)) •
        layer K [] (.vertex (S := signature n) ⟨.tagOut k.compl, 1⟩) []) := by
  have hl : (signature n).legs ⟨.tagOut k, 0⟩ = [upward k, upward k.compl] := by
    simp [signature, VertexKind.baseLegs]
  have h0 := cup_bendLeft (rel := relations n v) (K := K) hl
  have h1 := cup_bendLeft (rel := relations n v) (K := K) (legs_tagOut k)
  rw [← cotagWebRight_eq_bendLeft] at h1
  have hcup : layer K [] (.cup (upward k)) [] ∈ webSpan K [] [upward k, downward k] :=
    layer_mem_webSpan rfl rfl
  have hs : DiagEq (relations n v) [downward k] [upward k.compl]
      (bendLeft K (S := signature n) ⟨.tagOut k, 0⟩ (upward k) (upward k.compl))
      ((-1 : K) ^ (k.1 * (n - k.1)) • cotagWebRight K k) := by
    have hmem : bendLeft K (S := signature n) ⟨.tagOut k, 0⟩ (upward k) (upward k.compl) ∈
        webSpan K [downward k] [upward k.compl] :=
      bendLeft_mem (K := K) (S := signature n) (v := ⟨.tagOut k, 0⟩) (a := upward k)
        (b := upward k.compl) hl
    refine diagEq_of_rel (Or.inr ⟨_, _, _, Relation.switchTag (v := v) k, ?_, ?_, ?_⟩)
      hmem (Submodule.smul_mem _ _ (cotagWebRight_mem k))
    · simp [signature]
    · simp [signature]
    · simp only [tagWeb, tagWebRight, cotagWebRight, bendLeft, vertexLayer, map_sub, map_mul,
        map_smul, reverseArrows_layer]
      rfl
  have e := (DiagEq.refl (rel := relations n v) hcup).mul (hs.whisk [upward k] [])
  rw [map_smul, mul_smul_comm] at e
  exact h0.symm.trans (e.trans (h1.smul _))

/-- The loop of two tags above their arcs. -/
theorem loop (k : Label n) :
    DiagEq (relations n v) [] []
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k.compl, 1⟩) [] *
        mergeWeb K k.1 k.compl.1)
      (((-1 : K) ^ (k.1 * (n - k.1)) * qBinomial v n k.1) • 1) := by
  set s : K := (-1 : K) ^ (k.1 * (n - k.1))
  have hs : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hk := k.2
  have hM : mergeWeb K k.1 k.compl.1 ∈ webSpan K [upward k, upward k.compl] [] := by
    have h := mergeWeb_mem (n := n) (K := K) k.1 k.compl.1
    have hl : k.compl.1 = n - k.1 := rfl
    rwa [strand_of_mem k.2, strand_of_mem k.compl.2, strand_of_le (by omega)] at h
  have e := ((tagOut_switch (K := K) v k).symm.smul s).mul
    (DiagEq.refl (rel := relations n v) hM)
  have hb : DiagEq (relations n v) [] []
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k, 0⟩) [] * mergeWeb K k.1 k.compl.1)
      (qBinomial v n k.1 • 1) :=
    diagEq_of_rel (Or.inl (Relation.bigonTop (v := v) k))
      (mul_mem_cells (tagOut_switch (K := K) v k).mem_left hM)
      (Submodule.smul_mem _ _ (one_mem_webSpan rfl))
  have f := hb.smul s
  rw [smul_smul, hs, one_smul, smul_mul_assoc] at e
  rw [smul_smul] at f
  exact e.trans f

/-- The label `1` of four. -/
abbrev one : Label 4 := ⟨1, by decide⟩

/-- The label `2` of four. -/
abbrev two : Label 4 := ⟨2, by decide⟩

/-- The label `3` of four. -/
abbrev three : Label 4 := ⟨3, by decide⟩

/-- A merge with its arrows reversed is a bent split. -/
theorem reverse_merge (k l : Label 4) (h : k.1 + l.1 < 4) :
    reverseArrows K (mergeWeb K k.1 l.1) =
      bendTwo K (S := signature 4) ⟨.split l k (by omega), 1⟩ (upward k) (upward l)
        [downward (k.add l h)] := by
  have hk := k.2
  have hl := l.2
  rw [mergeWeb, if_neg (by omega), dif_pos (by omega), dif_pos h]
  simp only [vertexLayer, map_mul, reverseArrows_layer, bendTwo]
  rfl

/-- A merge into `n` with its arrows reversed is a bent tag. -/
theorem reverse_merge_top (k : Label 4) :
    reverseArrows K (mergeWeb K k.compl.1 k.1) =
      bendTwo K (S := signature 4) ⟨.tagOut k.compl, 1⟩ (upward k.compl) (upward k) [] := by
  rw [mergeWeb_compl]
  simp only [tagWebRight, vertexLayer, map_mul, reverseArrows_layer, bendTwo, whisk_layer]
  rfl

/-- Reversing the arrows with strands beside. -/
theorem reverseArrows_whisk (x y : List (signature n).Colour) (m : (signature n).Diagram K) :
    reverseArrows K (whisk K x y m) =
      whisk K (x.map (signature n).dual) (y.map (signature n).dual) (reverseArrows K m) := by
  suffices h : (reverseArrows K).comp (whisk K x y) =
      (whisk K (x.map (signature n).dual) (y.map (signature n).dual)).comp (reverseArrows K) from
    DFunLike.congr_fun h m
  ext ⟨l, p, r⟩
  simp [reverseArrows, whisk_ι]

/-- The split is its vertex with the first leg bent down. -/
theorem bendOne_split (k l : Label n) (h : k.1 + l.1 < n) :
    bendOne K (S := signature n) ⟨.split k l h, 0⟩ (downward (k.add l h)) [upward k, upward l] =
      splitWeb K k.1 l.1 := by
  have hk := k.2
  have hl := l.2
  rw [splitWeb, if_neg (by omega), dif_pos (by omega), dif_pos h]
  simp [bendOne, vertexLayer, signature]

/-- Two more turns bring a turned split back. -/
theorem turn_turn_split (k l : Label n) (h : k.1 + l.1 < n) :
    (signature n).turn ((signature n).turn ⟨.split k l h, 1⟩) = ⟨.split k l h, 0⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change ((1 : Fin 3) + 1 + 1) = 0
  decide

/-- Splitting `3` below a tag and splitting `2` below a tag are one web: the associativity of merges
with its arrows reversed, rotated. -/
theorem split_rotate :
    DiagEq (relations 4 v) [] [upward one, upward one, upward two]
      (layer K [] (.vertex (S := signature 4) ⟨.tagOut three, 1⟩) [] *
        whisk K [upward one] [] (splitWeb K 1 2))
      (layer K [] (.vertex (S := signature 4) ⟨.tagOut two, 1⟩) [] *
        whisk K [] [upward two] (splitWeb K 1 1)) := by
  set w : Vertex 4 := ⟨.split one two (by decide), 1⟩
  set τ : Vertex 4 := ⟨.tagOut three, 1⟩
  set w' : Vertex 4 := ⟨.split one one (by decide), 1⟩
  set τ' : Vertex 4 := ⟨.tagOut two, 1⟩
  have hw : (signature 4).legs w = [upward one, upward two, downward three] := rfl
  have hτ : (signature 4).legs τ = [upward one, upward three] := rfl
  have hw' : (signature 4).legs w' = [upward one, upward one, downward two] := rfl
  have hτ' : (signature 4).legs τ' = [upward two, upward two] := rfl
  have hL := rotate_left (relations 4 v) (K := K) (S := signature 4)
    (w := w) (τ := τ) (a := upward two) (b := upward one) (c := upward one)
    (d := downward three) hw hτ
  have hR := rotate_right (relations 4 v) (K := K) (S := signature 4)
    (w := w') (τ := τ') (a := upward two) (b := upward one) (c := upward one)
    (d := downward two) hw' hτ'
  have mw : bendTwo K w (upward two) (upward one) [downward three] ∈
      webSpan K [downward two, downward one] [downward three] :=
    bendTwo_mem (S := signature 4) (v := w) (a := upward two) (b := upward one) hw
  have mτ : bendTwo K τ (upward three) (upward one) [] ∈
      webSpan K [downward three, downward one] [] :=
    bendTwo_mem (S := signature 4) (v := τ) (a := upward three) (b := upward one) hτ
  have mw' : bendTwo K w' (upward one) (upward one) [downward two] ∈
      webSpan K [downward one, downward one] [downward two] :=
    bendTwo_mem (S := signature 4) (v := w') (a := upward one) (b := upward one) hw'
  have mτ' : bendTwo K τ' (upward two) (upward two) [] ∈
      webSpan K [downward two, downward two] [] :=
    bendTwo_mem (S := signature 4) (v := τ') (a := upward two) (b := upward two) hτ'
  have hcups : layer K [] (.cup (downward two)) [] *
      layer K [downward two] (.cup (downward one)) [upward two] *
      layer K [downward two, downward one] (.cup (downward one)) [upward one, upward two] ∈
      webSpan K [] [downward two, downward one, downward one, upward one, upward one,
        upward two] :=
    mul_mem_cells (y := [downward two, downward one, upward one, upward two])
      (mul_mem_cells (y := [downward two, upward two]) (layer_mem_webSpan rfl rfl)
        (layer_mem_webSpan rfl rfl)) (layer_mem_webSpan rfl rfl)
  have hrel : DiagEq (relations 4 v) [downward two, downward one, downward one] []
      (whisk K [] [downward one] (bendTwo K w (upward two) (upward one) [downward three]) *
        bendTwo K τ (upward three) (upward one) [])
      (whisk K [downward two] [] (bendTwo K w' (upward one) (upward one) [downward two]) *
        bendTwo K τ' (upward two) (upward two) []) := by
    refine diagEq_of_rel (Or.inr ⟨_, _, _, Relation.mergeAssoc (v := v) 2 1 1 (by decide),
      ?_, ?_, ?_⟩) ?_ ?_
    · rfl
    · rfl
    · have e₁ : reverseArrows K (mergeWeb K (2 + 1) 1) =
          bendTwo K τ (upward three) (upward one) [] := reverse_merge_top one
      have e₂ : reverseArrows K (mergeWeb K 2 (1 + 1)) =
          bendTwo K τ' (upward two) (upward two) [] := reverse_merge_top two
      rw [map_sub, map_mul, map_mul, reverseArrows_whisk, reverseArrows_whisk, e₁, e₂,
        reverse_merge two one (by decide), reverse_merge one one (by decide)]
      rfl
    · exact mul_mem_cells (whisk_mem [] [downward one] mw rfl rfl) mτ
    · exact mul_mem_cells (whisk_mem [downward two] [] mw' rfl rfl) mτ'
  have e := ((DiagEq.refl (rel := relations 4 v) hcups).mul
    (hrel.whisk [] [upward one, upward one, upward two]))
  have s₁ : bendOne K (S := signature 4) ((signature 4).turn ((signature 4).turn w))
      (downward three) [upward one, upward two] = splitWeb K 1 2 := by
    rw [turn_turn_split]
    exact bendOne_split one two (by decide)
  have s₂ : bendOne K (S := signature 4) ((signature 4).turn ((signature 4).turn w'))
      (downward two) [upward one, upward one] = splitWeb K 1 1 := by
    rw [turn_turn_split]
    exact bendOne_split one one (by decide)
  rw [s₁] at hL
  rw [s₂] at hR
  refine (hL.symm.trans (DiagEq.of_eq hL.mem_left ?_)).trans
    ((e.trans (DiagEq.of_eq e.mem_right ?_)).trans hR)
  · rw [map_mul, whisk_whisk]
    simp only [← mul_assoc]
    rfl
  · rw [map_mul, whisk_whisk]
    simp only [← mul_assoc]
    rfl

/-- **With the tag on the other side the relations annihilate the empty web**: it is multiplied by
`2 [3] [4]` to zero. -/
theorem collapse :
    DiagEq (relations 4 v) [] []
      ((qBinomial v 3 1 * qBinomial v 4 1 + qBinomial v 2 1 * qBinomial v 4 2) • 1) 0 := by
  have m₁₂ : mergeWeb K 1 2 ∈ webSpan K [upward one, upward two] [upward three] :=
    mergeWeb_mem (n := 4) 1 2
  have m₁₁ : mergeWeb K 1 1 ∈ webSpan K [upward one, upward one] [upward two] :=
    mergeWeb_mem (n := 4) 1 1
  have m₁₃ : mergeWeb K 1 3 ∈ webSpan K [upward one, upward three] [] :=
    mergeWeb_mem (n := 4) 1 3
  have m₂₂ : mergeWeb K 2 2 ∈ webSpan K [upward two, upward two] [] :=
    mergeWeb_mem (n := 4) 2 2
  have s₁₂ : splitWeb K 1 2 ∈ webSpan K [upward three] [upward one, upward two] :=
    splitWeb_mem (n := 4) 1 2
  have s₁₁ : splitWeb K 1 1 ∈ webSpan K [upward two] [upward one, upward one] :=
    splitWeb_mem (n := 4) 1 1
  have hm : DiagEq (relations 4 v) [upward one, upward one, upward two] []
      (whisk K [upward one] [] (mergeWeb K 1 2) * mergeWeb K 1 3)
      (whisk K [] [upward two] (mergeWeb K 1 1) * mergeWeb K 2 2) :=
    (diagEq_of_rel (Or.inl (Relation.mergeAssoc (v := v) 1 1 2 (by decide)))
      (mul_mem_cells (whisk_mem [] [upward two] m₁₁ rfl rfl) m₂₂)
      (mul_mem_cells (whisk_mem [upward one] [] m₁₂ rfl rfl) m₁₃)).symm
  have b₁₂ : DiagEq (relations 4 v) [upward three] [upward three]
      (splitWeb K 1 2 * mergeWeb K 1 2) (qBinomial v 3 1 • 1) :=
    diagEq_of_rel (Or.inl (Relation.bigon (v := v) 1 2 (by decide)))
      (mul_mem_cells s₁₂ m₁₂) (Submodule.smul_mem _ _ (one_mem_webSpan rfl))
  have b₁₁ : DiagEq (relations 4 v) [upward two] [upward two]
      (splitWeb K 1 1 * mergeWeb K 1 1) (qBinomial v 2 1 • 1) :=
    diagEq_of_rel (Or.inl (Relation.bigon (v := v) 1 1 (by decide)))
      (mul_mem_cells s₁₁ m₁₁) (Submodule.smul_mem _ _ (one_mem_webSpan rfl))
  have l₁ := loop (K := K) v one
  have l₂ := loop (K := K) v two
  have e := (split_rotate (K := K) v).mul hm
  have hT₁ : layer K [] (.vertex (S := signature 4) ⟨.tagOut three, 1⟩) [] ∈
      webSpan K [] [upward one, upward three] := layer_mem_webSpan rfl rfl
  have hT₂ : layer K [] (.vertex (S := signature 4) ⟨.tagOut two, 1⟩) [] ∈
      webSpan K [] [upward two, upward two] := layer_mem_webSpan rfl rfl
  have f₁ := ((DiagEq.refl (rel := relations 4 v) hT₁).mul
    (b₁₂.whisk [upward one] [])).mul (DiagEq.refl (rel := relations 4 v) m₁₃)
  have f₂ := ((DiagEq.refl (rel := relations 4 v) hT₂).mul
    (b₁₁.whisk [] [upward two])).mul (DiagEq.refl (rel := relations 4 v) m₂₂)
  have g₁ := l₁.smul (qBinomial v 3 1)
  have g₂ := l₂.smul (qBinomial v 2 1)
  simp only [map_mul, map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul,
    mul_assoc] at e f₁ f₂ g₁ g₂
  have h := g₁.symm.trans (f₁.symm.trans (e.trans (f₂.trans g₂)))
  have h' := h.symm.sub (DiagEq.refl (rel := relations 4 v) h.mem_left)
  rw [sub_self, ← sub_smul] at h'
  convert h' using 2
  norm_num
  ring

end Skein.CKM.SplitSide
