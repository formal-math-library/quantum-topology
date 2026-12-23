/-
The generating pieces of SL_n webs between powers of 1⁺.
-/
import Canon.Lemmas.WebCategory.CKM.Reduction

/-!
# Every web between powers of `1⁺` is made from crossings and determinants

* `Skein.CKM.reduces`: every web reduces to crossings and determinants.
* `Skein.CKM.gen_webMor`: the statement for webs between powers of `1⁺`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] {v : Kˣ} {hn : 1 < n} {hv : ∀ i : ℤ, v ^ i = 1 → i = 0}

/-- A split of `n` reduces to the inclusion of the determinant. -/
theorem reduces_splitTop (k : Label n) :
    Reduces v hn hv [] [upward k, upward k.compl] (splitWeb K k.1 k.compl.1) := by
  have h : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  have hs := splitWeb_mem (n := n) (K := K) k.1 k.compl.1
  rw [strand_of_mem k.2, strand_of_mem k.compl.2, h, strand_of_le le_rfl] at hs
  have e := splitWeb_toWord (v := v) (hn := hn) k k.compl h.le
  rw [h, strand_of_le le_rfl] at e
  refine reduces_of_splitOnes (r := 1) (by simp [wordCount, h]) hs ?_
  rwa [one_smul]

/-- A merge below `n` reduces to a split after a merge. -/
theorem reduces_mergeWeb (k l : Label n) (h : k.1 + l.1 < n) :
    Reduces v hn hv [upward k, upward l] [upward (k.add l h)] (mergeWeb K k.1 l.1) := by
  have hs := mergeWeb_mem (n := n) (K := K) k.1 l.1
  rw [strand_of_mem k.2, strand_of_mem l.2,
    strand_of_mem ⟨by have := k.2; omega, h⟩] at hs
  have e := fromWord_mergeWeb (v := v) (hn := hn) k l h.le
  have e' := e.mul (DiagEq.refl (splitOnes_mem (K := K) hn (k.1 + l.1)))
  have hc : conjugate hn [upward k, upward l] [upward (k.add l h)] (mergeWeb K k.1 l.1) =
      fromWord K hn [upward k, upward l] * mergeWeb K k.1 l.1 * splitOnes n K (k.1 + l.1) := by
    simp [conjugate, Label.add]
  refine ⟨hs, gen_cast (a := k.1 + l.1) (b := k.1 + l.1) (by simp [wordCount])
    (by simp [wordCount, Label.add]) _ (gen_congr ((DiagEq.of_eq ?_ hc).trans
      (e'.trans (DiagEq.of_eq e'.mem_right rfl))) (gen_mergeSplitOnes h.le))⟩
  simpa [wordCount, Label.add] using conjugate_mem (K := K) hn hs

/-- A split below `n` reduces to a split after a merge. -/
theorem reduces_splitWeb (k l : Label n) (h : k.1 + l.1 < n) :
    Reduces v hn hv [upward (k.add l h)] [upward k, upward l] (splitWeb K k.1 l.1) := by
  have hs := splitWeb_mem (n := n) (K := K) k.1 l.1
  rw [strand_of_mem k.2, strand_of_mem l.2,
    strand_of_mem ⟨by have := k.2; omega, h⟩] at hs
  have e := splitWeb_toWord (v := v) (hn := hn) k l h.le
  have e' := (DiagEq.refl (mergeOnes_mem (K := K) hn (k.1 + l.1))).mul e
  have hc : conjugate hn [upward (k.add l h)] [upward k, upward l] (splitWeb K k.1 l.1) =
      mergeOnes n K (k.1 + l.1) * (splitWeb K k.1 l.1 * toWord K hn [upward k, upward l]) := by
    simp [conjugate, Label.add, mul_assoc]
  refine ⟨hs, gen_cast (a := k.1 + l.1) (b := k.1 + l.1) (by simp [wordCount, Label.add])
    (by simp [wordCount]) _ (gen_congr ((DiagEq.of_eq ?_ hc).trans
      (e'.trans (DiagEq.of_eq e'.mem_right rfl))) (gen_mergeSplitOnes h.le))⟩
  simpa [wordCount, Label.add] using conjugate_mem (K := K) hn hs

/-- A tag reduces to a split after a merge. -/
theorem reduces_tagWebRight (k : Label n) :
    Reduces v hn hv [upward k] [downward k.compl] (tagWebRight K k) := by
  have h := tag_cotag (K := K) v k
  have hm := mergeOnes_mem (K := K) hn k.1
  have hs := splitOnes_mem (K := K) hn k.1
  rw [strand_of_mem k.2] at hm hs
  have e := ((DiagEq.refl (rel := relations n v) hm).mul h).mul (DiagEq.refl hs)
  have hk : k.compl.compl = k := k.compl_compl
  have hc : conjugate hn [upward k] [downward k.compl] (tagWebRight K k) =
      mergeOnes n K k.1 * (tagWebRight K k * cotagWebRight K k.compl) * splitOnes n K k.1 := by
    simp [conjugate, hk, mul_assoc]
  refine ⟨tagWebRight_mem_webSpan k, gen_cast (a := k.1) (b := k.1) (by simp [wordCount])
    (by simp [wordCount, hk]) _ (gen_congr ((DiagEq.of_eq ?_ hc).trans (e.trans
      (DiagEq.of_eq e.mem_right (show _ = mergeSplitOnes n K k.1 by simp [mergeSplitOnes]))))
      (gen_mergeSplitOnes k.2.2.le))⟩
  simpa [wordCount, hk] using conjugate_mem (K := K) hn (tagWebRight_mem_webSpan k)

/-- The cup of an upward strand reduces to the inclusion of the determinant. -/
theorem reduces_cup_upward (k : Label n) :
    Reduces v hn hv [] [upward k, downward k] (layer K [] (.cup (upward k)) []) := by
  have h : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  have hcup : layer K [] (.cup (upward k)) [] ∈ webSpan K [] [upward k, downward k] :=
    layer_mem_webSpan rfl rfl
  have hs := splitOnes_mem (K := K) hn k.1
  have hs' := splitOnes_mem (K := K) hn k.compl.1
  rw [strand_of_mem k.2] at hs
  rw [strand_of_mem k.compl.2] at hs'
  have hcot : cotagWebRight K k ∈ webSpan K [downward k] [upward k.compl] := cotagWebRight_mem k
  have e1 := ((DiagEq.refl (rel := relations n v) hcup).mul
    (diagEq_exchange (rel := relations n v) hcot hs)).mul
      (DiagEq.refl (rel := relations n v)
        (whisk_mem (x' := ones hn k.1 ++ [upward k.compl]) (ones hn k.1) [] hs'
          (List.append_nil _) (by rw [List.append_nil, ← ones_add])))
  have e2 := splitWeb_toWord (v := v) (hn := hn) k k.compl h.le
  rw [h, strand_of_le le_rfl] at e2
  have hw : wordCount [upward k, downward k] = n := by simp [wordCount, h]
  have hsp : splitWeb K k.1 k.compl.1 =
      layer K [] (.cup (upward k)) [] * whisk K [upward k] [] (cotagWebRight K k) := by
    have hk := k.2
    rw [splitWeb, if_neg (by omega), dif_pos ⟨k.2.1, k.compl.2.1⟩, dif_neg (by omega),
      dif_pos ⟨k.2.2, k.compl.2.2⟩]
  refine reduces_of_splitOnes (r := 1) hw hcup ?_
  rw [one_smul]
  refine ((DiagEq.of_eq ?_ ?_).trans
    ((e1.cast rfl (by rw [h])).trans (DiagEq.of_eq ?_ ?_))).trans e2
  · simpa only [hw] using mul_mem_cells hcup (toWord_mem hn _)
  · simp [toWord, map_mul, mul_assoc]
  · simpa only [h] using (e1.cast rfl (by rw [h])).mem_right
  · rw [hsp]; simp [toWord, mul_assoc]

/-- The cap of an upward strand reduces to the projection to the determinant. -/
theorem reduces_cap_upward (k : Label n) :
    Reduces v hn hv [upward k, downward k] [] (layer K [] (.cap (upward k)) []) := by
  have h : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  have hcap : layer K [] (.cap (upward k)) [] ∈ webSpan K [upward k, downward k] [] :=
    layer_mem_webSpan rfl rfl
  have hs := mergeOnes_mem (K := K) hn k.1
  have hs' := mergeOnes_mem (K := K) hn k.compl.1
  rw [strand_of_mem k.2] at hs
  rw [strand_of_mem k.compl.2] at hs'
  have htag := tagWebRight_compl_mem (K := K) k
  have e1 := ((DiagEq.refl (rel := relations n v)
        (whisk_mem (y' := ones hn k.1 ++ [upward k.compl]) (ones hn k.1) [] hs'
          (by rw [List.append_nil, ← ones_add]) (List.append_nil _))).mul
    (diagEq_exchange (rel := relations n v) htag hs).symm).mul
      (DiagEq.refl (rel := relations n v) hcap)
  have e2 := fromWord_mergeWeb (v := v) (hn := hn) k k.compl h.le
  rw [h, strand_of_le le_rfl] at e2
  have hw : wordCount [upward k, downward k] = n := by simp [wordCount, h]
  have hm : mergeWeb K k.1 k.compl.1 =
      whisk K [upward k] [] (tagWebRight K k.compl) * layer K [] (.cap (upward k)) [] := by
    have h1 := mergeWeb_compl (K := K) k.compl
    rwa [k.compl_compl] at h1
  refine reduces_of_mergeOnes (r := 1) hw hcap ?_
  rw [one_smul]
  refine ((DiagEq.of_eq ?_ ?_).trans
    ((e1.cast (by rw [h]) rfl).trans (DiagEq.of_eq ?_ ?_))).trans e2
  · simpa only [hw] using mul_mem_cells (fromWord_mem hn _) hcap
  · simp [fromWord, map_mul, mul_assoc]
  · simpa only [h] using (e1.cast (by rw [h]) rfl).mem_right
  · rw [hm]; simp [fromWord, mul_assoc]

/-- The cup of a downward strand reduces to the inclusion of the determinant. -/
theorem reduces_cup_downward (k : Label n) :
    Reduces v hn hv [] [downward k, upward k] (layer K [] (.cup (downward k)) []) := by
  have h : k.compl.1 + k.1 = n := Nat.sub_add_cancel k.2.2.le
  have hw : wordCount [downward k, upward k] = n := by simp [wordCount, h]
  have hu : toWord K hn [upward k.compl, upward k] ∈
      webSpan K [upward k.compl, upward k] (ones hn n) := by
    simpa [wordCount, h] using toWord_mem (K := K) hn [upward k.compl, upward k]
  have e1 := (cupDown_cotag (K := K) v k).mul (DiagEq.refl (rel := relations n v) hu)
  have e2 := splitWeb_toWord (v := v) (hn := hn) k.compl k h.le
  rw [h, strand_of_le le_rfl] at e2
  have hcup : layer K [] (.cup (downward k)) [] ∈ webSpan K [] [downward k, upward k] :=
    layer_mem_webSpan rfl rfl
  refine reduces_of_splitOnes hw hcup ((DiagEq.of_eq ?_ ?_).trans (e1.trans
    ((DiagEq.of_eq e1.mem_right (smul_mul_assoc _ _ _)).trans (e2.smul _))))
  · simpa only [hw] using mul_mem_cells hcup (toWord_mem hn _)
  · simp [toWord, map_mul, mul_assoc]

/-- The cap of a downward strand reduces to the projection to the determinant. -/
theorem reduces_cap_downward (k : Label n) :
    Reduces v hn hv [downward k, upward k] [] (layer K [] (.cap (downward k)) []) := by
  have h : k.compl.1 + k.1 = n := Nat.sub_add_cancel k.2.2.le
  have hw : wordCount [downward k, upward k] = n := by simp [wordCount, h]
  have hu : fromWord K hn [upward k.compl, upward k] ∈
      webSpan K (ones hn n) [upward k.compl, upward k] := by
    simpa [wordCount, h] using fromWord_mem (K := K) hn [upward k.compl, upward k]
  have e1 := (DiagEq.refl (rel := relations n v) hu).mul (capDown_tag (K := K) v k)
  have e2 := fromWord_mergeWeb (v := v) (hn := hn) k.compl k h.le
  rw [h, strand_of_le le_rfl] at e2
  have hcap : layer K [] (.cap (downward k)) [] ∈ webSpan K [downward k, upward k] [] :=
    layer_mem_webSpan rfl rfl
  refine reduces_of_mergeOnes hw hcap ((DiagEq.of_eq ?_ ?_).trans (e1.trans
    ((DiagEq.of_eq e1.mem_right (mul_smul_comm _ _ _)).trans (e2.smul _))))
  · simpa only [hw] using mul_mem_cells (fromWord_mem hn _) hcap
  · simp [fromWord, map_mul, mul_assoc]

/-- Cups reduce. -/
theorem reduces_cup (c : (signature n).Colour) :
    Reduces v hn hv [] [c, (signature n).dual c] (layer K [] (.cup c) []) := by
  rcases eq_upward_or_downward c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact reduces_cup_upward k
  · exact reduces_cup_downward k

/-- Caps reduce. -/
theorem reduces_cap (c : (signature n).Colour) :
    Reduces v hn hv [c, (signature n).dual c] [] (layer K [] (.cap c) []) := by
  rcases eq_upward_or_downward c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact reduces_cap_upward k
  · exact reduces_cap_downward k

/-- Turning a vertex keeps the property. -/
theorem Reduces.turn {x : Vertex n}
    (h : Reduces v hn hv [] ((signature n).legs x) (layer K [] (.vertex x) [])) :
    Reduces v hn hv [] ((signature n).legs ((signature n).turn x))
      (layer K [] (.vertex ((signature n).turn x)) []) := by
  rcases hx : (signature n).legs x with _ | ⟨c, t⟩
  · exact absurd (congrArg List.length hx) (by
      simp only [signature, List.length_rotate, x.1.length_baseLegs, List.length_nil]
      exact NeZero.ne _)
  rw [hx] at h
  have hd : (signature n).dual ((signature n).dual c) = c := (signature n).dual_dual c
  have h1 := reduces_cup (v := v) (hn := hn) (hv := hv) ((signature n).dual c)
  rw [hd] at h1
  have h2 := h.whisk [(signature n).dual c] [c]
  have h3 := (reduces_cap (v := v) (hn := hn) (hv := hv) ((signature n).dual c)).whisk [] (t ++ [c])
  rw [hd] at h3
  simp only [List.append_nil, List.nil_append, List.cons_append, whisk_layer] at h2 h3
  have h4 := (h1.mul h2).mul h3
  have hl : (signature n).legs ((signature n).turn x) = t ++ [c] :=
    ((signature n).legs_turn x).trans ((congrArg (List.rotate · 1) hx).trans (by simp))
  have hy : t ++ [c] = [] ++ (Piece.vertex ((signature n).turn x)).cod ++ [] :=
    hl.symm.trans (List.append_nil _).symm
  rw [hl]
  refine h4.congr (DiagEq.symm ⟨h4.1, layer_mem_webSpan rfl hy,
    mem_ideal_of_mem (Or.inl ⟨_, _, IsotopyMove.turn (S := signature n) x c t hx, ?_⟩)
      (Submodule.sub_mem _ h4.1 (layer_mem_webSpan rfl hy))⟩)
  simp [layerProd, layer, mul_assoc]

/-- If one position of a vertex reduces, all do. -/
theorem reduces_vertex_of_turn {x : VertexKind n} {i₀ : Fin x.arity}
    (h : Reduces v hn hv [] ((signature n).legs ⟨x, i₀⟩) (layer K [] (.vertex (⟨x, i₀⟩ : Vertex n)) []))
    (i : Fin x.arity) :
    Reduces v hn hv [] ((signature n).legs ⟨x, i⟩) (layer K [] (.vertex (⟨x, i⟩ : Vertex n)) []) := by
  have key : ∀ j, ∀ y : Vertex n, ((signature n).turn)^[j] ⟨x, i₀⟩ = y →
      Reduces v hn hv [] ((signature n).legs y) (layer K [] (.vertex y) []) := by
    intro j
    induction j with
    | zero => rintro y rfl; exact h
    | succ j ih =>
      rintro y rfl
      erw [Function.iterate_succ_apply']
      exact (ih _ rfl).turn
  have hit : ∀ j : ℕ, (fun w : Vertex n => (⟨w.1, w.2 + 1⟩ : Vertex n))^[j] ⟨x, i₀⟩ =
      ⟨x, ⟨((i₀ : ℕ) + j) % x.arity, Nat.mod_lt _ (NeZero.pos _)⟩⟩ := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt i₀.2]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      rw [Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  refine key (i.1 + (x.arity - i₀.1)) _ ((hit _).trans (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
  show ((i₀ : ℕ) + (i.1 + (x.arity - i₀.1))) % x.arity = i.1
  rw [show (i₀ : ℕ) + (i.1 + (x.arity - i₀.1)) = i.1 + x.arity by have := i₀.2; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- A merge vertex in the first position reduces. -/
theorem reduces_vertex_merge (k l : Label n) (h : k.1 + l.1 < n) :
    Reduces v hn hv [] [downward l, downward k, upward (k.add l h)]
      (layer K [] (.vertex (⟨.merge k l h, 0⟩ : Vertex n)) []) := by
  set j := k.add l h
  have hV : layer K [] (.vertex (⟨.merge k l h, 0⟩ : Vertex n)) [] ∈
      webSpan K [] (downward l :: [downward k, upward j]) :=
    layer_mem_webSpan rfl rfl
  have e1 := cup_bend (relations n v) hV
  have hd : ∀ a : Label n, (signature n).dual (downward a) = upward a := fun a =>
    Prod.ext rfl (neg_neg _)
  simp only [hd, whisk_layer, List.append_nil] at e1
  have hb : layer K [upward l] (.vertex (⟨.merge k l h, 0⟩ : Vertex n)) [] *
      layer K [] (.cap (upward l)) [downward k, upward j] ∈
        webSpan K [upward l] (downward k :: [upward j]) :=
    mul_mem_cells (y := [upward l, downward l, downward k, upward j])
      (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have e2 := cup_bend (relations n v) hb
  simp only [hd] at e2
  have hm : mergeWeb K k.1 l.1 = whisk K [upward k] []
        (layer K [upward l] (.vertex (⟨.merge k l h, 0⟩ : Vertex n)) [] *
          layer K [] (.cap (upward l)) [downward k, upward j]) *
      layer K [] (.cap (upward k)) [upward j] := by
    rw [mergeWeb, if_neg (by omega), dif_pos ⟨k.2.1, l.2.1⟩, dif_pos h, map_mul, whisk_layer,
      whisk_layer]
    rfl
  rw [← hm] at e2
  have r1 := ((reduces_cup_downward k).whisk [] [upward l]).mul
    ((reduces_mergeWeb (v := v) (hn := hn) (hv := hv) k l h).whisk [downward k] [])
  simp only [List.nil_append, List.cons_append, List.append_nil, whisk_layer] at r1
  have r2 := (reduces_cup_downward l).mul ((r1.congr e2.symm).whisk [downward l] [])
  simp only [List.nil_append, List.cons_append, List.append_nil] at r2
  exact r2.congr e1.symm

/-- A split vertex in the first position reduces. -/
theorem reduces_vertex_split (k l : Label n) (h : k.1 + l.1 < n) :
    Reduces v hn hv [] [downward (k.add l h), upward k, upward l]
      (layer K [] (.vertex (⟨.split k l h, 0⟩ : Vertex n)) []) := by
  set j := k.add l h
  have hV : layer K [] (.vertex (⟨.split k l h, 0⟩ : Vertex n)) [] ∈
      webSpan K [] (downward j :: [upward k, upward l]) :=
    layer_mem_webSpan rfl rfl
  have e1 := cup_bend (relations n v) hV
  have hd : (signature n).dual (downward j) = upward j := Prod.ext rfl (neg_neg _)
  have hm : splitWeb K k.1 l.1 =
      whisk K [upward j] [] (layer K [] (.vertex (⟨.split k l h, 0⟩ : Vertex n)) []) *
        layer K [] (.cap (upward j)) [upward k, upward l] := by
    rw [splitWeb, if_neg (by omega), dif_pos ⟨k.2.1, l.2.1⟩, dif_pos h, whisk_layer]
    rfl
  rw [hd, ← hm] at e1
  have r := (reduces_cup_downward j).mul
    ((reduces_splitWeb (v := v) (hn := hn) (hv := hv) k l h).whisk [downward j] [])
  simp only [List.cons_append, List.append_nil, List.nil_append] at r
  exact r.congr e1.symm

/-- Vertices reduce. -/
theorem reduces_vertex (x : Vertex n) :
    Reduces v hn hv [] ((signature n).legs x) (layer K [] (.vertex x) []) := by
  obtain ⟨x, i⟩ := x
  cases x with
  | merge k l h =>
    refine reduces_vertex_of_turn (x := .merge k l h) (i₀ := (0 : Fin 3)) ?_ i
    exact reduces_vertex_merge k l h
  | split k l h =>
    refine reduces_vertex_of_turn (x := .split k l h) (i₀ := (0 : Fin 3)) ?_ i
    exact reduces_vertex_split k l h
  | tagIn k =>
    refine reduces_vertex_of_turn (x := .tagIn k) (i₀ := (1 : Fin 2)) ?_ i
    obtain ⟨l, rfl⟩ : ∃ l : Label n, k = l.compl := ⟨k.compl, k.compl_compl.symm⟩
    have e := cup_bendLeft (relations n v) (K := K) (legs_tagIn l)
    rw [← tagWebRight_eq_bendLeft] at e
    have r := (reduces_cup_downward l).mul
      ((reduces_tagWebRight (v := v) (hn := hn) (hv := hv) l).whisk [downward l] [])
    simp only [List.cons_append, List.append_nil, List.nil_append] at r
    erw [legs_tagIn]
    exact r.congr e.symm
  | tagOut k =>
    refine reduces_vertex_of_turn (x := .tagOut k) (i₀ := (1 : Fin 2)) ?_ i
    obtain ⟨l, rfl⟩ : ∃ l : Label n, k = l.compl := ⟨k.compl, k.compl_compl.symm⟩
    erw [legs_tagOut]
    exact (reduces_splitTop l).congr (splitWeb_compl v l).symm

/-- One layer reduces. -/
theorem reduces_layer (l : List (signature n).Colour) (p : (signature n).Piece)
    (r : List (signature n).Colour) :
    Reduces v hn hv (l ++ p.dom ++ r) (l ++ p.cod ++ r) (layer K l p r) := by
  have h : Reduces v hn hv p.dom p.cod (layer K [] p []) := by
    cases p with
    | cup c => exact reduces_cup c
    | cap c => exact reduces_cap c
    | vertex x => exact reduces_vertex x
  have h' := h.whisk l r
  rwa [whisk_layer, List.append_nil, List.nil_append] at h'

/-- Every web reduces to crossings and determinants. -/
theorem reduces {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y) : Reduces v hn hv x y m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      exact reduces_one x
    | cons a d ih =>
      obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons]
      exact (reduces_layer a.1 a.2.1 a.2.2).mul (ih h4)
  | zero => exact reduces_zero x y
  | add m m' _ _ ih ih' => exact ih.add ih'
  | smul r m _ ih => exact ih.smul r

/-- Every web between powers of `1⁺` is made from crossings and determinants. -/
theorem gen_webMor {a b : ℕ} {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) :
    (detData v hn hv).Gen (webMor v hn m h) := by
  have e : conjugate hn (ones hn a) (ones hn b) m = m := by
    simp [conjugate, fromWord_ones, toWord_ones]
  exact gen_congr (DiagEq.of_eq h e.symm)
    (gen_cast (wordCount_ones hn a) (wordCount_ones hn b) (e.symm ▸ h) (reduces h).2)

end Skein.CKM
