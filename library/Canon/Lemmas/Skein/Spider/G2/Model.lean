/-
The state model of the G2 spider.
-/
import Canon.Lemmas.Skein.Spider.G2.Action

/-!
# The state model of the G2 spider

Cup, cap and vertex are read as invariant tensors of the seven-dimensional module of `U_q(g_2)`,
normalised so that the bigon relation holds.  A coefficient at a given final state is computed
from the top layer down.

* `Skein.G2.pieceList`, `Skein.G2.model`: the model.
* `Skein.G2.evalWith`, `Skein.G2.stateOp_layerProd`: evaluation of lists of layers.
* `Skein.G2.stateOp_apply_back`: evaluation from a final state.
* `Skein.G2.stateOp_rotated_apply`: the coefficients of a rotated combination.
* `Skein.G2.stateOp_isotopyMove`: isotopic pictures act equally.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

/-- The states of a cup, with their weights. -/
def cupList : List (B2.Mono × List Label) :=
  [(⟨1, 0, 1⟩, [6, 0]), (⟨-1, 1, 1⟩, [5, 1]), (⟨1, 4, 1⟩, [4, 2]), (⟨-1, 6, 0⟩, [3, 3]),
    (⟨1, 6, 1⟩, [2, 4]), (⟨-1, 9, 1⟩, [1, 5]), (⟨1, 10, 1⟩, [0, 6])]

/-- The weight of a cap on two labels. -/
def capList : List Label → List (B2.Mono × List Label)
  | [0, 6] => [(⟨1, 0, -1⟩, [])]
  | [1, 5] => [(⟨-1, -1, -1⟩, [])]
  | [2, 4] => [(⟨1, -4, -1⟩, [])]
  | [3, 3] => [(⟨-1, -6, 0⟩, [])]
  | [4, 2] => [(⟨1, -6, -1⟩, [])]
  | [5, 1] => [(⟨-1, -9, -1⟩, [])]
  | [6, 0] => [(⟨1, -10, -1⟩, [])]
  | _ => []

/-- The invariant tensor of the vertex. -/
def vertexList : List (B2.Mono × List Label) :=
  [(⟨-1, 16, 1⟩, [0, 3, 6]), (⟨1, 14, 2⟩, [0, 4, 5]), (⟨-1, 11, 2⟩, [0, 5, 4]),
    (⟨1, 10, 1⟩, [0, 6, 3]), (⟨1, 14, 2⟩, [1, 2, 6]), (⟨-1, 13, 1⟩, [1, 3, 5]),
    (⟨1, 11, 1⟩, [1, 5, 3]), (⟨-1, 9, 2⟩, [1, 6, 2]), (⟨-1, 11, 2⟩, [2, 1, 6]),
    (⟨1, 10, 1⟩, [2, 3, 4]), (⟨-1, 8, 1⟩, [2, 4, 3]), (⟨1, 6, 2⟩, [2, 6, 1]),
    (⟨1, 10, 1⟩, [3, 0, 6]), (⟨1, 11, 1⟩, [3, 1, 5]), (⟨-1, 8, 1⟩, [3, 2, 4]),
    (⟨1, 8, 0⟩, [3, 3, 3]), (⟨-1, 10, 0⟩, [3, 3, 3]), (⟨1, 8, 1⟩, [3, 4, 2]),
    (⟨-1, 5, 1⟩, [3, 5, 1]), (⟨-1, 6, 1⟩, [3, 6, 0]), (⟨-1, 9, 2⟩, [4, 0, 5]),
    (⟨1, 8, 1⟩, [4, 2, 3]), (⟨-1, 6, 1⟩, [4, 3, 2]), (⟨1, 4, 2⟩, [4, 5, 0]),
    (⟨1, 6, 2⟩, [5, 0, 4]), (⟨-1, 5, 1⟩, [5, 1, 3]), (⟨1, 3, 1⟩, [5, 3, 1]),
    (⟨-1, 1, 2⟩, [5, 4, 0]), (⟨-1, 6, 1⟩, [6, 0, 3]), (⟨1, 4, 2⟩, [6, 1, 2]),
    (⟨-1, 1, 2⟩, [6, 2, 1]), (⟨1, 0, 1⟩, [6, 3, 0])]

/-- The weighted states that a piece makes of a state of its lower word. -/
def pieceList : singleSignature.Piece → List Label → List (B2.Mono × List Label)
  | .cup _, [] => cupList
  | .cap _, s => capList s
  | .vertex _, [] => vertexList
  | _, _ => []

/-- The weighted states that a list of layers makes of a state, the pieces being read by `f`. -/
def evalWith (f : singleSignature.Piece → List Label → List (B2.Mono × List Label)) :
    List singleSignature.Layer → List Label → List (B2.Mono × List Label)
  | [], s => [(1, s)]
  | x :: d, s =>
      if x.1.length + x.2.2.length ≤ s.length then
        (f x.2.1 ((s.drop x.1.length).take (s.length - x.2.2.length - x.1.length))).flatMap
          fun p => (evalWith f d (s.take x.1.length ++ p.2 ++ s.drop (s.length - x.2.2.length))).map
            fun r => (p.1 * r.1, r.2)
      else []

/-- The lists of `n` labels. -/
def allStates : ℕ → List (List Label)
  | 0 => [[]]
  | n + 1 => (List.finRange 7).flatMap fun a => (allStates n).map (a :: ·)

/-- Every list of labels is listed. -/
theorem mem_allStates : ∀ s : List Label, s ∈ allStates s.length
  | [] => List.mem_singleton.2 rfl
  | a :: s => List.mem_flatMap.2 ⟨a, List.mem_finRange _, List.mem_map.2 ⟨s, mem_allStates s, rfl⟩⟩

/-- The weighted states that a piece sends to a given state. -/
def pieceBack (p : singleSignature.Piece) (r : List Label) : List (B2.Mono × List Label) :=
  (allStates p.dom.length).flatMap fun t =>
    ((pieceList p t).filter fun x => x.2 = r).map fun x => (x.1, t)

/-- The formal test that a weighted list of states vanishes. -/
def vanishes (l : List (B2.Mono × List Label)) : Bool :=
  l.all fun p => B2.Mono.cancels ((l.filter fun r => r.2 = p.2).map Prod.fst)

/-- The pieces, one for each kind. -/
def allPieces : List singleSignature.Piece :=
  [.cup (), .cap (), .vertex ()]

/-- Every piece is listed. -/
theorem mem_allPieces (p : singleSignature.Piece) : p ∈ allPieces := by
  rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [allPieces]

/-- A piece reads only states of its lower word and writes states of its upper word. -/
theorem length_of_mem_pieceList {p : singleSignature.Piece} {t : List Label}
    {x : B2.Mono × List Label} (h : x ∈ pieceList p t) :
    t.length = p.dom.length ∧ x.2.length = p.cod.length := by
  have key : ∀ p ∈ allPieces, ∀ t ∈ allStates (Piece.dom (S := singleSignature) p).length,
      ∀ x ∈ pieceList p t, x.2.length = (Piece.cod (S := singleSignature) p).length :=
          by decide +kernel
  suffices hl : t.length = p.dom.length from
    ⟨hl, key p (mem_allPieces p) t (hl ▸ mem_allStates t) x h⟩
  rcases p with c | c | v
  · rcases t with _ | ⟨a, t⟩
    · rfl
    · simp [pieceList] at h
  · simp only [pieceList] at h
    unfold capList at h
    split at h <;> simp_all [Piece.dom]
  · rcases t with _ | ⟨a, t⟩
    · rfl
    · simp [pieceList] at h

/-- The factor that turning a leg with this label from the first place to the last collects. -/
def turnWeight : Label → B2.Mono :=
  ![⟨1, -10, 0⟩, ⟨1, -8, 0⟩, ⟨1, -2, 0⟩, 1, ⟨1, 2, 0⟩, ⟨1, 8, 0⟩, ⟨1, 10, 0⟩]

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The coefficient of a weighted list at a state. -/
theorem vec_apply (l : List (B2.Mono × List Label)) (o : List Label) :
    B2.Mono.vec (K := K) q l o =
      (((l.filter fun r => r.2 = o).map Prod.fst).map (B2.Mono.eval q)).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨m, s⟩ := r
    rw [B2.Mono.vec_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : s = o <;> simp [h]

/-- The state model. -/
def model : StrandModel K (Piece.dom (S := singleSignature)) (Piece.cod (S := singleSignature))
    Label where
  ok _ _ := True
  loc := StateSum.locOf fun p t => (pieceList p t).map fun r => (B2.Mono.eval q r.1, r.2)
  loc_mem p t _ := by
    refine (Finsupp.mem_supported' K _).2 fun o ho => ?_
    change B2.Mono.vec q (pieceList p t) o = 0
    rw [vec_apply, List.filter_eq_nil_iff.2 fun r hr he => ho ?_]
    · simp
    · obtain rfl : r.2 = o := by simpa using he
      exact List.forall₂_iff_get.2 ⟨(length_of_mem_pieceList hr).2.symm, fun _ _ _ => trivial⟩

/-- The states of a word are the lists of its length. -/
theorem mem_states_iff {x : List singleSignature.Colour} {s : List Label} :
    s ∈ (model q).states x ↔ s.length = x.length :=
  ⟨fun h => (List.Forall₂.length_eq h).symm,
    fun h => List.forall₂_iff_get.2 ⟨h.symm, fun _ _ _ => trivial⟩⟩

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The operator of a list of layers is its evaluation. -/
theorem stateOp_layerProd (d : List singleSignature.Layer) (s : List Label) :
    stateOp (model q).loc (layerProd K d) (Finsupp.single s 1) =
      B2.Mono.vec q (evalWith pieceList d s) := by
  refine (StateSum.stateOp_prod _ d s).trans (congrArg StateSum.toFinsupp ?_)
  induction d generalizing s with
  | nil => simp [StateSum.evalLayers, evalWith]
  | cons x d ih =>
    simp only [StateSum.evalLayers, evalWith]
    split
    · simp [List.map_flatMap, List.flatMap_map, ih, Function.comp_def,
        B2.Mono.eval_mul q (qInt_two_ne_zero q)]
    · rfl

omit hq in
/-- Reading a piece backwards transposes it. -/
theorem vec_pieceBack (p : singleSignature.Piece) (t r : List Label) :
    B2.Mono.vec (K := K) q (pieceBack p r) t = B2.Mono.vec (K := K) q (pieceList p t) r := by
  rw [vec_apply, vec_apply]
  by_cases ht : t.length = p.dom.length
  · have hn : (allStates p.dom.length).Nodup := by
      rcases p with c | c | v <;>
        simp only [Piece.dom, List.length_cons, List.length_nil] <;> decide +kernel
    obtain ⟨a, b, hab⟩ := List.append_of_mem (ht ▸ mem_allStates t)
    rw [pieceBack, hab, List.flatMap_append, List.flatMap_cons]
    rw [hab] at hn
    have hne : ∀ u : List Label, (∀ x ∈ [u], x ≠ t) →
        (((pieceList p u).filter fun x => x.2 = r).map fun x => (x.1, u)).filter
          (fun x => x.2 = t) = [] := fun u hu => List.filter_eq_nil_iff.2 fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simpa using hu u (List.mem_singleton_self u)
    simp only [List.filter_append, List.filter_flatMap]
    have h₁ : ∀ u ∈ a, u ≠ t := fun u hu e => by
      subst e
      exact (List.nodup_append.1 hn).2.2 u hu u List.mem_cons_self rfl
    have h₂ : ∀ u ∈ b, u ≠ t := fun u hu e => by
      subst e
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hu
    rw [List.flatMap_eq_nil_iff.2 fun u hu => hne u (by simpa using h₁ u hu),
      List.flatMap_eq_nil_iff.2 fun u hu => hne u (by simpa using h₂ u hu)]
    simp [List.filter_map, Function.comp_def]
  · rw [show (pieceList p t) = [] from List.eq_nil_iff_forall_not_mem.2 fun x hx =>
      ht (length_of_mem_pieceList hx).1]
    rw [List.filter_eq_nil_iff.2 fun x hx => ?_]
    · simp
    · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simpa using fun e : u = t => ht (e ▸ (length_of_mem_pieceList (List.mem_of_mem_filter hy)).1)

omit hq in
/-- A combination written between two lists, at a state. -/
theorem embed_apply (pre post : List Label) (w : List Label →₀ K) (o : List Label) :
    embed K pre post w o = if o.take pre.length = pre ∧ o.drop (o.length - post.length) = post ∧
      pre.length + post.length ≤ o.length then
        w ((o.drop pre.length).take (o.length - post.length - pre.length)) else 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single t c =>
    classical
    rw [← Finsupp.smul_single_one t c, map_smul, embed_single, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : pre ++ t ++ post = o
    · subst h
      have e : (pre ++ t ++ post).length - post.length = pre.length + t.length := by simp; omega
      rw [if_pos rfl, if_pos ⟨by simp, by rw [e, List.drop_left' (by simp)], by simp⟩, e]
      simp
    · rw [if_neg h]
      split_ifs with h₁ h₂
      · refine absurd ?_ h
        rw [h₂]
        obtain ⟨e₁, e₂, e₃⟩ := h₁
        conv_rhs => rw [← List.take_append_drop pre.length o]
        rw [e₁, List.append_assoc]
        congr 1
        conv_rhs => rw [← List.take_append_drop (o.length - post.length - pre.length)
          (o.drop pre.length)]
        rw [List.drop_drop, show pre.length + (o.length - post.length - pre.length) =
          o.length - post.length by omega, e₂]
      · simp
      · simp

/-- One layer read by `f` on a state. -/
theorem vec_evalWith_layer (f : singleSignature.Piece → List Label → List (B2.Mono × List Label))
    (x : singleSignature.Layer) (s : List Label) :
    B2.Mono.vec (K := K) q (evalWith f [x] s) =
      if x.1.length + x.2.2.length ≤ s.length then
        embed K (s.take x.1.length) (s.drop (s.length - x.2.2.length))
          (B2.Mono.vec q (f x.2.1 ((s.drop x.1.length).take
            (s.length - x.2.2.length - x.1.length))))
      else 0 := by
  simp only [evalWith]
  split
  · generalize s.take x.1.length = pre, s.drop (s.length - x.2.2.length) = post
    generalize f x.2.1 _ = l
    induction l with
    | nil => simp
    | cons r l ih =>
      obtain ⟨m, t⟩ := r
      rw [List.flatMap_cons, B2.Mono.vec_append, ih, B2.Mono.vec_cons, map_add,
        B2.Mono.vec_map_mul q (qInt_two_ne_zero q), B2.Mono.vec_singleton,
        ← Finsupp.smul_single_one t, map_smul, embed_single, Finsupp.smul_single, smul_eq_mul,
        B2.Mono.eval_one, Finsupp.smul_single, smul_eq_mul]
  · simp

/-- Reading a layer backwards transposes it. -/
theorem vec_layer_back (x : singleSignature.Layer) (s o : List Label) :
    B2.Mono.vec (K := K) q (evalWith pieceBack [x] o) s =
      B2.Mono.vec (K := K) q (evalWith pieceList [x] s) o := by
  rw [vec_evalWith_layer, vec_evalWith_layer]
  by_cases hs : x.1.length + x.2.2.length ≤ s.length
  · by_cases ho : x.1.length + x.2.2.length ≤ o.length
    · rw [if_pos hs, if_pos ho, embed_apply, embed_apply, List.length_take,
        List.length_drop, List.length_take, List.length_drop,
        min_eq_left (by omega), min_eq_left (by omega),
        show o.length - (o.length - x.2.2.length) = x.2.2.length by omega,
        show s.length - (s.length - x.2.2.length) = x.2.2.length by omega, vec_pieceBack]
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd ⟨h₁.1.symm, h₁.2.1.symm, ho⟩ h₂
      · exact absurd ⟨h₂.1.symm, h₂.2.1.symm, hs⟩ h₁
      · rfl
    · rw [if_neg ho, if_pos hs, embed_apply, List.length_take, List.length_drop,
        min_eq_left (by omega),
        show s.length - (s.length - x.2.2.length) = x.2.2.length by omega, if_neg fun h => ho h.2.2]
      simp
  · by_cases ho : x.1.length + x.2.2.length ≤ o.length
    · rw [if_pos ho, if_neg hs, embed_apply, List.length_take, List.length_drop,
        min_eq_left (by omega),
        show o.length - (o.length - x.2.2.length) = x.2.2.length by omega, if_neg fun h => hs h.2.2]
      simp
    · rw [if_neg hs, if_neg ho]
      simp

/-- Appending a layer to an evaluation. -/
theorem evalWith_append_singleton
    (f : singleSignature.Piece → List Label → List (B2.Mono × List Label))
    (d : List singleSignature.Layer) (x : singleSignature.Layer) (s : List Label) :
    B2.Mono.vec (K := K) q (evalWith f (d ++ [x]) s) =
      ((evalWith f d s).map fun r =>
        B2.Mono.eval (K := K) q r.1 • B2.Mono.vec q (evalWith f [x] r.2)).sum := by
  induction d generalizing s with
  | nil => simp [evalWith, List.map, B2.Mono.vec]
  | cons y d ih =>
    simp only [List.cons_append, evalWith]
    split
    · generalize f y.2.1 _ = l
      induction l with
      | nil => simp
      | cons p l ihl =>
        rw [List.flatMap_cons, B2.Mono.vec_append, ihl, List.flatMap_cons, List.map_append,
          List.sum_append, B2.Mono.vec_map_mul q (qInt_two_ne_zero q), ih, List.map_map,
          List.smul_sum, List.map_map]
        congr 2
        refine List.map_congr_left fun r _ => ?_
        simp [B2.Mono.eval_mul q (qInt_two_ne_zero q), smul_smul, evalWith]
    · simp

/-- The coefficient at a final state is the evaluation from that state down. -/
theorem stateOp_apply_back (d : List singleSignature.Layer) (w : List Label →₀ K) (o : List Label) :
    stateOp (model q).loc (layerProd K d) w o =
      w.sum fun s c => c * B2.Mono.vec q (evalWith pieceBack d.reverse o) s := by
  induction d generalizing w with
  | nil =>
    simp only [layerProd, List.map_nil, List.prod_nil, stateOp_one, LinearMap.id_apply,
      List.reverse_nil, evalWith, B2.Mono.vec_singleton, B2.Mono.eval_one]
    classical
    simp [Finsupp.single_apply, Finsupp.sum_ite_eq]
  | cons x d ih =>
    rw [show layerProd K (x :: d) = layerProd K [x] * layerProd K d by simp [layerProd],
      stateOp_mul, LinearMap.comp_apply, ih, List.reverse_cons]
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hf, hg]
    | single s c =>
      rw [← Finsupp.smul_single_one s c, map_smul, Finsupp.sum_smul_index (fun _ => zero_mul _),
        Finsupp.smul_single_one, Finsupp.sum_single_index (zero_mul _), stateOp_layerProd,
        evalWith_append_singleton]
      generalize evalWith pieceBack d.reverse o = l
      induction l with
      | nil => simp
      | cons r l ihl =>
        obtain ⟨m, t⟩ := r
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, mul_add, ← ihl, B2.Mono.vec_cons]
        rw [Finsupp.sum_add]
        congr 1
        classical
        rw [vec_layer_back]
        simp [Finsupp.single_apply, Finsupp.sum_ite_eq, mul_comm, mul_left_comm]
        exact fun h => .inr (.inr h)

/-- The coefficients of a rotated combination are those of the combination, turned. -/
theorem stateOp_rotated_apply (k : ℕ) (m : singleSignature.Diagram K) {s : List Label} (b : Label)
    (hs : s.length + 1 = k) :
    stateOp (model q).loc (rotated k m) (Finsupp.single [] 1) (s ++ [b]) =
      B2.Mono.eval q (turnWeight b) *
        stateOp (model q).loc m (Finsupp.single [] 1) (b :: s) := by
  have hcup : stateOp (model q).loc (layer (S := singleSignature) K [] (.cup ()) [])
      (Finsupp.single [] 1) = B2.Mono.vec q cupList := by
    have := stateOp_layerProd q [([], Piece.cup (), [])] []
    rw [show layerProd K [([], Piece.cup (), [])] =
      layer (S := singleSignature) K [] (.cup ()) [] by simp [layerProd, layer]] at this
    rw [this]
    simp [evalWith, pieceList, cupList, B2.Mono.vec, List.flatMap,
      B2.Mono.eval_mul q (qInt_two_ne_zero q)]
  have hmid : ∀ a a' : Label, stateOp (model q).loc (whisk K (strands 1) (strands 1) m)
      (Finsupp.single [a, a'] 1) =
        embed K [a] [a'] (stateOp (model q).loc m (Finsupp.single [] 1)) := fun a a' => by
    have h := LinearMap.congr_fun (stateOp_whisk_comp_embed (model q).loc (strands 1) (strands 1)
      (pre := [a]) (post := [a']) rfl rfl m) (Finsupp.single [] 1)
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at h
  have hcap : ∀ u : List Label, stateOp (model q).loc
      (layer (S := singleSignature) K [] (.cap ()) (strands k)) (Finsupp.single u 1) (s ++ [b]) =
        if u.drop 2 = s ++ [b] ∧ u.length = k + 2 then
          B2.Mono.vec q (capList (u.take 2)) [] else 0 := fun u => by
    have := stateOp_layerProd q [([], Piece.cap (), strands k)] u
    rw [show layerProd K [([], Piece.cap (), strands k)] =
      layer (S := singleSignature) K [] (.cap ()) (strands k) by simp [layerProd, layer]] at this
    rw [this, vec_evalWith_layer]
    simp only [List.length_nil, Nat.zero_add, List.take_zero, List.drop_zero,
      List.length_replicate, pieceList, Nat.sub_zero]
    split_ifs with h₁ h₂ h₂
    · obtain ⟨h₂, h₃⟩ := h₂
      rw [embed_apply, List.length_nil, List.length_drop,
        show u.length - (u.length - k) = k by omega,
        show u.length - k = 2 by omega, h₂]
      simp [hs]
    · by_cases h₃ : u.length = k + 2
      · rw [embed_apply, if_neg]
        rintro ⟨-, he, -⟩
        rw [List.length_drop, show u.length - (u.length - k) = k by omega,
          show (s ++ [b]).length - k = 0 by simp [hs], List.drop_zero,
          show u.length - k = 2 by omega] at he
        exact h₂ ⟨he.symm, h₃⟩
      · rw [show capList (u.take (u.length - k)) = [] from ?_]
        · simp
        · refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
          have := (length_of_mem_pieceList (p := .cap ()) hx).1
          simp only [List.length_take, Piece.dom, List.length_cons, List.length_nil] at this
          omega
    · omega
    · simp
  rw [rotated, stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply, hcup]
  generalize hw : stateOp (model q).loc m (Finsupp.single [] 1) = w at hmid ⊢
  have hcl : ∀ a t : Label, t ≠ a.rev → capList [a, t] = [] := by decide +kernel
  have hone : ∀ a : Label,
      stateOp (model q).loc (layer (S := singleSignature) K [] (.cap ()) (strands k))
        (stateOp (model q).loc (whisk K (strands 1) (strands 1) m)
          (Finsupp.single [a, a.rev] 1)) (s ++ [b]) =
        if a.rev = b then B2.Mono.vec q (capList [a, b]) [] * w (b :: s) else 0 := fun a => by
    rw [hmid]
    clear hw hmid
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
      split_ifs <;> ring
    | single t c =>
      classical
      rw [← Finsupp.smul_single_one t c, map_smul, embed_single, map_smul, Finsupp.smul_apply,
        hcap, Finsupp.smul_apply, Finsupp.single_apply]
      rcases t with _ | ⟨t₀, t⟩
      · rw [if_neg (by simp)]
        simp
      · by_cases ha : a.rev = b
        · subst ha
          by_cases ht : t = s
          · subst ht
            by_cases h0 : t₀ = a.rev
            · subst h0
              simp [← hs, mul_comm]
            · simp [hcl a t₀ h0, h0]
          · simp [ht]
        · simp [ha]
  have hsum : ∀ l : List (B2.Mono × List Label), (∀ p ∈ l, ∃ a : Label, p.2 = [a, a.rev]) →
      stateOp (model q).loc (layer (S := singleSignature) K [] (.cap ()) (strands k))
        (stateOp (model q).loc (whisk K (strands 1) (strands 1) m) (B2.Mono.vec q l))
          (s ++ [b]) =
        ((l.filter fun p => p.2.drop 1 = [b]).map fun p =>
          B2.Mono.eval q p.1 * B2.Mono.vec q (capList [p.2.headI, b]) []).sum * w (b :: s) := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨n, u⟩ := p
      obtain ⟨a, rfl⟩ := hl _ List.mem_cons_self
      rw [B2.Mono.vec_cons, map_add, map_add, Finsupp.add_apply,
        ih fun p hp => hl p (List.mem_cons_of_mem _ hp), ← Finsupp.smul_single_one, map_smul,
        map_smul, Finsupp.smul_apply, hone]
      by_cases h : a.rev = b <;> simp [h, add_mul, mul_assoc]
  rw [hsum cupList (by decide)]
  congr 1
  have h2 := qInt_two_ne_zero q
  fin_cases b <;>
    simp [cupList, capList, turnWeight, B2.Mono.vec_singleton, B2.Mono.eval_mk, ← mul_assoc,
      h2, mul_comm] <;> field_simp

/-- A combination of terms. -/
theorem stateOp_terms (d : List (B2.Mono × List singleSignature.Layer)) (s : List Label) :
    stateOp (model q).loc ((d.map fun c => B2.Mono.eval q c.1 • layerProd K c.2).sum)
        (Finsupp.single s 1) =
      B2.Mono.vec q (d.flatMap fun c =>
        (evalWith pieceList c.2 s).map fun r => (c.1 * r.1, r.2)) := by
  induction d with
  | nil => simp
  | cons c d ih =>
    rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih, map_smul,
      LinearMap.smul_apply, stateOp_layerProd, List.flatMap_cons, B2.Mono.vec_append,
      B2.Mono.vec_map_mul q (qInt_two_ne_zero q)]

/-- A combination of terms that passes the test acts by zero. -/
theorem stateOp_eq_zero_of_terms {m : singleSignature.Diagram K}
    (d : List (B2.Mono × List singleSignature.Layer))
    (hm : m = (d.map fun c => B2.Mono.eval q c.1 • layerProd K c.2).sum)
    {x : List singleSignature.Colour}
    (h : ((allStates x.length).all fun s => vanishes
      (d.flatMap fun c => (evalWith pieceList c.2 s).map fun r => (c.1 * r.1, r.2))) = true)
    {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc m (Finsupp.single s 1) = 0 := by
  rw [hm, stateOp_terms]
  exact B2.Mono.vec_eq_zero q (qInt_two_ne_zero q)
    (List.all_eq_true.1 h s ((mem_states_iff q).1 hs ▸ mem_allStates s))

/-- A difference of two lists of layers that passes the test acts by zero. -/
theorem stateOp_eq_of_check {x : List singleSignature.Colour} (a b : List singleSignature.Layer)
    (h : ((allStates x.length).all fun s => vanishes
      ([((1 : B2.Mono), a), (⟨-1, 0, 0⟩, b)].flatMap fun c =>
        (evalWith pieceList c.2 s).map fun r => (c.1 * r.1, r.2))) = true)
    {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc (layerProd K a) (Finsupp.single s 1) =
      stateOp (model q).loc (layerProd K b) (Finsupp.single s 1) := by
  have := stateOp_eq_zero_of_terms q (m := layerProd K a - layerProd K b)
    [((1 : B2.Mono), a), (⟨-1, 0, 0⟩, b)] (by simp [B2.Mono.eval_mk, sub_eq_add_neg]) h hs
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this

/-- The two sides of a move of isotopy have the same operator. -/
theorem stateOp_isotopyMove {x y : List singleSignature.Colour} {a b : List singleSignature.Layer}
    (h : singleSignature.IsotopyMove x y a b) {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc (layerProd K a) (Finsupp.single s 1) =
      stateOp (model q).loc (layerProd K b) (Finsupp.single s 1) := by
  cases h with
  | exchange l p m p' r =>
    have h := (model q).stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := l ++ p.cod ++ m ++ p'.cod ++ r)
      (ρ := FreeAlgebra.ι K (l, p, m ++ p'.dom ++ r) * FreeAlgebra.ι K (l ++ p.cod ++ m, p', r) -
        FreeAlgebra.ι K (l ++ p.dom ++ m, p', r) * FreeAlgebra.ι K (l, p, m ++ p'.cod ++ r))
      ⟨l, p, m, p', r, by simp [isDiag_cons_iff, isDiag_nil_iff],
        by simp [isDiag_cons_iff, isDiag_nil_iff], rfl⟩ hs
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    simpa [layerProd] using h
  | zigzagLeft c => exact stateOp_eq_of_check q _ _ (by cases c; decide +kernel) hs
  | zigzagRight c => exact stateOp_eq_of_check q _ _ (by cases c; decide +kernel) hs
  | turn v c t hv =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hv.symm
    exact stateOp_eq_of_check q _ _ (by cases v; decide +kernel) hs

end

end Skein.G2
