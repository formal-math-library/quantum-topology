/-
Polygonal links as vertex lists and as configurations on an index type with a successor map.
-/
import Canon.Lemmas.PLAlexander.Move
import Canon.Lemmas.Reidemeister.CyclicPolygon

/-!
# Vertex lists and configurations

Two models of polygonal links are in use: the vertex lists of `PolyLink n`, in which vertices can
be inserted and deleted, and the configurations `v : ι → E` with a successor map on the index type
of `Canon.Lemmas.Reidemeister.Polygon`, in which the positions of the vertices vary in a normed
space.  This file translates between them.

* `PolyLink.ofVertices k v`: the polygonal link of shape `k` (component `i` has `k i` vertices)
  with vertex positions `v`; `PolyLink.shapeNext k` is the successor map of the shape.
* `PolyLink.embedded_ofVertices_iff`: the two notions of embeddedness agree.
* `PolyLink.isOpen_setOf_embedded_ofVertices`, `PolyLink.Embedded.exists_pos_forall_embedded`:
  embeddedness is an open condition on the positions of the vertices.
* `PolyLink.exists_slide_data_of_embedded`, `PolyLink.exists_slide_data`: a slide of a
  configuration, read on vertex lists.
* `PolyLink.ofConfig w`, `PolyLink.embedded_ofConfig_iff`: the polygonal link of a cyclically
  indexed configuration `Fin n × ZMod m → ℝ³` of inscribed polygons, and its embeddedness.
* `PolyLink.Embedded.of_isRotated`: embeddedness does not depend on the vertices at which the
  vertex lists start.
-/

open Set

namespace PolyLink

variable {n : ℕ}

/-! ### Rotations of vertex lists -/

/-- Rotating the vertex lists of the components does not change the set of edges. -/
theorem edges_eq_of_isRotated {P P' : PolyLink n} (h : ∀ i, (P i).IsRotated (P' i)) :
    P.edges = P'.edges := by
  ext e
  exact exists_congr fun i => mem_edgeList_of_isRotated (h i)

/-- Rotating the vertex lists of the components of an embedded polygonal link gives an embedded
polygonal link. -/
theorem Embedded.of_isRotated {P P' : PolyLink n} (hP : P.Embedded)
    (h : ∀ i, (P i).IsRotated (P' i)) : P'.Embedded where
  three_le i := by rw [← (h i).perm.length_eq]; exact hP.three_le i
  nodup i := (h i).nodup_iff.1 (hP.nodup i)
  disjoint i j hij v hv hv' :=
    hP.disjoint i j hij v ((h i).mem_iff.2 hv) ((h j).mem_iff.2 hv')
  inter := by
    rw [← edges_eq_of_isRotated h]
    exact hP.inter

/-! ### Polygonal links of a fixed shape -/

/-- The polygonal link of shape `k` with vertices `v`: its component `i` has the `k i` vertices
`v ⟨i, 0⟩, …, v ⟨i, k i - 1⟩`, in this order. -/
def ofVertices (k : Fin n → ℕ) (v : (Σ i, Fin (k i)) → R3) : PolyLink n :=
  fun i => List.ofFn fun j => v ⟨i, j⟩

/-- The successor of a vertex of a polygonal link of shape `k`: the next vertex on the same
component, the first vertex following the last one. -/
def shapeNext (k : Fin n → ℕ) (p : Σ i, Fin (k i)) : Σ i, Fin (k i) :=
  ⟨p.1, ⟨(p.2.val + 1) % k p.1, Nat.mod_lt _ p.2.pos⟩⟩

/-- The successor modulo `m` is injective on the residues `0, …, m - 1`. -/
theorem succ_mod_inj {m a b : ℕ} (ha : a < m) (hb : b < m) (h : (a + 1) % m = (b + 1) % m) :
    a = b := by
  rcases Nat.lt_or_ge (a + 1) m with h1 | h1 <;> rcases Nat.lt_or_ge (b + 1) m with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    omega
  · have h3 : b + 1 = m := by omega
    rw [Nat.mod_eq_of_lt h1, h3, Nat.mod_self] at h
    omega
  · have h3 : a + 1 = m := by omega
    rw [Nat.mod_eq_of_lt h2, h3, Nat.mod_self] at h
    omega
  · omega

/-- The successor map of a shape is injective. -/
theorem shapeNext_injective (k : Fin n → ℕ) : Function.Injective (shapeNext k) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  have h1 : (a.val + 1) % k i = (b.val + 1) % k i := by
    have h2 := eq_of_heq (Sigma.ext_iff.1 h).2
    exact congrArg Fin.val h2
  have h3 : a = b := Fin.ext (succ_mod_inj a.isLt b.isLt h1)
  rw [h3]

/-- The edges of the closed polygon with vertices `f 0, …, f (m - 1)`. -/
theorem edgeList_ofFn {m : ℕ} (f : Fin m → R3) :
    edgeList (List.ofFn f) =
      List.ofFn fun j : Fin m => (f j, f ⟨(j.val + 1) % m, Nat.mod_lt _ j.pos⟩) := by
  apply List.ext_getElem
  · simp [edgeList]
  · intro j h1 h2
    simp [edgeList, List.getElem_rotate]

/-- The edges of a polygonal link of shape `k` run from each vertex to its successor. -/
theorem mem_edges_ofVertices {k : Fin n → ℕ} {v : (Σ i, Fin (k i)) → R3} {e : R3 × R3} :
    e ∈ (ofVertices k v).edges ↔ ∃ p, e = (v p, v (shapeNext k p)) := by
  constructor
  · rintro ⟨i, hi⟩
    rw [ofVertices, edgeList_ofFn, List.mem_ofFn] at hi
    obtain ⟨j, rfl⟩ := hi
    exact ⟨⟨i, j⟩, rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    refine ⟨i, ?_⟩
    rw [ofVertices, edgeList_ofFn, List.mem_ofFn]
    exact ⟨j, rfl⟩

/-- In an embedded configuration the vertices are pairwise distinct. -/
theorem _root_.Reidemeister.IsEmbedded.injective {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {next : ι → ι} {v : ι → E} (h : Reidemeister.IsEmbedded next v) :
    Function.Injective v := by
  intro a b hab
  refine (h a b 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, zero_lt_one⟩ ?_).1
  rw [Reidemeister.edgePoint_zero, Reidemeister.edgePoint_zero, hab]

/-- In an embedded configuration two closed edges with different starting points meet at most in
a common end point. -/
theorem _root_.Reidemeister.IsEmbedded.eq_of_mem_segment {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {next : ι → ι} (hnext : Function.Injective next) {v : ι → E}
    (h : Reidemeister.IsEmbedded next v) {a b : ι} (hab : a ≠ b) {x : E}
    (hxa : x ∈ segment ℝ (v a) (v (next a))) (hxb : x ∈ segment ℝ (v b) (v (next b))) :
    (x = v a ∨ x = v (next a)) ∧ (x = v b ∨ x = v (next b)) := by
  obtain ⟨s, hs, rfl⟩ := Reidemeister.exists_edgePoint_of_mem_segment next v a hxa
  obtain ⟨t, ht, hst⟩ := Reidemeister.exists_edgePoint_of_mem_segment next v b hxb
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  rcases eq_or_lt_of_le hs.2 with hs1 | hs1 <;> rcases eq_or_lt_of_le ht.2 with ht1 | ht1
  · subst hs1 ht1
    rw [Reidemeister.edgePoint_one, Reidemeister.edgePoint_one] at hst
    exact absurd (hnext (h.injective hst)).symm hab
  · subst hs1
    rw [Reidemeister.edgePoint_one] at hst ⊢
    have h1 := h b (next a) t ⟨ht.1, ht1⟩ 0 h0 (by rw [hst, Reidemeister.edgePoint_zero])
    refine ⟨Or.inr rfl, Or.inl ?_⟩
    rw [← h1.1]
  · subst ht1
    rw [Reidemeister.edgePoint_one] at hst
    have h1 := h a (next b) s ⟨hs.1, hs1⟩ 0 h0 (by rw [← hst, Reidemeister.edgePoint_zero])
    rw [h1.2, Reidemeister.edgePoint_zero]
    refine ⟨Or.inl rfl, Or.inr ?_⟩
    rw [h1.1]
  · exact absurd (h b a t ⟨ht.1, ht1⟩ s ⟨hs.1, hs1⟩ hst).1.symm hab

/-- If two consecutive edges `A B` and `B C` fold back onto each other, they share a point other
than `A` and `B`. -/
theorem exists_mem_segment_of_fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C : E} (hAB : A ≠ B) (hBC : B ≠ C)
    (hfold : ‖C - B‖ • (A - B) = ‖A - B‖ • (C - B)) :
    ∃ x, x ∈ segment ℝ A B ∧ x ∈ segment ℝ B C ∧ x ≠ A ∧ x ≠ B := by
  have hnAB : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB)
  have hnCB : 0 < ‖C - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hBC.symm)
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ A - B = r • (C - B) := by
    refine ⟨‖A - B‖ / ‖C - B‖, by positivity, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← hfold, smul_smul, inv_mul_cancel₀ hnCB.ne', one_smul]
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * r ≤ 1 / 2 := by
    refine ⟨min (1 / 2) (1 / (2 * r)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have h3 : min (1 / 2) (1 / (2 * r)) ≤ 1 / (2 * r) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hne : A - B ≠ 0 := sub_ne_zero.2 hAB
  refine ⟨B + t • (A - B), ⟨t, 1 - t, ht0.le, by linarith, by ring, by module⟩,
    ⟨1 - t * r, t * r, by linarith, by positivity, by ring, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [hr, smul_smul]
    module
  · have h6 : (1 - t) • (A - B) = 0 := by
      have : (1 - t) • (A - B) = A - (B + t • (A - B)) := by module
      rw [this, h, sub_self]
    exact smul_ne_zero (by linarith) hne h6
  · have h6 : t • (A - B) = 0 := by
      have : t • (A - B) = B + t • (A - B) - B := by module
      rw [this, h, sub_self]
    exact smul_ne_zero ht0.ne' hne h6

/-- **Vertex lists and configurations.**  A polygonal link of shape `k` is embedded if and only
if every component has at least three vertices and its vertices form an embedded configuration
for the successor map of the shape. -/
theorem embedded_ofVertices_iff {k : Fin n → ℕ} {v : (Σ i, Fin (k i)) → R3} :
    (ofVertices k v).Embedded ↔
      (∀ i, 3 ≤ k i) ∧ Reidemeister.IsEmbedded (shapeNext k) v := by
  constructor
  · intro hP
    have hk : ∀ i, 3 ≤ k i := fun i => by simpa [ofVertices] using hP.three_le i
    have hinj : Function.Injective v := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hab
      by_cases hij : i = j
      · subst hij
        have h1 := List.nodup_ofFn.1 (hP.nodup i)
        rw [h1 hab]
      · exact absurd (List.mem_ofFn.2 ⟨b, hab.symm⟩ : v ⟨i, a⟩ ∈ ofVertices k v j)
          (hP.disjoint i j hij _ (List.mem_ofFn.2 ⟨a, rfl⟩))
    have hedge : ∀ p, (v p, v (shapeNext k p)) ∈ (ofVertices k v).edges := fun p =>
      mem_edges_ofVertices.2 ⟨p, rfl⟩
    refine ⟨hk, (Reidemeister.isEmbedded_iff (shapeNext_injective k) v).2 ⟨fun a => ?_, ?_, ?_⟩⟩
    · exact hP.fst_ne_snd (hedge a)
    · intro a b hab hnab hnba
      rw [Set.disjoint_left]
      intro x hxa hxb
      have hne : (v a, v (shapeNext k a)) ≠ (v b, v (shapeNext k b)) := fun h =>
        hab (hinj (Prod.mk.inj h).1)
      obtain ⟨h1, h2⟩ := hP.inter _ (hedge a) _ (hedge b) hne x hxa hxb
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact hab (hinj h2)
      · exact hnba (hinj h2).symm
      · exact hnab (hinj h2)
      · exact hab (shapeNext_injective k (hinj h2))
    · intro a hfold
      have hAB := hP.fst_ne_snd (hedge a)
      have hBC := hP.fst_ne_snd (hedge (shapeNext k a))
      obtain ⟨x, hxa, hxb, hxA, hxB⟩ := exists_mem_segment_of_fold hAB hBC hfold
      have hne : (v a, v (shapeNext k a)) ≠
          (v (shapeNext k a), v (shapeNext k (shapeNext k a))) := fun h => hAB (Prod.mk.inj h).1
      obtain ⟨h1, -⟩ := hP.inter _ (hedge a) _ (hedge (shapeNext k a)) hne x hxa hxb
      rcases h1 with h1 | h1
      · exact hxA h1
      · exact hxB h1
  · rintro ⟨hk, hv⟩
    refine ⟨fun i => by simpa [ofVertices] using hk i, fun i => ?_, fun i j hij x hx hx' => ?_,
      ?_⟩
    · exact List.nodup_ofFn.2 fun a b hab => by
        simpa using hv.injective hab
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨b, hb⟩ := List.mem_ofFn.1 hx'
      exact hij (congrArg Sigma.fst (hv.injective hb)).symm
    · intro e he e' he' hne x hx hx'
      obtain ⟨a, rfl⟩ := mem_edges_ofVertices.1 he
      obtain ⟨b, rfl⟩ := mem_edges_ofVertices.1 he'
      have hab : a ≠ b := fun h => hne (by rw [h])
      exact hv.eq_of_mem_segment (shapeNext_injective k) hab hx hx'

/-- Embedded polygonal links of a fixed shape form an open set of vertex positions. -/
theorem isOpen_setOf_embedded_ofVertices (k : Fin n → ℕ) :
    IsOpen {v : (Σ i, Fin (k i)) → R3 | (ofVertices k v).Embedded} := by
  by_cases hk : ∀ i, 3 ≤ k i
  · have h : {v : (Σ i, Fin (k i)) → R3 | (ofVertices k v).Embedded} =
        {v | Reidemeister.IsEmbedded (shapeNext k) v} := by
      ext v
      simp [embedded_ofVertices_iff, hk]
    rw [h]
    exact Reidemeister.isOpen_setOf_isEmbedded (shapeNext_injective k)
  · have h : {v : (Σ i, Fin (k i)) → R3 | (ofVertices k v).Embedded} = ∅ := by
      ext v
      simp [embedded_ofVertices_iff, hk]
    rw [h]
    exact isOpen_empty

/-- The vertices of a polygonal link, indexed by its shape. -/
def vertex (P : PolyLink n) (p : Σ i, Fin (P i).length) : R3 := (P p.1).get p.2

/-- A polygonal link is the polygonal link of its shape and its vertices. -/
theorem ofVertices_vertex (P : PolyLink n) : ofVertices (fun i => (P i).length) P.vertex = P := by
  funext i
  exact List.ofFn_get (P i)

/-- **Embeddedness is an open condition.**  Around an embedded polygonal link there is a margin
`ε > 0` such that every polygonal link with the same numbers of vertices whose vertices lie
within `ε` of the corresponding vertices of the given one is embedded. -/
theorem Embedded.exists_pos_forall_embedded {P : PolyLink n} (hP : P.Embedded) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P' : PolyLink n, (∀ i, (P' i).length = (P i).length) →
      (∀ (i : Fin n) (j : ℕ) (h : j < (P i).length) (h' : j < (P' i).length),
        dist ((P' i)[j]) ((P i)[j]) < ε) → P'.Embedded := by
  have hmem : P.vertex ∈ {v : (Σ i, Fin (P i).length) → R3 |
      (ofVertices (fun i => (P i).length) v).Embedded} := by
    show (ofVertices (fun i => (P i).length) P.vertex).Embedded
    rwa [ofVertices_vertex]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_setOf_embedded_ofVertices fun i => (P i).length) _ hmem
  refine ⟨ε, hε, fun P' hlen hdist => ?_⟩
  set v' : (Σ i, Fin (P i).length) → R3 := fun p =>
    (P' p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt) with hv'
  have h1 : ofVertices (fun i => (P i).length) v' = P' := by
    funext i
    apply List.ext_getElem
    · simp [ofVertices, hlen]
    · intro j h1 h2
      simp [ofVertices, hv']
  have h2 : v' ∈ Metric.ball P.vertex ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    rintro ⟨i, j⟩
    exact hdist i j.val j.isLt (by rw [hlen]; exact j.isLt)
  have h3 : (ofVertices (fun i => (P i).length) v').Embedded := hball h2
  rwa [h1] at h3

/-! ### Slides -/

/-- Replacing one entry of a list of length at least three: up to a rotation that does not depend
on the new entry, the list is `A :: q :: B :: l` with the new entry `q` in the second place. -/
theorem exists_isRotated_set {α : Type*} (L : List α) (hL : 3 ≤ L.length) {j : ℕ}
    (hj : j < L.length) :
    ∃ (A B : α) (l : List α), ∀ q, (L.set j q).IsRotated (A :: q :: B :: l) := by
  set M := L.drop (j + 1) ++ L.take j with hM
  have hlen : M.length = L.length - 1 := by
    simp only [hM, List.length_append, List.length_drop, List.length_take]
    omega
  have hne : M ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hM' : M = M.dropLast ++ [M.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlen' : M.dropLast.length = L.length - 2 := by
    rw [List.length_dropLast, hlen]
    omega
  match hd : M.dropLast, hlen' with
  | [], h => simp at h; omega
  | B :: l, _ =>
    refine ⟨M.getLast hne, B, l, fun q => ?_⟩
    have h1 : L.set j q = L.take j ++ q :: L.drop (j + 1) :=
      List.set_eq_take_append_cons_drop.trans (by simp [hj])
    rw [h1]
    have h2 : (L.take j ++ q :: L.drop (j + 1)).IsRotated (q :: L.drop (j + 1) ++ L.take j) :=
      List.isRotated_append
    have h3 : q :: L.drop (j + 1) ++ L.take j = (q :: B :: l) ++ [M.getLast hne] := by
      have h4 : M = (B :: l) ++ [M.getLast hne] := by rw [← hd]; exact hM'
      rw [List.cons_append, ← hM, List.cons_append, ← h4]
    rw [h3] at h2
    exact h2.trans List.isRotated_append

/-- Moving one vertex of a polygonal link of shape `k` replaces one entry of one vertex list. -/
theorem ofVertices_update {k : Fin n → ℕ} (v : (Σ i, Fin (k i)) → R3) (i : Fin n) (j : Fin (k i))
    (q : R3) :
    ofVertices k (Function.update v ⟨i, j⟩ q) =
      Function.update (ofVertices k v) i ((ofVertices k v i).set j q) := by
  funext i'
  by_cases h : i' = i
  · subst h
    rw [Function.update_self]
    apply List.ext_getElem
    · simp [ofVertices]
    · intro t h1 h2
      have ht : t < k i' := by simpa [ofVertices] using h1
      simp only [ofVertices, List.getElem_ofFn, List.getElem_set]
      by_cases htj : (j : ℕ) = t
      · have h3 : (⟨i', ⟨t, ht⟩⟩ : Σ i, Fin (k i)) = ⟨i', j⟩ := by
          congr 1
          exact Fin.ext htj.symm
        rw [if_pos htj, h3, Function.update_self]
      · rw [if_neg htj, Function.update_of_ne]
        intro heq
        have h3 : (⟨t, ht⟩ : Fin (k i')) = j := eq_of_heq (Sigma.ext_iff.1 heq).2
        exact htj (congrArg Fin.val h3).symm
  · rw [Function.update_of_ne h]
    simp only [ofVertices]
    congr 1
    funext t
    rw [Function.update_of_ne]
    intro heq
    exact h (congrArg Sigma.fst heq)

/-- **Moving one vertex, in terms of vertex lists.**  Let `a` be a vertex of an embedded
configuration `v` of shape `k`.  After a rotation, the vertex list of its component is
`A :: v a :: B :: l`, where `A` is the vertex before `a` and `B` the vertex after `a`, and for
every point `q` the configuration with `a` moved to `q` has, after a rotation, the vertex list
`A :: q :: B :: l` there. -/
theorem exists_isRotated_update {k : Fin n → ℕ} {v : (Σ i, Fin (k i)) → R3}
    (hv : (ofVertices k v).Embedded) (a : Σ i, Fin (k i)) :
    ∃ (A B : R3) (l : List R3), (∃ c, shapeNext k c = a ∧ A = v c) ∧ B = v (shapeNext k a) ∧
      ∀ q, (ofVertices k (Function.update v a q) a.1).IsRotated (A :: q :: B :: l) := by
  obtain ⟨i, j⟩ := a
  have hinj : Function.Injective v := (embedded_ofVertices_iff.1 hv).2.injective
  have hL : 3 ≤ (ofVertices k v i).length := hv.three_le i
  have hj : (j : ℕ) < (ofVertices k v i).length := by simp [ofVertices]
  obtain ⟨A, B, l, hrot⟩ := exists_isRotated_set (ofVertices k v i) hL hj
  have hrot' : ∀ q, (ofVertices k (Function.update v ⟨i, j⟩ q) i).IsRotated (A :: q :: B :: l) := by
    intro q
    rw [ofVertices_update, Function.update_self]
    exact hrot q
  have h0 : (ofVertices k v i).IsRotated (A :: v ⟨i, j⟩ :: B :: l) := by
    have h1 := hrot' (v ⟨i, j⟩)
    rwa [Function.update_eq_self] at h1
  have hedges : (A, v ⟨i, j⟩) ∈ (ofVertices k v).edges ∧
      (v ⟨i, j⟩, B) ∈ (ofVertices k v).edges := by
    constructor
    · exact ⟨i, (mem_edgeList_of_isRotated h0).2 (by simp [edgeList_cons_cons_cons])⟩
    · exact ⟨i, (mem_edgeList_of_isRotated h0).2 (by simp [edgeList_cons_cons_cons])⟩
  obtain ⟨c, hc⟩ := mem_edges_ofVertices.1 hedges.1
  obtain ⟨c', hc'⟩ := mem_edges_ofVertices.1 hedges.2
  obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
  obtain ⟨hc1', hc2'⟩ := Prod.mk.inj hc'
  have hca : shapeNext k c = ⟨i, j⟩ := (hinj hc2).symm
  have hca' : c' = ⟨i, j⟩ := (hinj hc1').symm
  exact ⟨A, B, l, ⟨c, hca, hc1⟩, by rw [hc2', hca'], hrot'⟩

/-- **A slide of one vertex in terms of vertex lists.**  If the vertex `a` of a configuration
`v` of shape `k` moves along the straight segment to `p` through embedded configurations, then,
after a rotation of the vertex list of its component, the link is `A :: v a :: B :: l` there,
with `A` the vertex before `a` and `B` the vertex after `a`, the moved link is
`A :: p :: B :: l`, and all the links `A :: W :: B :: l` with `W` between `v a` and `p` are
embedded. -/
theorem exists_slide_data_of_embedded {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    {v : (Σ i, Fin (k i)) → R3} {a : Σ i, Fin (k i)} {p : R3}
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1,
      Reidemeister.IsEmbedded (shapeNext k) (Function.update v a ((1 - τ) • v a + τ • p))) :
    ∃ (A B : R3) (l : List R3), (∃ c, shapeNext k c = a ∧ A = v c) ∧ B = v (shapeNext k a) ∧
      (ofVertices k v a.1).IsRotated (A :: v a :: B :: l) ∧
      (ofVertices k (Function.update v a p) a.1).IsRotated (A :: p :: B :: l) ∧
      (∀ i', i' ≠ a.1 → ofVertices k (Function.update v a p) i' = ofVertices k v i') ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        Embedded (Function.update (ofVertices k v) a.1
          (A :: AffineMap.lineMap (v a) p τ :: B :: l)) := by
  have hv : (ofVertices k v).Embedded := by
    have h0 := hp 0 (left_mem_Icc.2 zero_le_one)
    simp only [sub_zero, one_smul, zero_smul, add_zero, Function.update_eq_self] at h0
    exact embedded_ofVertices_iff.2 ⟨hk, h0⟩
  obtain ⟨A, B, l, hA, hB, hrot⟩ := exists_isRotated_update hv a
  refine ⟨A, B, l, hA, hB, ?_, hrot p, fun i' hi' => ?_, fun τ hτ => ?_⟩
  · have h1 := hrot (v a)
    rwa [Function.update_eq_self] at h1
  · obtain ⟨i, j⟩ := a
    rw [ofVertices_update, Function.update_of_ne hi']
  · have h1 := embedded_ofVertices_iff.2 ⟨hk, hp τ hτ⟩
    refine h1.of_isRotated fun i' => ?_
    by_cases hi' : i' = a.1
    · subst hi'
      rw [Function.update_self, AffineMap.lineMap_apply_module]
      exact hrot _
    · obtain ⟨i, j⟩ := a
      rw [Function.update_of_ne hi', ofVertices_update, Function.update_of_ne hi']

/-- **A slide of a configuration in terms of vertex lists.**  If one vertex of a polygonal link
of shape `k` moves along a straight segment through embedded configurations, then, after a
rotation of the vertex list of its component, the link is `A :: V :: B :: l` there, the moved
link is `A :: V' :: B :: l`, and all the links `A :: W :: B :: l` with `W` between `V` and `V'`
are embedded. -/
theorem exists_slide_data {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) {v w : (Σ i, Fin (k i)) → R3}
    (h : Reidemeister.Slide (shapeNext k) v w) :
    ∃ (i : Fin n) (A V V' B : R3) (l : List R3),
      (ofVertices k v i).IsRotated (A :: V :: B :: l) ∧
      (ofVertices k w i).IsRotated (A :: V' :: B :: l) ∧
      (∀ i', i' ≠ i → ofVertices k w i' = ofVertices k v i') ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        Embedded (Function.update (ofVertices k v) i
          (A :: AffineMap.lineMap V V' τ :: B :: l)) := by
  obtain ⟨a, p, rfl, hp⟩ := h
  obtain ⟨A, B, l, -, -, h1, h2, h3, h4⟩ := exists_slide_data_of_embedded hk hp
  exact ⟨a.1, A, v a, p, B, l, h1, h2, h3, h4⟩

/-! ### Cyclically indexed configurations -/

section Transport

variable {ι ι' E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embeddedness of a configuration does not depend on the names of the vertices. -/
theorem _root_.Reidemeister.isEmbedded_comp_equiv {next : ι → ι} {next' : ι' → ι'} (e : ι' ≃ ι)
    (he : ∀ a, e (next' a) = next (e a)) (v : ι → E) :
    Reidemeister.IsEmbedded next' (v ∘ e) ↔ Reidemeister.IsEmbedded next v := by
  have hpt : ∀ a s, Reidemeister.edgePoint next' (v ∘ e) a s =
      Reidemeister.edgePoint next v (e a) s := by
    intro a s
    simp [Reidemeister.edgePoint, he]
  constructor
  · intro h a b s hs t ht hst
    have h1 := h (e.symm a) (e.symm b) s hs t ht (by rw [hpt, hpt]; simpa using hst)
    exact ⟨by simpa using congrArg e h1.1, h1.2⟩
  · intro h a b s hs t ht hst
    rw [hpt, hpt] at hst
    have h1 := h _ _ s hs t ht hst
    exact ⟨e.injective h1.1, h1.2⟩

/-- A slide of a configuration is a slide of the configuration with its vertices renamed. -/
theorem _root_.Reidemeister.Slide.comp_equiv [DecidableEq ι] [DecidableEq ι'] {next : ι → ι}
    {next' : ι' → ι'} (e : ι' ≃ ι) (he : ∀ a, e (next' a) = next (e a)) {v w : ι → E}
    (h : Reidemeister.Slide next v w) : Reidemeister.Slide next' (v ∘ e) (w ∘ e) := by
  obtain ⟨a, p, rfl, hp⟩ := h
  refine ⟨e.symm a, p, Function.update_comp_equiv v e a p, fun τ hτ => ?_⟩
  have h1 := (Reidemeister.isEmbedded_comp_equiv e he _).2 (hp τ hτ)
  rw [Function.update_comp_equiv] at h1
  simpa using h1

end Transport

/-- The names of the vertices of `n` closed polygons with `m` vertices each: the shape with all
components of length `m`, and the cyclic indexing by residues modulo `m`. -/
def configEquiv (n m : ℕ) [NeZero m] : (Σ _ : Fin n, Fin m) ≃ Fin n × ZMod m where
  toFun p := (p.1, (p.2.val : ZMod m))
  invFun q := ⟨q.1, ⟨q.2.val, ZMod.val_lt q.2⟩⟩
  left_inv p := by
    obtain ⟨i, j⟩ := p
    simp [ZMod.val_cast_of_lt j.isLt]
  right_inv q := by
    obtain ⟨i, z⟩ := q
    simp

/-- The renaming of the vertices carries the successor map of the constant shape to the cyclic
successor map. -/
theorem configEquiv_shapeNext (n m : ℕ) [NeZero m] (p : Σ _ : Fin n, Fin m) :
    configEquiv n m (shapeNext (fun _ => m) p) =
      Reidemeister.cyclicNext (Fin n) m (configEquiv n m p) := by
  obtain ⟨i, j⟩ := p
  simp [configEquiv, shapeNext, Reidemeister.cyclicNext]

/-- The polygonal link of a cyclically indexed configuration of `n` closed polygons with `m`
vertices each: the component `i` has the vertices `w (i, 0), …, w (i, m - 1)`, in this order. -/
def ofConfig {m : ℕ} (w : Fin n × ZMod m → R3) : PolyLink n :=
  ofVertices (fun _ => m) fun p => w (p.1, (p.2.val : ZMod m))

/-- A cyclically indexed configuration with at least three vertices on each polygon is embedded
if and only if its polygonal link is embedded. -/
theorem embedded_ofConfig_iff {m : ℕ} (hm : 3 ≤ m) (w : Fin n × ZMod m → R3) :
    (ofConfig w).Embedded ↔ Reidemeister.IsEmbedded (Reidemeister.cyclicNext (Fin n) m) w := by
  have : NeZero m := ⟨by omega⟩
  rw [ofConfig, embedded_ofVertices_iff,
    ← Reidemeister.isEmbedded_comp_equiv (configEquiv n m) (configEquiv_shapeNext n m) w]
  exact ⟨fun h => h.2, fun h => ⟨fun _ => hm, h⟩⟩

end PolyLink
