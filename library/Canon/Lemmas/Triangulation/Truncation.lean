/-
A finite complex cut off along some of its vertices.
-/
import Canon.Lemmas.Triangulation.EdgeSubdivision

/-!
# Truncating a finite complex

Give each point the weight that it has on a set `B` of vertices.  When the edges that leave `B`
are split at the weight `r`, the points of weight at most `r` are the simplices without a vertex
in `B`, so they are realised by a complex, the truncation.  Its vertices are the other vertices
and one point on each edge that leaves `B`.  An edge of the old complex meets it in edges, and if
edges leaving `B` are sides of triangles and there is nothing of higher dimension, the level `r`
is a union of edges.

## Main definitions and results

* `AbstractSimplicialComplex.weightOn`, `AbstractSimplicialComplex.crossPoint`.
* `AbstractSimplicialComplex.Truncation`, `AbstractSimplicialComplex.nonempty_truncation`.
* `AbstractSimplicialComplex.Truncation.image_levelEdges`: the level.
* `AbstractSimplicialComplex.Truncation.image_edgesWithin`: the old edges below the level.
-/

open Set Finset Topology

noncomputable section

namespace AbstractSimplicialComplex

variable {ι : Type} [DecidableEq ι]

/-- The weight on a set of vertices. -/
def weightOn (B : Finset ι) (y : ι → ℝ) : ℝ := ∑ i ∈ B, y i

/-- The point with the weight `r` at the first end of an edge. -/
def crossPoint (r : ℝ) (e : ι × ι) : ι → ℝ :=
  r • Pi.single e.1 (1 : ℝ) + (1 - r) • Pi.single e.2 1

theorem crossPoint_apply (r : ℝ) (e : ι × ι) (i : ι) :
    crossPoint r e i = (if i = e.1 then r else 0) + if i = e.2 then 1 - r else 0 := by
  simp [crossPoint, Pi.single_apply]

theorem weightOn_single (B : Finset ι) (i : ι) :
    weightOn B (Pi.single i 1) = if i ∈ B then 1 else 0 := by
  simp [weightOn, Pi.single_apply]

theorem weightOn_crossPoint {B : Finset ι} (r : ℝ) {e : ι × ι} (h₁ : e.1 ∈ B) (h₂ : e.2 ∉ B) :
    weightOn B (crossPoint r e) = r := by
  simp [weightOn, crossPoint_apply, Finset.sum_add_distrib, h₁, h₂]

variable [Fintype ι] (K : AbstractSimplicialComplex ι) (B : Finset ι) (r : ℝ)

/-- An edge that leaves the set. -/
def IsCrossing (e : ι × ι) : Prop := e.1 ∈ B ∧ e.2 ∉ B ∧ ({e.1, e.2} : Finset ι) ∈ K.faces

/-- A complex on the points of weight at most `r`, with its vertices at the vertices off `B` and
at the points of weight `r` on the edges that leave `B`, and straight on each simplex. -/
structure Truncation where
  /-- The vertices. -/
  Vertex : Type
  /-- There are finitely many. -/
  fintype : Fintype Vertex
  /-- Equality of vertices is decidable. -/
  decEq : DecidableEq Vertex
  /-- The complex. -/
  complex : AbstractSimplicialComplex Vertex
  /-- Its map into the old one. -/
  map : complex.stdRealization → K.stdRealization
  /-- It is continuous. -/
  continuous : Continuous map
  /-- It is one to one. -/
  injective : Function.Injective map
  /-- It is onto the points of weight at most `r`. -/
  range_eq : range map = {y : K.stdRealization | weightOn B (y : ι → ℝ) ≤ r}
  /-- It is straight. -/
  map_eq : ∀ (y : complex.stdRealization) (i : ι), (map y : ι → ℝ) i =
    ∑ k, (y : Vertex → ℝ) k * (map (complex.vertex k) : ι → ℝ) i
  /-- A vertex is an old one off `B` or a crossing. -/
  vertex_cases : ∀ k, (∃ i ∉ B, map (complex.vertex k) = K.vertex i) ∨
    ∃ e, K.IsCrossing B e ∧ (map (complex.vertex k) : ι → ℝ) = crossPoint r e
  /-- Each vertex off `B` is one. -/
  exists_vertex : ∀ i ∉ B, ∃ k, map (complex.vertex k) = K.vertex i
  /-- Each crossing is one. -/
  exists_crossing : ∀ e, K.IsCrossing B e →
    ∃ k, (map (complex.vertex k) : ι → ℝ) = crossPoint r e

variable {K B r}

/-- The coordinates of the point of a straight map are those of its vertices, and vanish where
the vertices with weight have none. -/
theorem eq_zero_of_sum_eq_zero {κ : Type} [Fintype κ] {y : κ → ℝ} {v : κ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hv : ∀ k, 0 ≤ v k) (h : ∑ k, y k * v k = 0) {k : κ} (hk : y k ≠ 0) : v k = 0 :=
  (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hy j) (hv j)).1 h k
    (Finset.mem_univ k))).resolve_left hk

omit [Fintype ι] in
/-- Two crossings whose points have one support are equal. -/
theorem eq_of_crossPoint_support (hr : 0 < r) (hr' : r < 1) {e e' : ι × ι}
    (he : K.IsCrossing B e) (he' : K.IsCrossing B e')
    (h : ∀ i, crossPoint r e i ≠ 0 → i = e'.1 ∨ i = e'.2) : e = e' := by
  have hne : e.1 ≠ e.2 := fun hh => he.2.1 (hh ▸ he.1)
  refine Prod.ext ((h e.1 ?_).resolve_right fun hh => he'.2.1 (hh ▸ he.1))
    ((h e.2 ?_).resolve_left fun hh => he.2.1 (hh ▸ he'.1))
  · rw [crossPoint_apply, if_pos rfl, if_neg hne, add_zero]; exact hr.ne'
  · rw [crossPoint_apply, if_pos rfl, if_neg hne.symm, zero_add]; linarith

variable (K) in
/-- The complex with some of the crossing edges split at the weight `r`. -/
theorem exists_split (hr : 0 < r) (hr' : r < 1) {E : Set (ι × ι)} (hE : ∀ e ∈ E, K.IsCrossing B e) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (L : AbstractSimplicialComplex κ)
      (g : L.stdRealization ≃ₜ K.stdRealization),
      (∀ y i, (g y : ι → ℝ) i = ∑ k, (y : κ → ℝ) k * (g (L.vertex k) : ι → ℝ) i) ∧
      (∀ k, (∃ i, g (L.vertex k) = K.vertex i) ∨
        ∃ e ∈ E, (g (L.vertex k) : ι → ℝ) = crossPoint r e) ∧
      (∀ i, ∃ k, g (L.vertex k) = K.vertex i) ∧
      (∀ e ∈ E, ∃ k, (g (L.vertex k) : ι → ℝ) = crossPoint r e) ∧
      ∀ s ∈ L.faces, ∀ k ∈ s, ∀ k' ∈ s, ∀ e ∈ E,
        g (L.vertex k) = K.vertex e.1 → g (L.vertex k') ≠ K.vertex e.2 := by
  classical
  induction E, toFinite E using Set.Finite.induction_on with
  | empty =>
    refine ⟨ι, inferInstance, inferInstance, K, Homeomorph.refl _, fun y i => ?_,
      fun k => .inl ⟨k, rfl⟩, fun i => ⟨i, rfl⟩, fun e he => he.elim,
      fun _ _ _ _ _ _ e he => he.elim⟩
    simp [coe_vertex, Pi.single_apply]
  | @insert e E heE _ ih =>
    obtain ⟨κ, _, _, L, g, haff, hcase, hold, hnew, hsplit⟩ :=
      ih fun e' he' => hE e' (Set.mem_insert_of_mem _ he')
    have he := hE e (Set.mem_insert _ _)
    have hne : e.1 ≠ e.2 := fun hh => he.2.1 (hh ▸ he.1)
    obtain ⟨a, ha⟩ := hold e.1
    obtain ⟨b, hb⟩ := hold e.2
    have hab : a ≠ b := fun hh => hne (by
      have := congrArg (fun z : K.stdRealization => (z : ι → ℝ) e.1) (ha.symm.trans (hh ▸ hb))
      by_contra h'
      simp [coe_vertex, h'] at this)
    have hinj : ∀ {k i}, g (L.vertex k) = K.vertex i → ∀ {k'}, g (L.vertex k') = K.vertex i →
        k' = k := fun {k i} hk {k'} hk' => by
      have := congrArg (fun z : L.stdRealization => (z : κ → ℝ) k)
        (g.injective (hk'.trans hk.symm))
      by_contra h'
      simp [coe_vertex, Ne.symm h'] at this
    have hmem : crossPoint r e ∈ closedFace ({e.1, e.2} : Finset ι) := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · rw [crossPoint_apply]; split_ifs <;> linarith
      · simp [crossPoint_apply, Finset.sum_add_distrib]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [crossPoint_apply, if_neg hi.1, if_neg hi.2, add_zero]
    set z : K.stdRealization := ⟨_, closedFace_subset_realization K he.2.2 hmem⟩
    set x := g.symm z
    have hgx : g x = z := g.apply_symm_apply z
    have hy := L.realization_subset_stdSimplex x.2
    have hsupp : ∀ k, (x : κ → ℝ) k ≠ 0 → k = a ∨ k = b := by
      intro k hk
      have h0 : ∀ i, i ≠ e.1 → i ≠ e.2 → (g (L.vertex k) : ι → ℝ) i = 0 := fun i h₁ h₂ =>
        eq_zero_of_sum_eq_zero hy.1 (fun j => (K.realization_subset_stdSimplex (g _).2).1 i)
          ((haff x i).symm.trans (by rw [hgx]; exact hmem.2 i (by simp [h₁, h₂]))) hk
      rcases hcase k with ⟨i, hi⟩ | ⟨e', he', hi⟩
      · by_cases h₁ : i = e.1
        · exact .inl (hinj ha (h₁ ▸ hi))
        refine .inr (hinj hb ?_)
        rw [hi]
        by_contra h₂
        have := h0 i h₁ fun h => h₂ (congrArg K.vertex h)
        simp [hi, coe_vertex] at this
      · refine absurd ?_ heE
        rwa [← eq_of_crossPoint_support hr hr' (hE e' (Set.mem_insert_of_mem _ he')) he fun i hi' =>
          by_contra fun h => hi' (hi ▸ h0 i (fun h' => h (.inl h')) fun h' => h (.inr h'))]
    have hxmem : (x : κ → ℝ) ∈ closedFace ({a, b} : Finset κ) := ⟨hy, fun k hk => by_contra
      fun h => hk (by simpa using hsupp k h)⟩
    have hval : ∀ i, crossPoint r e i = (x : κ → ℝ) a * (if i = e.1 then 1 else 0) +
        (x : κ → ℝ) b * if i = e.2 then 1 else 0 := by
      intro i
      have := haff x i
      rw [hgx] at this
      refine this.trans ((Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hab
        fun k _ hk => ?_).trans (by simp [ha, hb, coe_vertex, Pi.single_apply]))
      rw [show (x : κ → ℝ) k = 0 from by_contra fun h => (hsupp k h).elim hk.1 hk.2, zero_mul]
    have hxa : (x : κ → ℝ) a ≠ 0 := fun h => by
      have := hval e.1
      simp [h, crossPoint_apply, hne] at this
      linarith
    have hxb : (x : κ → ℝ) b ≠ 0 := fun h => by
      have := hval e.2
      simp [h, crossPoint_apply, hne.symm] at this
      linarith
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    have hef : ({a, b} : Finset κ) ∈ L.faces := (L.isRelLowerSet_faces hs).2
      (Finset.insert_subset (mem_of_mem_closedFace_of_ne_zero hxs hxa)
        (Finset.singleton_subset_iff.2 (mem_of_mem_closedFace_of_ne_zero hxs hxb)))
      (Finset.insert_nonempty _ _)
    obtain ⟨h, h0, h1, hh, -⟩ := L.exists_homeomorph_splitEdge hab hef x hxmem hxa hxb
    have hz : (g (h ((L.splitEdge hab hef).vertex none)) : ι → ℝ) = crossPoint r e := by
      rw [h0, hgx]
    refine ⟨Option κ, inferInstance, inferInstance, L.splitEdge hab hef, h.trans g, fun y i => ?_,
      ?_, fun i => ?_, ?_, ?_⟩
    · simp only [Homeomorph.trans_apply]
      rw [Fintype.sum_option, haff]
      simp only [hh, h0, h1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← haff]
      ring
    · rintro (_ | k)
      · exact .inr ⟨e, Set.mem_insert _ _, hz⟩
      · rw [Homeomorph.trans_apply, h1]
        exact (hcase k).imp id fun ⟨e', he', hk⟩ => ⟨e', Set.mem_insert_of_mem _ he', hk⟩
    · obtain ⟨k, hk⟩ := hold i
      exact ⟨some k, by rw [Homeomorph.trans_apply, h1, hk]⟩
    · rintro e' (rfl | he')
      · exact ⟨none, hz⟩
      · obtain ⟨k, hk⟩ := hnew e' he'
        exact ⟨some k, by rw [Homeomorph.trans_apply, h1, hk]⟩
    · rintro s hs o ho o' ho' e' he' h₁ h₂
      obtain ⟨hesub, hsL⟩ := hs.2
      have getsome : ∀ {o : Option κ} {i}, (h.trans g) ((L.splitEdge hab hef).vertex o) =
          K.vertex i → ∃ k, o = some k ∧ g (L.vertex k) = K.vertex i := by
        rintro (_ | k) i hk
        · exfalso
          have := congrArg (fun z : K.stdRealization => weightOn B (z : ι → ℝ)) hk
          simp only [Homeomorph.trans_apply, hz, coe_vertex, weightOn_single,
            weightOn_crossPoint r he.1 he.2.1] at this
          split_ifs at this <;> linarith
        · exact ⟨k, rfl, by rwa [Homeomorph.trans_apply, h1] at hk⟩
      obtain ⟨k, rfl, hk⟩ := getsome h₁
      obtain ⟨k', rfl, hk'⟩ := getsome h₂
      rcases he' with rfl | he'
      · refine hesub (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
        · exact mem_eraseNone.2 (hinj ha hk ▸ ho)
        · exact mem_eraseNone.2 (hinj hb hk' ▸ ho')
      · exact hsplit _ hsL k (mem_spread_of_some_mem ho) k' (mem_spread_of_some_mem ho') e' he'
          hk hk'

/-- **A finite complex is truncated.** -/
theorem nonempty_truncation (hr : 0 < r) (hr' : r < 1) :
    Nonempty (Truncation K B r) := by
  classical
  obtain ⟨κ, _, _, L, g, haff, hcase, hold, hnew, hsplit⟩ :=
    K.exists_split (E := {e | K.IsCrossing B e}) hr hr' fun e he => he
  let inner : κ → Prop := fun k => ∀ i ∈ B, g (L.vertex k) ≠ K.vertex i
  set w : κ → ℝ := fun k => weightOn B (g (L.vertex k) : ι → ℝ)
  have hw : ∀ k, (¬ inner k → w k = 1) ∧ (inner k → w k = 0 ∨ w k = r) := fun k => by
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · simp only [inner, not_forall, ne_eq, not_not] at hk
      obtain ⟨i, hi, hki⟩ := hk
      simp [w, hki, coe_vertex, weightOn_single, hi]
    · rcases hcase k with ⟨i, hi⟩ | ⟨e, he, hk'⟩
      · refine .inl ?_
        simp only [w, hi, coe_vertex, weightOn_single]
        exact if_neg fun hiB => hk i hiB hi
      · exact .inr (by simp [w, hk', weightOn_crossPoint r he.1 he.2.1])
  have hwsum : ∀ y : L.stdRealization,
      weightOn B (g y : ι → ℝ) = ∑ k, (y : κ → ℝ) k * w k := fun y => by
    simp only [weightOn, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => haff y i
  let emb : {k // inner k} ↪ κ := Function.Embedding.subtype _
  let M : AbstractSimplicialComplex {k // inner k} :=
    { faces := {s | s.map emb ∈ L.faces}
      isRelLowerSet_faces := fun {s} hs => by
        have hne := (L.isRelLowerSet_faces hs).1
        exact ⟨Finset.map_nonempty.1 hne, fun t hts ht => (L.isRelLowerSet_faces hs).2
          (Finset.map_subset_map.2 hts) (ht.map)⟩
      singleton_mem := fun k => by
        show ({k} : Finset _).map emb ∈ L.faces
        rw [Finset.map_singleton]
        exact L.singleton_mem _ }
  let ext0 : ({k // inner k} → ℝ) → κ → ℝ := fun y k => if hk : inner k then y ⟨k, hk⟩ else 0
  have hext : ∀ y : {k // inner k} → ℝ, ∀ f : κ → ℝ,
      ∑ k, ext0 y k * f k = ∑ k, y k * f k.1 := fun y f => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ inner,
      Finset.sum_eq_zero (s := Finset.univ.filter fun k => ¬ inner k) fun k hk => by
        simp [ext0, (Finset.mem_filter.1 hk).2], add_zero,
      Finset.sum_subtype (p := inner) _ (fun k => by simp)]
    exact Finset.sum_congr rfl fun k _ => by simp [ext0, k.2]
  have hmem : ∀ y : M.stdRealization, ext0 y.1 ∈ L.stdRealization := fun y => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    refine mem_iUnion₂.2 ⟨s.map emb, hs, ⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
    · simp only [ext0]; split_ifs
      exacts [hys.1.1 _, le_rfl]
    · simpa using (hext y.1 fun _ => 1).trans (by simpa using hys.1.2)
    · simp only [ext0]
      split_ifs with hin
      · exact hys.2 _ fun h => hk (Finset.mem_map.2 ⟨⟨k, hin⟩, h, rfl⟩)
      · rfl
  let E : M.stdRealization → L.stdRealization := fun y => ⟨ext0 y.1, hmem y⟩
  have hEc : Continuous E := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    simp only [ext0]
    split_ifs
    exacts [(continuous_apply _).comp continuous_subtype_val, continuous_const]
  have hvert : ∀ k, E (M.vertex k) = L.vertex k.1 := fun k => Subtype.ext (funext fun j => by
    show ext0 _ j = _
    simp only [ext0, coe_vertex, Pi.single_apply]
    by_cases hj : inner j
    · rw [dif_pos hj]
      exact if_congr Subtype.ext_iff rfl rfl
    · rw [dif_neg hj, if_neg fun h : j = k.1 => hj (h ▸ k.2)])
  have hEinj : Function.Injective E := fun y y' h => Subtype.ext (funext fun k => by
    have := congrFun (congrArg Subtype.val h) k.1
    simpa [E, ext0, k.2] using this)
  refine ⟨{
    Vertex := {k // inner k}, fintype := inferInstance, decEq := inferInstance, complex := M,
    map := g ∘ E, continuous := g.continuous.comp hEc, injective := g.injective.comp hEinj,
    range_eq := Subset.antisymm ?_ ?_, map_eq := fun y i => ?_, vertex_cases := fun k => ?_,
    exists_vertex := fun i hi => ?_, exists_crossing := fun e he => ?_ }⟩
  · rintro _ ⟨y, rfl⟩
    show weightOn B (g (E y) : ι → ℝ) ≤ r
    rw [hwsum, show ∑ k, (E y : κ → ℝ) k * w k = _ from hext y.1 w]
    refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (b := w k.1) (c := r) ?_
      ((M.realization_subset_stdSimplex y.2).1 k)).trans ?_
    · rcases (hw k).2 k.2 with h | h <;> rw [h]
      exact hr.le
    · rw [← Finset.sum_mul, (M.realization_subset_stdSimplex y.2).2, one_mul]
  · intro z hz
    obtain ⟨y, rfl⟩ := g.surjective z
    change weightOn B _ ≤ r at hz
    rw [hwsum] at hz
    have hy := L.realization_subset_stdSimplex y.2
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    -- a face at a vertex of `B` has no vertex off `B`
    have hzero : ∀ k, ¬ inner k → (y : κ → ℝ) k = 0 := by
      intro k hk
      by_contra h
      have hk' := hk
      simp only [inner, not_forall, ne_eq, not_not] at hk
      obtain ⟨v, hv, hkv⟩ := hk
      have hall : ∀ j, (y : κ → ℝ) j ≠ 0 → r ≤ w j := fun j hj => by
        by_cases hjin : inner j
        · rcases hcase j with ⟨u, hu⟩ | ⟨e, he, hj'⟩
          · exfalso
            have huB : u ∉ B := fun hB => hjin u hB hu
            obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (g y).2
            have hin : ∀ {l i}, (y : κ → ℝ) l ≠ 0 → g (L.vertex l) = K.vertex i → i ∈ t :=
              fun {l i} hl hli => mem_of_mem_closedFace_of_ne_zero hyt fun h0 => by
                have := eq_zero_of_sum_eq_zero hy.1
                  (fun j => (K.realization_subset_stdSimplex (g (L.vertex j)).2).1 i)
                  ((haff y i).symm.trans h0) hl
                simp [hli, coe_vertex] at this
            exact hsplit s hs k (mem_of_mem_closedFace_of_ne_zero hys h) j
              (mem_of_mem_closedFace_of_ne_zero hys hj) (v, u) ⟨hv, huB,
                (K.isRelLowerSet_faces ht).2 (Finset.insert_subset (hin h hkv)
                  (Finset.singleton_subset_iff.2 (hin hj hu))) (Finset.insert_nonempty _ _)⟩ hkv hu
          · simp [w, hj', weightOn_crossPoint r he.1 he.2.1]
        · rw [(hw j).1 hjin]
          exact hr'.le
      have hlt : ∑ j, (y : κ → ℝ) j * r < ∑ j, (y : κ → ℝ) j * w j := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
        · rcases eq_or_ne ((y : κ → ℝ) j) 0 with h0 | h0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hall j h0) (hy.1 j)
        · rw [(hw k).1 hk', mul_one]
          nlinarith [(hy.1 k).lt_of_ne' h]
      rw [← Finset.sum_mul, hy.2, one_mul] at hlt
      linarith
    let f : {k // inner k} → ℝ := fun k => (y : κ → ℝ) k.1
    have hext' : ext0 f = y := funext fun k => by
      simp only [ext0, f]
      split_ifs with h
      exacts [rfl, (hzero k h).symm]
    have hf : f ∈ M.stdRealization := by
      refine mem_iUnion₂.2 ⟨Finset.univ.filter fun k => f k ≠ 0, ?_,
        ⟨fun k => hy.1 _, ?_⟩, fun k hk => by simpa using hk⟩
      · refine (L.isRelLowerSet_faces hs).2 (fun j hj => ?_) ?_
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
          exact mem_of_mem_closedFace_of_ne_zero hys (by simpa [f, emb] using hk)
        · refine Finset.map_nonempty.2 (Finset.nonempty_iff_ne_empty.2 fun h => ?_)
          have h1 := (hext f fun _ => 1).symm.trans (by simp [hext', hy.2] : _ = (1 : ℝ))
          simp [Finset.filter_eq_empty_iff] at h
          simp [h] at h1
      · simpa using (hext f fun _ => 1).symm.trans (by simp [hext', hy.2] : _ = (1 : ℝ))
    exact ⟨⟨f, hf⟩, congrArg g (Subtype.ext hext')⟩
  · show (g (E y) : ι → ℝ) i = _
    rw [haff]
    refine (hext y.1 _).trans (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Function.comp_apply, hvert]
  · simp only [Function.comp_apply, hvert]
    rcases hcase k.1 with ⟨i, hi⟩ | h
    · exact .inl ⟨i, fun hiB => k.2 i hiB hi, hi⟩
    · exact .inr h
  · obtain ⟨k, hk⟩ := hold i
    refine ⟨⟨k, fun j hj h => hi ?_⟩, by rw [Function.comp_apply, hvert, hk]⟩
    have := congrArg (fun z : K.stdRealization => (z : ι → ℝ) i) (hk.symm.trans h)
    simp [coe_vertex, Pi.single_apply] at this
    exact this ▸ hj
  · obtain ⟨k, hk⟩ := hnew e he
    refine ⟨⟨k, fun j hj h => ?_⟩, by rw [Function.comp_apply, hvert, hk]⟩
    have := congrArg (weightOn B) (hk.symm.trans (congrArg Subtype.val h))
    rw [weightOn_crossPoint r he.1 he.2.1, coe_vertex, weightOn_single, if_pos hj] at this
    linarith

namespace Truncation

variable (T : Truncation K B r) (hr : 0 < r) (hr' : r < 1)

instance : Fintype T.Vertex := T.fintype

instance : DecidableEq T.Vertex := T.decEq

/-- The point of a vertex. -/
def pos (k : T.Vertex) : ι → ℝ := (T.map (T.complex.vertex k) : ι → ℝ)

theorem pos_injective : Function.Injective T.pos := fun k k' h => by
  have := congrArg (fun z : T.complex.stdRealization => (z : T.Vertex → ℝ) k)
    (T.injective (Subtype.ext h))
  by_contra hne
  simp [coe_vertex, hne] at this

/-- The weight of a vertex is nothing or `r`. -/
theorem weightOn_pos (k : T.Vertex) : weightOn B (T.pos k) = 0 ∨ weightOn B (T.pos k) = r := by
  rcases T.vertex_cases k with ⟨i, hi, h⟩ | ⟨e, he, h⟩
  · exact .inl (by simp [pos, h, coe_vertex, weightOn_single, hi])
  · exact .inr (by simp [pos, h, weightOn_crossPoint r he.1 he.2.1])

/-- The weight of a point is that of its vertices. -/
theorem weightOn_map (y : T.complex.stdRealization) :
    weightOn B (T.map y : ι → ℝ) = ∑ k, (y : T.Vertex → ℝ) k * weightOn B (T.pos k) := by
  simp only [weightOn, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => T.map_eq y i

/-- The vertices with weight in a point of a face are in that face. -/
theorem pos_mem_closedFace {y : T.complex.stdRealization} {u : Finset ι}
    (hy : (T.map y : ι → ℝ) ∈ closedFace u) {k : T.Vertex} (hk : (y : T.Vertex → ℝ) k ≠ 0) :
    T.pos k ∈ closedFace u :=
  ⟨K.realization_subset_stdSimplex (T.map _).2, fun i hi => eq_zero_of_sum_eq_zero
    (T.complex.realization_subset_stdSimplex y.2).1
    (fun _ => (K.realization_subset_stdSimplex (T.map _).2).1 i)
    ((T.map_eq y i).symm.trans (hy.2 i hi)) hk⟩

/-- A point on two vertices of a face is in it. -/
theorem map_mem_closedFace {y : T.complex.stdRealization} {s : Finset T.Vertex}
    (hy : (y : T.Vertex → ℝ) ∈ closedFace s) {u : Finset ι}
    (hs : ∀ k ∈ s, T.pos k ∈ closedFace u) : (T.map y : ι → ℝ) ∈ closedFace u :=
  ⟨K.realization_subset_stdSimplex (T.map y).2, fun i hi => by
    rw [T.map_eq y i]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ s
    · rw [show (T.map (T.complex.vertex k) : ι → ℝ) i = 0 from (hs k hk).2 i hi, mul_zero]
    · rw [hy.2 k hk, zero_mul]⟩

/-- **Two vertices span an edge** if they are all the vertices of some kind in a face of the old
complex and the middle of their points has that kind. -/
theorem pair_mem_faces {k k' : T.Vertex} (hne : k ≠ k') {u : Finset ι} (hu : u ∈ K.faces)
    (hk : T.pos k ∈ closedFace u) (hk' : T.pos k' ∈ closedFace u)
    (hw : weightOn B (T.pos k) ≤ r) (hw' : weightOn B (T.pos k') ≤ r)
    (honly : ∀ y : T.complex.stdRealization, (T.map y : ι → ℝ) =
        (1 / 2 : ℝ) • T.pos k + (1 / 2 : ℝ) • T.pos k' →
      ∀ j, (y : T.Vertex → ℝ) j ≠ 0 → j = k ∨ j = k') :
    ({k, k'} : Finset T.Vertex) ∈ T.complex.faces := by
  have hmid : (1 / 2 : ℝ) • T.pos k + (1 / 2 : ℝ) • T.pos k' ∈ closedFace u :=
    convex_closedFace u hk hk' (by norm_num) (by norm_num) (by norm_num)
  have hle : weightOn B ((1 / 2 : ℝ) • T.pos k + (1 / 2 : ℝ) • T.pos k') ≤ r := by
    simp only [weightOn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hw hw' ⊢
    linarith
  obtain ⟨y, hy⟩ := T.range_eq.symm.subset (show (⟨_, closedFace_subset_realization K hu hmid⟩ :
    K.stdRealization) ∈ _ from hle)
  have hy' := congrArg Subtype.val hy
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  have hsum := (T.complex.realization_subset_stdSimplex y.2).2
  have key : ∀ a b : T.Vertex, (a = k ∧ b = k' ∨ a = k' ∧ b = k) →
      (y : T.Vertex → ℝ) a ≠ 0 := fun a b hab ha => by
    have hb : ∀ j, j ≠ b → (y : T.Vertex → ℝ) j = 0 := fun j hj => by_contra fun h => by
      rcases honly y hy' j h with rfl | rfl <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hj rfl | exact h ha
    have hyb : y = T.complex.vertex b := Subtype.ext (funext fun j => by
      rw [coe_vertex, Pi.single_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single b (fun j _ hj => hb j hj) (by simp)] at hsum
        rw [h, hsum]
      · exact hb j h)
    refine hne (T.pos_injective ?_)
    rw [hyb] at hy'
    change T.pos b = _ at hy'
    funext i
    have := congrFun hy' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  exact (T.complex.isRelLowerSet_faces hs).2 (Finset.insert_subset
    (mem_of_mem_closedFace_of_ne_zero hys (key k k' (.inl ⟨rfl, rfl⟩)))
    (Finset.singleton_subset_iff.2 (mem_of_mem_closedFace_of_ne_zero hys
      (key k' k (.inr ⟨rfl, rfl⟩))))) (Finset.insert_nonempty _ _)

/-- The edges inside some faces. -/
def edgesWithin (S : Set (Finset ι)) : Set (Finset T.Vertex) :=
  {s | s ∈ T.complex.faces ∧ s.card = 2 ∧ ∃ u ∈ S, ∀ k ∈ s, T.pos k ∈ closedFace u}

/-- The edges at the level. -/
def levelEdges : Set (Finset T.Vertex) :=
  {s | s ∈ T.complex.faces ∧ s.card = 2 ∧ ∀ k ∈ s, weightOn B (T.pos k) = r}

include hr hr' in
/-- The vertices in an edge that meets the truncation are two. -/
theorem exists_edge_vertices {v w : ι} (hvw : v ≠ w) (he : ({v, w} : Finset ι) ∈ K.faces)
    (h : v ∉ B ∨ w ∉ B) : ∃ k k', k ≠ k' ∧ T.pos k ∈ closedFace ({v, w} : Finset ι) ∧
      T.pos k' ∈ closedFace ({v, w} : Finset ι) ∧
      ∀ j, T.pos j ∈ closedFace ({v, w} : Finset ι) → j = k ∨ j = k' := by
  wlog hw : w ∉ B generalizing v w
  · rw [Finset.pair_comm]
    exact this hvw.symm (Finset.pair_comm v w ▸ he) h.symm (h.resolve_right hw)
  obtain ⟨k, hk⟩ := T.exists_vertex w hw
  have hk0 : T.pos k = Pi.single w 1 := by rw [pos, hk, coe_vertex]
  have hkm : T.pos k ∈ closedFace ({v, w} : Finset ι) :=
    hk0 ▸ single_mem_closedFace (by simp)
  have hsingle : ∀ {j i}, T.map (T.complex.vertex j) = K.vertex i →
      T.pos j ∈ closedFace ({v, w} : Finset ι) → i = v ∨ i = w := fun {j i} hj hjm => by
    simpa using mem_of_mem_closedFace_of_ne_zero hjm (i := i) (by simp [pos, hj, coe_vertex])
  have hcross : ∀ {j e}, K.IsCrossing B e → T.pos j = crossPoint r e →
      T.pos j ∈ closedFace ({v, w} : Finset ι) → v ∈ B ∧ e = (v, w) := fun {j e} he' hj hjm => by
    have hne : e.1 ≠ e.2 := fun hh => he'.2.1 (hh ▸ he'.1)
    have h₁ : e.1 = v ∨ e.1 = w := by
      simpa using mem_of_mem_closedFace_of_ne_zero hjm (i := e.1)
        (by rw [hj, crossPoint_apply, if_pos rfl, if_neg hne, add_zero]; exact hr.ne')
    have h₂ : e.2 = v ∨ e.2 = w := by
      simpa using mem_of_mem_closedFace_of_ne_zero hjm (i := e.2)
        (by rw [hj, crossPoint_apply, if_neg hne.symm, if_pos rfl]; linarith)
    rcases h₁ with h₁ | h₁
    · exact ⟨h₁ ▸ he'.1, Prod.ext h₁ (h₂.resolve_left fun h => he'.2.1 (h ▸ h₁ ▸ he'.1))⟩
    · exact absurd (h₁ ▸ he'.1) hw
  by_cases hv : v ∈ B
  · obtain ⟨k', hk'⟩ := T.exists_crossing (v, w) ⟨hv, hw, he⟩
    refine ⟨k, k', fun hkk => ?_, hkm, ?_, fun j hj => ?_⟩
    · have := congrArg (weightOn B) ((hk0.symm.trans (congrArg T.pos hkk)).trans hk')
      rw [weightOn_single, if_neg hw, weightOn_crossPoint r hv hw] at this
      exact hr.ne this
    · refine ⟨K.realization_subset_stdSimplex (T.map _).2, fun i hi => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [pos, hk', crossPoint_apply, if_neg hi.1, if_neg hi.2, add_zero]
    rcases T.vertex_cases j with ⟨i, hi, hji⟩ | ⟨e, he', hje⟩
    · rcases hsingle hji hj with rfl | rfl
      · exact absurd hv hi
      · exact .inl (T.pos_injective (by rw [hk0, pos, hji, coe_vertex]))
    · obtain ⟨-, rfl⟩ := hcross he' hje hj
      exact .inr (T.pos_injective (hje.trans hk'.symm))
  · obtain ⟨k', hk'⟩ := T.exists_vertex v hv
    have hk0' : T.pos k' = Pi.single v 1 := by rw [pos, hk', coe_vertex]
    refine ⟨k, k', fun hkk => hvw ?_, hkm, hk0' ▸ single_mem_closedFace (by simp), fun j hj => ?_⟩
    · have := congrFun ((hk0.symm.trans (congrArg T.pos hkk)).trans hk0') v
      simpa [Pi.single_apply] using this
    rcases T.vertex_cases j with ⟨i, -, hji⟩ | ⟨e, he', hje⟩
    · rcases hsingle hji hj with rfl | rfl
      · exact .inr (T.pos_injective (by rw [hk0', pos, hji, coe_vertex]))
      · exact .inl (T.pos_injective (by rw [hk0, pos, hji, coe_vertex]))
    · exact absurd (hcross he' hje hj).1 hv

include hr hr' in
/-- **An edge of the old complex meets the truncation in edges.** -/
theorem image_edgesWithin {S : Set (Finset ι)} (hS : ∀ u ∈ S, u ∈ K.faces ∧ u.card = 2) :
    T.map '' {y | ∃ s ∈ T.edgesWithin S, (y : T.Vertex → ℝ) ∈ closedFace s} =
      {z : K.stdRealization | weightOn B (z : ι → ℝ) ≤ r ∧
        ∃ u ∈ S, (z : ι → ℝ) ∈ closedFace u} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨s, ⟨-, -, u, hu, hsu⟩, hys⟩, rfl⟩
    exact ⟨T.range_eq.subset (mem_range_self y), u, hu, T.map_mem_closedFace hys hsu⟩
  · rintro z ⟨hz, u, hu, hzu⟩
    obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 (hS u hu).2
    have hB : v ∉ B ∨ w ∉ B := by
      by_contra h
      simp only [not_or, not_not] at h
      have : weightOn B (z : ι → ℝ) = 1 := by
        rw [← hzu.1.2, weightOn]
        exact Finset.sum_subset (Finset.subset_univ B) fun i _ hi => hzu.2 i fun hi' => hi (by
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          exacts [h.1, Finset.mem_singleton.1 hi' ▸ h.2])
      linarith
    obtain ⟨k, k', hne, hk, hk', honly⟩ := T.exists_edge_vertices hr hr' hvw (hS _ hu).1 hB
    have hwle : ∀ j, weightOn B (T.pos j) ≤ r := fun j =>
      (T.weightOn_pos j).elim (fun h => h.le.trans hr.le) le_of_eq
    have hf := T.pair_mem_faces hne (hS _ hu).1 hk hk' (hwle k) (hwle k') fun y hy j hj =>
      honly j (T.pos_mem_closedFace (hy ▸ convex_closedFace _ hk hk' (by norm_num) (by norm_num)
        (by norm_num)) hj)
    obtain ⟨y, rfl⟩ := T.range_eq.symm.subset hz
    refine ⟨y, ⟨{k, k'}, ⟨hf, Finset.card_pair hne, _, hu, by simp [hk, hk']⟩,
      T.complex.realization_subset_stdSimplex y.2, fun j hj => by_contra fun h => hj ?_⟩, rfl⟩
    simpa using honly j (T.pos_mem_closedFace hzu h)

include hr hr' in
/-- **The level is a union of edges.** -/
theorem image_levelEdges (hcard : ∀ t ∈ K.faces, t.card ≤ 3)
    (hside : ∀ e, K.IsCrossing B e → ∃ t ∈ K.faces, t.card = 3 ∧ e.1 ∈ t ∧ e.2 ∈ t) :
    T.map '' {y | ∃ s ∈ T.levelEdges, (y : T.Vertex → ℝ) ∈ closedFace s} =
      {z : K.stdRealization | weightOn B (z : ι → ℝ) = r} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨s, ⟨-, -, hs⟩, hys⟩, rfl⟩
    show weightOn B _ = r
    rw [T.weightOn_map,
      ← Finset.sum_subset s.subset_univ fun j _ hj => by rw [hys.2 j hj, zero_mul],
      Finset.sum_congr rfl fun j hj => by rw [hs j hj], ← Finset.sum_mul,
      Finset.sum_subset s.subset_univ fun j _ hj => hys.2 j hj, hys.1.2, one_mul]
  intro z hz
  change weightOn B (z : ι → ℝ) = r at hz
  obtain ⟨y, rfl⟩ := T.range_eq.symm.subset hz.le
  -- the vertices with weight are at the level
  have hat : ∀ y : T.complex.stdRealization, weightOn B (T.map y : ι → ℝ) = r →
      ∀ j, (y : T.Vertex → ℝ) j ≠ 0 → weightOn B (T.pos j) = r := fun y hy j hj => by
    have hy0 := T.complex.realization_subset_stdSimplex y.2
    have h0 : ∀ i, 0 ≤ r - weightOn B (T.pos i) := fun i =>
      (T.weightOn_pos i).elim (fun h => by rw [h]; linarith) fun h => by rw [h, sub_self]
    have hsum : ∑ i, (y : T.Vertex → ℝ) i * (r - weightOn B (T.pos i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy0.2, one_mul]
      rw [← T.weightOn_map y, hy, sub_self]
    linarith [eq_zero_of_sum_eq_zero hy0.1 h0 hsum hj]
  -- in one face they are at most two
  have htwo : ∀ {u : Finset ι}, u ∈ K.faces → ∀ {A : Finset T.Vertex},
      (∀ j ∈ A, weightOn B (T.pos j) = r ∧ T.pos j ∈ closedFace u) → A.card ≤ 2 := by
    intro u hu A hA
    have hmem : ∀ j ∈ A, ∃ e ∈ (u.filter (· ∈ B)) ×ˢ (u.filter (· ∉ B)),
        T.pos j = crossPoint r e := fun j hj => by
      obtain ⟨hjr, hju⟩ := hA j hj
      rcases T.vertex_cases j with ⟨i, hi, h⟩ | ⟨e, he, h⟩
      · rw [pos, h, coe_vertex, weightOn_single, if_neg hi] at hjr
        exact absurd hjr hr.ne
      · have hne : e.1 ≠ e.2 := fun hh => he.2.1 (hh ▸ he.1)
        refine ⟨e, Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨?_, he.1⟩,
          Finset.mem_filter.2 ⟨?_, he.2.1⟩⟩, h⟩
        · exact mem_of_mem_closedFace_of_ne_zero hju
            (by rw [pos, h, crossPoint_apply, if_pos rfl, if_neg hne, add_zero]; exact hr.ne')
        · exact mem_of_mem_closedFace_of_ne_zero hju
            (by rw [pos, h, crossPoint_apply, if_neg hne.symm, if_pos rfl]; linarith)
    choose f hf hfe using hmem
    have hle : A.attach.card ≤ ((u.filter (· ∈ B)) ×ˢ (u.filter (· ∉ B))).card :=
      Finset.card_le_card_of_injOn (fun j => f j.1 j.2) (fun j _ => hf j.1 j.2) fun a _ c _ h =>
        Subtype.ext (T.pos_injective
          ((hfe a.1 a.2).trans ((congrArg _ h).trans (hfe c.1 c.2).symm)))
    rw [Finset.card_attach, Finset.card_product] at hle
    have hadd := Finset.card_filter_add_card_filter_not (s := u) (· ∈ B)
    have h3 := hcard u hu
    refine hle.trans ?_
    rcases Nat.eq_zero_or_pos (u.filter (· ∉ B)).card with h0 | h0
    · rw [h0, mul_zero]; exact Nat.zero_le _
    rcases Nat.eq_zero_or_pos (u.filter (· ∈ B)).card with h1 | h1
    · rw [h1, zero_mul]; exact Nat.zero_le _
    nlinarith
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (T.map y).2
  set A := Finset.univ.filter fun j => (y : T.Vertex → ℝ) j ≠ 0
  have hA : ∀ j ∈ A, weightOn B (T.pos j) = r ∧ T.pos j ∈ closedFace u := fun j hj =>
    ⟨hat y hz j (Finset.mem_filter.1 hj).2, T.pos_mem_closedFace hyu (Finset.mem_filter.1 hj).2⟩
  have hyA : (y : T.Vertex → ℝ) ∈ closedFace A :=
    ⟨T.complex.realization_subset_stdSimplex y.2, fun j hj => by simpa [A] using hj⟩
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
    have h1 := hyA.1.2
    rw [Finset.sum_eq_zero fun j _ => hyA.2 j (by simp [h])] at h1
    exact zero_ne_one h1
  have hsA : A ⊆ s := fun j hj =>
    mem_of_mem_closedFace_of_ne_zero hys (Finset.mem_filter.1 hj).2
  rcases (htwo hu hA).lt_or_eq with h2 | h2
  swap
  · exact ⟨y, ⟨A, ⟨(T.complex.isRelLowerSet_faces hs).2 hsA hAne, h2,
      fun j hj => (hA j hj).1⟩, hyA⟩, rfl⟩
  -- a single crossing has a partner in a triangle
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (show A.card = 1 by
    have := hAne.card_pos
    omega)
  have hkA := hA k (hk.symm ▸ Finset.mem_singleton_self k)
  obtain ⟨e, he, hke⟩ : ∃ e, K.IsCrossing B e ∧ T.pos k = crossPoint r e := by
    rcases T.vertex_cases k with ⟨i, hi, h⟩ | h
    · have := hkA.1
      rw [pos, h, coe_vertex, weightOn_single, if_neg hi] at this
      exact absurd this hr.ne
    · exact h
  obtain ⟨t, ht, ht3, h₁, h₂⟩ := hside e he
  have hne : e.1 ≠ e.2 := fun hh => he.2.1 (hh ▸ he.1)
  obtain ⟨o, ho, ho1, ho2⟩ : ∃ o ∈ t, o ≠ e.1 ∧ o ≠ e.2 := by
    by_contra h
    have : t ⊆ {e.1, e.2} := fun o ho => by
      by_contra h'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
      exact h ⟨o, ho, h'.1, h'.2⟩
    have := Finset.card_le_card this
    rw [ht3, Finset.card_pair hne] at this
    omega
  obtain ⟨e', he', hne', h₁', h₂'⟩ : ∃ e', K.IsCrossing B e' ∧ e' ≠ e ∧ e'.1 ∈ t ∧ e'.2 ∈ t := by
    by_cases hoB : o ∈ B
    · exact ⟨(o, e.2), ⟨hoB, he.2.1, (K.isRelLowerSet_faces ht).2 (Finset.insert_subset ho
        (Finset.singleton_subset_iff.2 h₂)) (Finset.insert_nonempty _ _)⟩,
        fun h => ho1 (congrArg Prod.fst h), ho, h₂⟩
    · exact ⟨(e.1, o), ⟨he.1, hoB, (K.isRelLowerSet_faces ht).2 (Finset.insert_subset h₁
        (Finset.singleton_subset_iff.2 ho)) (Finset.insert_nonempty _ _)⟩,
        fun h => ho2 (congrArg Prod.snd h), h₁, ho⟩
  obtain ⟨k', hk'⟩ := T.exists_crossing e' he'
  change T.pos k' = _ at hk'
  have hkk : k' ≠ k := fun h => hne' (eq_of_crossPoint_support hr hr' he' he fun i hi => by
    rw [← hk', h, hke, crossPoint_apply] at hi
    by_contra h'
    simp only [not_or] at h'
    simp [h'.1, h'.2] at hi)
  have hin : ∀ {e : ι × ι}, K.IsCrossing B e → e.1 ∈ t → e.2 ∈ t →
      crossPoint r e ∈ closedFace t := fun {e} _ a b =>
    convex_closedFace t (single_mem_closedFace a) (single_mem_closedFace b) hr.le
      (by linarith) (by ring)
  have hkt : T.pos k ∈ closedFace t := hke ▸ hin he h₁ h₂
  have hkt' : T.pos k' ∈ closedFace t := hk' ▸ hin he' h₁' h₂'
  have hkr : weightOn B (T.pos k') = r := by rw [hk', weightOn_crossPoint r he'.1 he'.2.1]
  have hpair := T.pair_mem_faces (Ne.symm hkk) ht hkt hkt' hkA.1.le hkr.le fun y hy j hj => by
    by_contra hjk
    simp only [not_or] at hjk
    have hyr : weightOn B (T.map y : ι → ℝ) = r := by
      have h1 := hkA.1
      simp only [weightOn] at h1 hkr ⊢
      simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1, hkr]
      ring
    have h3 := htwo ht (A := {j, k, k'}) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hat y hyr j hj, T.pos_mem_closedFace (hy ▸ convex_closedFace _ hkt hkt'
        (by norm_num) (by norm_num) (by norm_num)) hj⟩, ⟨hkA.1, hkt⟩, hkr, hkt'⟩)
    rw [Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_pair (Ne.symm hkk)] at h3
    omega
  refine ⟨y, ⟨{k, k'}, ⟨hpair, Finset.card_pair (Ne.symm hkk), by simp [hkA.1, hkr]⟩,
    closedFace_mono (by rw [hk]; simp) hyA⟩, rfl⟩

end Truncation

end AbstractSimplicialComplex

end
