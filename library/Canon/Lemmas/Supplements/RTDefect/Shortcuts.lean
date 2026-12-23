/-
Shortcuts past vertices in regions.
-/
import Canon.Lemmas.Supplements.RTDefect.Diagonals
import Canon.Lemmas.Supplements.RTDefect.Guided

/-!
# Shortcuts past vertices in regions

Two neighbours of a vertex in a region can be joined by an edge next to this vertex, after the edges
between them have been exchanged for other diagonals.

## Main definitions

* `Supplements.IsFiner S S'`: another triangulation with at least the vertices of `S`.
* `Supplements.IsMove R S S'`: an edge is cut or exchanged for another diagonal, but none of `R`.

## Main results

* `Supplements.exists_isMove`: exchange of the diagonals of two triangles.
* `Supplements.exists_shortcut`: two neighbours of a vertex in a region are joined.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v

namespace Supplements

section Finer

variable {L : Fin 4 → Type u} {S S' S'' : StratifiedComplex L 1}

/-- `S'` is another triangulation of the decorated surface `S` with at least the vertices of `S`. -/
structure IsFiner (S S' : StratifiedComplex L 1) : Prop where
  equivalent : Equivalent S' S
  label_eq : ∀ v ∈ S.vertices, S'.label {v} = S.label {v}
  orient_eq : ∀ v ∈ S.vertices, S'.orient {v} = S.orient {v}
  mem_of_line : ∀ v x, S'.label {v} = some ⟨1, x⟩ → v ∈ S.vertices

theorem IsFiner.subset (h : IsFiner S S') : S.vertices ⊆ S'.vertices := fun v hv =>
  mem_faces.2 (h.label_eq v hv ▸ mem_faces.1 hv)

theorem IsFiner.isDefectSphere {D : DefectTQFT.DefectData.{u} 3}
    {S S' : StratifiedComplex D.Label 1} (h : IsFiner S S')
    (hS : IsDefectSphere D.adjacency (i := 0) S) : IsDefectSphere D.adjacency (i := 0) S' :=
  FurtherNotions.DefectData.isDefectSphere_of_equivalent (equivalence_equivalent.symm h.equivalent) hS

theorem IsFiner.refl (S : StratifiedComplex L 1) : IsFiner S S :=
  ⟨equivalence_equivalent.refl S, fun _ _ => rfl, fun _ _ => rfl, fun v x h =>
    mem_faces.2 (by rw [h]; rfl)⟩

theorem IsFiner.trans (h : IsFiner S S') (h' : IsFiner S' S'') : IsFiner S S'' where
  equivalent := equivalence_equivalent.trans h'.equivalent h.equivalent
  label_eq v hv := (h'.label_eq v (h.subset hv)).trans (h.label_eq v hv)
  orient_eq v hv := (h'.orient_eq v (h.subset hv)).trans (h.orient_eq v hv)
  mem_of_line v x hx := h.mem_of_line v x ((h'.label_eq v (h'.mem_of_line v x hx)).symm.trans hx)

/-- The label of the new vertex after an edge is cut. -/
theorem label_starEdge_new {a b w : ℕ} (hab : a ≠ b) :
    (S.starEdge a b w).label {w} = S.label {a, b} := by
  rw [label_starEdge, starLabel, if_neg, starParent, if_pos (Finset.mem_singleton_self w),
    Finset.erase_singleton, Finset.empty_union]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton]
  exact fun h => hab (h.1.trans h.2.symm)

/-- Cutting an edge. -/
theorem isFiner_starEdge {a b w : ℕ} (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) :
    IsFiner S (S.starEdge a b w) := by
  have hn (v : ℕ) : ¬ {a, b} ⊆ ({v} : Finset ℕ) := fun h => by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton] at h
    exact hab (h.1.trans h.2.symm)
  have hl {v : ℕ} (hv : v ∈ S.vertices) : (S.starEdge a b w).label {v} = S.label {v} := by
    rw [label_starEdge, starLabel, if_neg (hn v), starParent_of_notMem]
    simpa using (ne_of_mem_of_not_mem hv hw).symm
  refine ⟨equivalence_equivalent.symm ⟨isoStarEdge hab hw he⟩, fun v hv => hl hv, fun v hv => ?_,
    fun v x hx => ?_⟩
  · exact orient_starEdge (mem_faces.2 (hl hv ▸ mem_faces.1 hv))
      (by simpa using (ne_of_mem_of_not_mem hv hw).symm)
  · rw [label_starEdge, starLabel, if_neg (hn v)] at hx
    rcases eq_or_ne v w with rfl | hv
    · rw [starParent, if_pos (Finset.mem_singleton_self v), Finset.erase_singleton,
        Finset.empty_union] at hx
      have := S.card_le hx
      rw [Finset.card_pair hab] at this
      exact absurd this (by norm_num)
    · rw [starParent_of_notMem (by simpa using hv.symm)] at hx
      exact mem_faces.2 (by rw [hx]; rfl)

/-- An edge of `S` is cut, or two triangles in a region get their other diagonal. The edges `R` stay
as they are. -/
inductive IsMove (R : Set (ℕ × ℕ)) (S S' : StratifiedComplex L 1) : Prop
  | cut {a b w : ℕ} (hab : a ≠ b) (he : {a, b} ∈ S.faces)
      (hR : ∀ r ∈ R, ({r.1, r.2} : Finset ℕ) ≠ {a, b}) (hw : w ∉ S.vertices)
      (h : S' = S.starEdge a b w)
  | exchange {a b x y w : ℕ} {c : L 3} (hab : a ≠ b) (hc : S.label {a, b} = some ⟨3, c⟩)
      (hR : ∀ r ∈ R, ({r.1, r.2} : Finset ℕ) ≠ {a, b}) (hw : w ∉ S.vertices) (hxy : x ≠ y)
      (hc' : S'.label {x, y} = some ⟨3, c⟩) (hw' : w ∉ S'.vertices)
      (h : S'.starEdge x y w = S.starEdge a b w)

/-- After a move one has a triangulation of the same sphere with at least the same vertices. -/
theorem IsMove.isFiner {R : Set (ℕ × ℕ)} (h : IsMove R S S') : IsFiner S S' := by
  obtain ⟨hab, he, -, hw, rfl⟩ | @⟨a, b, x, y, w, c, hab, hc, -, hw, hxy, hc', hw', hT⟩ := h
  · exact isFiner_starEdge hab he hw
  have he : {a, b} ∈ S.faces := mem_faces.2 (by rw [hc]; rfl)
  have he' : {x, y} ∈ S'.faces := mem_faces.2 (by rw [hc']; rfl)
  have h₁ := isFiner_starEdge hab he hw
  have h₂ := isFiner_starEdge hxy he' hw'
  rw [← hT] at h₁
  have hVT {v : ℕ} (hv : v ∈ S.vertices) : v ∈ S'.vertices := by
    have h := h₁.subset hv
    rw [← mem_vertexFinset, vertexFinset_starEdge hxy hw' he', Finset.mem_insert] at h
    exact mem_vertexFinset.1 (h.resolve_left (ne_of_mem_of_not_mem hv hw))
  exact ⟨equivalence_equivalent.trans (equivalence_equivalent.symm h₂.equivalent) h₁.equivalent,
    fun v hv => (h₂.label_eq v (hVT hv)).symm.trans (h₁.label_eq v hv),
    fun v hv => (h₂.orient_eq v (hVT hv)).symm.trans (h₁.orient_eq v hv), fun v x hx =>
      h₁.mem_of_line v x ((h₂.label_eq v (mem_faces.2 (by rw [hx]; rfl))).trans hx)⟩

theorem isFiner_of_reflTransGen {R : Set (ℕ × ℕ)} (h : Relation.ReflTransGen (IsMove R) S S') :
    IsFiner S S' := by
  induction h with
  | refl => exact .refl S
  | tail _ h ih => exact ih.trans h.isFiner

end Finer

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S Q : StratifiedComplex (HigherLabel P E) 1} {R : Set (ℕ × ℕ)} {M : Set ℕ} {a b x y w c : ℕ}

/-- The neighbours of an end of an edge after this is cut. -/
theorem isStar_starEdge (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (hab : a ≠ b)
    (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) {l l' : List ℕ} (hl : IsStar S a (l ++ b :: l')) :
    IsStar (S.starEdge a b w) a (l ++ w :: l') := by
  have hT : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have ha := (isFiner_starEdge hab he hw).subset (mem_vertices_of_mem he (by simp) : a ∈ S.vertices)
  obtain ⟨t, ht⟩ := exists_isStar hT ha
  have hb : b ∉ t := fun h => (mem_faces_starEdge.1 ((ht.2.1 b).1 h).2).1 subset_rfl
  have h := ((ht.of_starEdge_left hab he hw (ht.chain_isTri hT ha)).isRotated hS hl).map
    fun u => if u = b then w else u
  have hn := List.nodup_middle.1 hl.1
  simp only [List.nodup_cons, List.mem_append, not_or] at hn
  have hid {l : List ℕ} (hl : b ∉ l) : (l.map fun u => if u = b then w else u) = l :=
    (List.map_congr_left fun u hu => if_neg (ne_of_mem_of_not_mem hu hl)).trans l.map_id
  rw [List.map_map, List.map_append, List.map_cons, if_pos rfl, hid hn.1.1, hid hn.1.2] at h
  refine ht.of_isRotated ?_
  rwa [List.map_congr_left (g := id) fun u hu => ?_, List.map_id] at h
  have hub : u ≠ b := ne_of_mem_of_not_mem hu hb
  by_cases huw : u = w <;> simp [huw, hub]

/-- The neighbours of a third vertex before an edge is cut. -/
theorem isStar_of_starEdge (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hxy : x ≠ y) (he : {x, y} ∈ S.faces) (hw : w ∉ S.vertices) (hx : c ≠ x) (hy : c ≠ y)
    (hcw : c ≠ w) {l l' : List ℕ} (hl : IsStar (S.starEdge x y w) c (l ++ w :: l')) :
    IsStar S c (l ++ l') := by
  have hT : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge x y w) :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hxy hw he⟩ hS
  have hc : c ∈ (S.starEdge x y w).vertices :=
    mem_vertices_of_mem ((hl.2.1 w).1 (by simp)).2 (by simp)
  have hn := List.nodup_middle.1 hl.1
  simp only [List.nodup_cons, List.mem_append, not_or] at hn
  have h := hl.of_starEdge hxy he hw hx hy hcw (hl.chain_isTri hT hc)
  rwa [List.filter_append, List.filter_cons_of_neg (by simp),
    List.filter_eq_self.2 fun u hu => by simpa using ne_of_mem_of_not_mem hu hn.1.1,
    List.filter_eq_self.2 fun u hu => by simpa using ne_of_mem_of_not_mem hu hn.1.2] at h

/-- The rules for edges and tangent vectors after a move. -/
theorem IsGuided.of_isMove (h : IsGuided S R M) (hM : M ⊆ S.vertices) (hm : IsMove R S Q) :
    IsGuided Q R M := by
  obtain ⟨hab, he, hR, hw, rfl⟩ | @⟨a, b, x, y, w, c, hab, hc, hR, hw, hxy, hc', hw', hT⟩ := hm
  · exact h.starEdge hM hab he hw hR
  refine (hT ▸ h.starEdge hM hab (mem_faces.2 (by rw [hc]; rfl)) hw hR).of_starEdge hxy
    (mem_faces.2 (by rw [hc']; rfl)) hw' (fun r hr => ?_) hc'
  obtain ⟨-, c, hc⟩ := h.exists_region r hr
  have hf : {r.1, r.2} ∈ S.faces := mem_faces.2 (by rw [hc]; rfl)
  exact ⟨ne_of_mem_of_not_mem (mem_vertices_of_mem hf (by simp)) hw,
    ne_of_mem_of_not_mem (mem_vertices_of_mem hf (by simp)) hw⟩

theorem IsGuided.of_reflTransGen (h : IsGuided S R M) (hM : M ⊆ S.vertices)
    (hm : Relation.ReflTransGen (IsMove R) S Q) : IsGuided Q R M := by
  induction hm with
  | refl => exact h
  | tail hm hm' ih => exact ih.of_isMove (hM.trans (isFiner_of_reflTransGen hm).subset) hm'

/-- The diagonals of two triangles in a region can be exchanged. -/
theorem exists_isMove (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (hab : a ≠ b)
    (hx : {a, b, x} ∈ S.faces) (hy : {a, b, y} ∈ S.faces) (hxy : {x, y} ∉ S.faces)
    (hc : ∃ c, S.label {a, b} = some ⟨3, c⟩) (hR : ∀ r ∈ R, ({r.1, r.2} : Finset ℕ) ≠ {a, b}) :
    ∃ (Q : StratifiedComplex (HigherLabel P E) 1) (w : ℕ), w ∉ S.vertices ∧ w ∉ Q.vertices ∧
      Q.starEdge x y w = S.starEdge a b w ∧ IsMove R S Q ∧ ∃ c, Q.label {x, y} = some ⟨3, c⟩ := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
  have hne : x ≠ y := by
    rintro rfl
    exact hxy (by rw [Finset.pair_eq_singleton]; exact mem_vertices_of_mem hx (by simp))
  obtain ⟨Q, hwQ, hQ, hT⟩ : ∃ Q : StratifiedComplex (HigherLabel P E) 1, w ∉ Q.vertices ∧
      ({x, y} : Finset ℕ) ∈ Q.faces ∧ Q.starEdge x y w = S.starEdge a b w :=
    exists_diagonal_exchange (D := higherData P E) hS hab hx hy hxy hc hw
  have hl : Q.label {x, y} = some ⟨3, c⟩ := by
    rw [← label_starEdge_new hne, hT, label_starEdge_new hab, hc]
  exact ⟨Q, w, hw, hwQ, hT, .exchange hab hc hR hw hne hl hwQ hT, c, hl⟩

/-- A neighbour of a vertex in a region is cut off. -/
theorem exists_isMove_of_star {l l' : List ℕ}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hc : ∃ r, S.label {c} = some ⟨3, r⟩) (hl : IsStar S c (l ++ x :: b :: y :: l'))
    (hxy : {x, y} ∉ S.faces)
    (hR : ∀ r ∈ R, ({r.1, r.2} : Finset ℕ) ≠ {c, b}) :
    ∃ Q, IsMove R S Q ∧ IsStar Q c (l ++ x :: y :: l') ∧ (∃ r, Q.label {x, y} = some ⟨3, r⟩) ∧
      ∀ s ∈ Q.faces, ¬ {x, y} ⊆ s → s ∈ S.faces := by
  have hm (u : ℕ) (hu : u ∈ [x, b, y]) : c ≠ u ∧ {c, u} ∈ S.faces :=
    ((hl.2.1 u).1 (by simp only [List.mem_cons, List.not_mem_nil] at hu; grind)).imp_left Ne.symm
  have hch : [x, b, y].IsChain fun u w => {c, u, w} ∈ S.faces :=
    List.IsChain.infix ((chain_coe_iff.1 hl.2.2).1.imp fun _ _ h => h.1) ⟨l, l', by simp⟩
  rw [List.isChain_cons_cons, List.isChain_pair] at hch
  have hb := hm b (by simp)
  obtain ⟨Q, w, hw, hwQ, hT, h₁, h₃⟩ := exists_isMove hS hb.1 (Finset.pair_comm x b ▸ hch.1) hch.2
    hxy (Finset.pair_comm b c ▸ exists_label_pair hS (Finset.pair_comm c b ▸ hb.2) hc) hR
  have hQ : {x, y} ∈ Q.faces := by
    obtain ⟨r, hr⟩ := h₃
    exact mem_faces.2 (by rw [hr]; rfl)
  have hne : x ≠ y := by
    have := hl.1.of_append_right
    simp only [List.nodup_cons, List.mem_cons] at this
    tauto
  have hstar := isStar_starEdge hS hb.1 hb.2 hw (l := l ++ [x]) (l' := y :: l') (by simpa using hl)
  rw [← hT] at hstar
  have hcw : c ≠ w := by
    rintro rfl
    exact hw (mem_vertices_of_mem hb.2 (by simp))
  refine ⟨Q, h₁, ?_, h₃, fun s hs h => ?_⟩
  · simpa using isStar_of_starEdge (h₁.isFiner.isDefectSphere hS) hne hQ hwQ (hm x (by simp)).1
      (hm y (by simp)).1 hcw hstar
  · have hws := notMem_of_mem_faces hwQ hs
    have h := mem_faces_starEdge.2 ⟨h, (starParent_of_notMem hws).symm ▸ hs⟩
    rw [hT] at h
    exact starParent_of_notMem hws ▸ (mem_faces_starEdge.1 h).2

/-- Edges at `c` are exchanged until only `m` lies between `p` and `q`. -/
theorem exists_shortcut_of_star {p q m : ℕ} {A B : List ℕ}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hc : ∃ r, S.label {c} = some ⟨3, r⟩) (hl : IsStar S c (p :: m :: (A ++ q :: B)))
    (hR : ∀ r ∈ R, ∀ u, ({r.1, r.2} : Finset ℕ) = {c, u} → u = p ∨ u = q)
    (hpq : {p, q} ∉ S.faces) (hm : ∀ u ∈ (A ++ [q]).tail, {m, u} ∉ S.faces) :
    ∃ Q, Relation.ReflTransGen (IsMove R) S Q ∧ {p, q, c} ∈ Q.faces ∧
      ∃ r, Q.label {p, q} = some ⟨3, r⟩ := by
  have hcp {u : ℕ} (hp : u ≠ p) (hq : u ≠ q) (r) (hr : r ∈ R) :
      ({r.1, r.2} : Finset ℕ) ≠ {c, u} := fun e => (hR r hr u e).elim hp hq
  induction A generalizing S with
  | nil =>
    have hn : p ≠ m ∧ m ≠ q := by
      have := hl.1
      simp only [List.nil_append, List.nodup_cons, List.mem_cons] at this
      tauto
    obtain ⟨Q, h₁, h₃, h₄, -⟩ := exists_isMove_of_star hS hc (l := []) hl hpq (hcp hn.1.symm hn.2)
    refine ⟨Q, .single h₁, ?_, h₄⟩
    have := (List.isChain_cons_cons.1 (chain_coe_iff.1 h₃.2.2).1).1.1
    rwa [Finset.insert_comm, Finset.pair_comm c q] at this
  | cons z A ih =>
    obtain ⟨u, l, l', hu, hl'⟩ : ∃ u l l', A ++ q :: B = u :: l ∧ A ++ [q] = u :: l' := by
      cases A with
      | nil => exact ⟨q, B, [], rfl, rfl⟩
      | cons a A => exact ⟨a, _, _, rfl, rfl⟩
    have hn : (p :: m :: z :: A ++ [q]).Nodup := hl.1.sublist (by simp)
    rw [List.cons_append, List.cons_append, List.cons_append, hl'] at hn
    have hq : q ∈ u :: l' := hl' ▸ by simp
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn hq
    rw [List.cons_append, hu] at hl
    rw [List.cons_append, List.tail_cons, hl'] at hm
    obtain ⟨Q, h₁, h₃, -, h₄⟩ := exists_isMove_of_star hS hc (l := [p]) hl (hm u (by simp))
      (hcp (by grind) (by grind))
    have hcQ : ∃ r, Q.label {c} = some ⟨3, r⟩ := by
      obtain ⟨r, hr⟩ := hc
      exact ⟨r, (h₁.isFiner.label_eq c (mem_faces.2 (by rw [hr]; rfl))).trans hr⟩
    obtain ⟨Q', h₁', h⟩ := ih (h₁.isFiner.isDefectSphere hS) hcQ (hu ▸ h₃)
      (fun hf => hpq (h₄ _ hf fun h => by
        have := h (Finset.mem_insert_self m _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        grind)) fun v hv hf => by
        rw [hl', List.tail_cons] at hv
        refine hm v (List.mem_cons_of_mem u hv) (h₄ _ hf fun h => ?_)
        have := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        grind
    exact ⟨Q', .head h₁ h₁', h⟩

/-- Two neighbours of a vertex in a region without a common edge can be joined along this vertex. -/
theorem exists_shortcut_of_notMem {p q : ℕ}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hc : ∃ r, S.label {c} = some ⟨3, r⟩) (hp : {c, p} ∈ S.faces) (hq : {c, q} ∈ S.faces)
    (hn : [c, p, q].Nodup)
    (hR : ∀ r ∈ R, ∀ u, ({r.1, r.2} : Finset ℕ) = {c, u} → u = p ∨ u = q)
    (hpq : {p, q} ∉ S.faces) : ∃ Q, Relation.ReflTransGen (IsMove R) S Q ∧ {p, q, c} ∈ Q.faces ∧
      ∃ r, Q.label {p, q} = some ⟨3, r⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hcV : c ∈ S.vertices := mem_vertices_of_mem hp (by simp)
  obtain ⟨m, hm⟩ := S.finite_vertices.exists_notMem
  obtain ⟨t, ht⟩ := exists_isStar hS hcV
  obtain ⟨l, l', rfl⟩ := List.append_of_mem ((ht.2.1 p).2 ⟨Ne.symm hn.1.1, hp⟩)
  replace ht := ht.of_isRotated (List.isRotated_append (l := l) (l' := p :: l'))
  have hql := (ht.2.1 q).2 ⟨Ne.symm hn.1.2, hq⟩
  rw [List.cons_append] at ht hql
  obtain ⟨A, B, hA⟩ := List.append_of_mem ((List.mem_cons.1 hql).resolve_left (Ne.symm hn.2.1))
  rw [hA] at ht
  cases A with
  | nil =>
    have := (List.isChain_cons_cons.1 (chain_coe_iff.1 ht.2.2).1).1.1
    exact absurd (S.isSome_of_subset this (Finset.subset_insert c _) (by simp)) hpq
  | cons a A =>
    have hn' : (p :: a :: A ++ [q]).Nodup := ht.1.sublist (by simp)
    have ha := (ht.2.1 a).1 (by simp)
    have h₁ : IsMove R S (S.starEdge c a m) := .cut (Ne.symm ha.1) ha.2 (fun r hr e =>
      (hR r hr a e).elim (by grind) (by grind)) hm rfl
    rw [List.cons_append] at ht
    have hmV {u : ℕ} (hu : {c, u} ∈ S.faces) : m ≠ u := by
      rintro rfl
      exact hm (mem_vertices_of_mem hu (by simp))
    have hmf (u) (hu : u ∈ (A ++ [q]).tail) : {m, u} ∉ (S.starEdge c a m).faces := fun hf => by
      have hu' := List.mem_cons_of_mem p (List.mem_cons_of_mem a (List.mem_of_mem_tail hu))
      have hcu := (ht.2.1 u).1
        ((List.cons_sublist_cons.2 (List.cons_sublist_cons.2 (by simp))).subset hu')
      have hf := (mem_faces_starEdge.1 hf).2
      rw [starParent, if_pos (by simp), Finset.erase_insert (by simpa using hmV hcu.2),
        Finset.singleton_union, Finset.insert_comm, Finset.pair_comm] at hf
      have hl := ht.of_isRotated (List.isRotated_append (l := [p]))
      have hau : a ≠ u := by
        rintro rfl
        have := (List.nodup_cons.1 hn'.of_cons).1
        exact this (List.mem_of_mem_tail hu)
      obtain ⟨l, hl | hl⟩ := eq_cons_or_concat hS hl
        (by simp [Ne.symm ha.1, Ne.symm hcu.1, hau]) hf
      · cases A <;> simp_all
      · obtain rfl : p = u := by simpa using List.append_inj_right' hl rfl
        exact (List.nodup_cons.1 hn').1 (List.mem_cons_of_mem a (List.mem_of_mem_tail hu))
    have hpq' : {p, q} ∉ (S.starEdge c a m).faces := fun hf => by
      have hf := (mem_faces_starEdge.1 hf).2
      rw [starParent_of_notMem (by simpa using ⟨hmV hp, hmV hq⟩)] at hf
      exact hpq hf
    obtain ⟨Q, h₂, h⟩ := exists_shortcut_of_star (h₁.isFiner.isDefectSphere hS)
      (h₁.isFiner.label_eq c hcV ▸ hc) (A := A) (B := B) (q := q) (p := p) (c := c)
      (isStar_starEdge hS (Ne.symm ha.1) ha.2 hm (l := [p]) ht) hR hpq' hmf
    exact ⟨Q, .head h₁ h₂, h⟩

/-- Two neighbours of a vertex in a region can be joined along this vertex. -/
theorem exists_shortcut {p q : ℕ} (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hc : ∃ r, S.label {c} = some ⟨3, r⟩) (hp : {c, p} ∈ S.faces) (hq : {c, q} ∈ S.faces)
    (hn : [c, p, q].Nodup) (hR : ∀ r ∈ R, ∀ u, ({r.1, r.2} : Finset ℕ) = {c, u} → u = p ∨ u = q)
    (hpq : ∀ r ∈ R, ({r.1, r.2} : Finset ℕ) ≠ {p, q}) :
    ∃ Q, Relation.ReflTransGen (IsMove R) S Q ∧ {p, q, c} ∈ Q.faces ∧
      ∃ r, Q.label {p, q} = some ⟨3, r⟩ := by
  by_cases hf : {p, q} ∈ S.faces
  · obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
    have hne : p ≠ q := by simpa using hn.of_cons
    have h₁ : IsMove R S (S.starEdge p q w) := .cut hne hf hpq hw rfl
    have hold {u : ℕ} (h : ({c, u} : Finset ℕ) ∈ S.faces) :
        ({c, u} : Finset ℕ) ∈ (S.starEdge p q w).faces := by
      refine mem_faces_starEdge.2 ⟨fun h => ?_,
        (starParent_of_notMem (notMem_of_mem_faces hw h)).symm ▸ h⟩
      have h₁ := h (Finset.mem_insert_self p _)
      have h₂ := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      grind
    obtain ⟨Q, h₂, h⟩ := exists_shortcut_of_notMem (h₁.isFiner.isDefectSphere hS)
      (h₁.isFiner.label_eq c (mem_vertices_of_mem hp (by simp)) ▸ hc) (hold hp) (hold hq) hn hR
      fun h => (mem_faces_starEdge.1 h).1 subset_rfl
    exact ⟨Q, .head h₁ h₂, h⟩
  · exact exists_shortcut_of_notMem hS hc hp hq hn hR hf

end Supplements

end
