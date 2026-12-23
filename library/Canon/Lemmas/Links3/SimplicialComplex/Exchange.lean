/-
Stellar exchanges: the inverse exchange, and the exchange as a subdivision followed by an inverse
subdivision.
-/
import Canon.Lemmas.Links3.SimplicialComplex.Join
import Canon.Published3.SimplicialComplex.StellarExchange
import Canon.SimplicialComplex.Stellar

/-!
# Facts about stellar exchanges
-/

namespace Published3

variable {V : Type*}

/-- A point is a vertex of a complex if and only if it lies in one of the simplices. -/
theorem mem_vertices_iff {K : PreAbstractSimplicialComplex V} {v : V} :
    v ∈ K.vertices ↔ ∃ s ∈ K.faces, v ∈ s :=
  ⟨fun h => ⟨{v}, h, Finset.mem_singleton_self v⟩, fun ⟨_, hs, hv⟩ =>
    (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩

/-- Every simplex of a complex without vertices in `B` is disjoint from `B`. -/
theorem disjoint_of_mem_faces {L : PreAbstractSimplicialComplex V} {B t : Finset V}
    (h : Disjoint L.vertices B) (ht : t ∈ L.faces) : Disjoint t B :=
  Finset.disjoint_left.2 fun _ hx hB =>
    Set.disjoint_left.1 h (mem_vertices_iff.2 ⟨t, ht, hx⟩) (Finset.mem_coe.2 hB)

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V} {A B : Finset V}

/-- A set `t` disjoint from `A` forms with it a simplex of `K`, for a simplex `A`, exactly when it
is empty or a simplex of the link. -/
theorem eq_empty_or_mem_link_iff (hA : A ∈ K.faces) {t : Finset V} (h : Disjoint t A) :
    t = ∅ ∨ t ∈ (K.link A).faces ↔ A ∪ t ∈ K.faces := by
  rcases t.eq_empty_or_nonempty with rfl | hn
  · simpa using hA
  · simp [PreAbstractSimplicialComplex.link, hn, h, hn.ne_empty, Finset.union_comm]

/-- The simplices of the join `∂B * L`, for a complex `L` without vertices in `B`: a set belongs to
it when it does not contain `B` and its part outside `B` is empty or a simplex of `L`. -/
theorem mem_join_simplexBoundary_iff {L : PreAbstractSimplicialComplex V} (hB : B.Nonempty)
    (hL : Disjoint L.vertices B) {t : Finset V} (ht : t.Nonempty) :
    t ∈ (join (simplexBoundary B) L).faces ↔ ¬ B ⊆ t ∧ (t \ B = ∅ ∨ t \ B ∈ L.faces) := by
  constructor
  · rintro ((h | h) | ⟨b, hb, l, hl, rfl⟩)
    · exact ⟨h.2.2, Or.inl (Finset.sdiff_eq_empty_iff_subset.2 h.2.1)⟩
    · have hd := disjoint_of_mem_faces hL h
      refine ⟨fun hBt => ?_, Or.inr ?_⟩
      · obtain ⟨x, hx⟩ := hB
        exact Finset.disjoint_left.1 hd (hBt hx) hx
      · rwa [Finset.sdiff_eq_self_of_disjoint hd]
    · have hd := disjoint_of_mem_faces hL hl
      refine ⟨fun h => hb.2.2 fun x hx => ?_, Or.inr ?_⟩
      · exact (Finset.mem_union.1 (h hx)).resolve_right fun h' => Finset.disjoint_left.1 hd h' hx
      · rwa [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hb.2.1,
          Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hd]
  · rintro ⟨h, h'⟩
    have hu : t = t ∩ B ∪ t \ B := by rw [Finset.union_comm, Finset.sdiff_union_inter]
    have hs : t ∩ B ⊂ B := ⟨Finset.inter_subset_right, fun h'' => h fun x hx =>
      (Finset.mem_inter.1 (h'' hx)).1⟩
    rcases (t ∩ B).eq_empty_or_nonempty with h1 | h1
    · rw [h1, Finset.empty_union] at hu
      rcases h' with h' | h'
      · exact absurd (hu.trans h') ht.ne_empty
      · exact Or.inl (Or.inr (hu ▸ h'))
    · rcases h' with h' | h'
      · rw [h', Finset.union_empty] at hu
        rw [hu]
        exact Or.inl (Or.inl ⟨h1, hs⟩)
      · exact Or.inr ⟨_, ⟨h1, hs⟩, _, h', hu⟩

/-- The vertices of `A` and `B` are different if the exchange `κ(A, B)` can be made. -/
theorem IsExchangePair.disjoint (h : IsExchangePair K A B) : Disjoint A B := by
  obtain ⟨L, hL, hK⟩ := h.exists_link_eq
  rw [Finset.disjoint_left]
  intro x hxA hxB
  by_cases hx : B = {x}
  · exact h.notMem (hx ▸ (K.isRelLowerSet_faces h.mem).2 (Finset.singleton_subset_iff.2 hxA)
      (Finset.singleton_nonempty x))
  · have : {x} ∈ (K.link A).faces := by
      rw [hK]
      exact Or.inl (Or.inl ⟨Finset.singleton_nonempty x,
        (Finset.singleton_subset_iff.2 hxB).ssubset_of_ne (Ne.symm hx)⟩)
    exact Finset.disjoint_left.1 this.2.1 (Finset.mem_singleton_self x) hxA

/-- Exchange pairs without joins: a set `t` disjoint from the simplex `A` forms a simplex with it
exactly when it does not contain `B` and its part outside `B` forms a simplex with `A`. -/
theorem isExchangePair_iff :
    IsExchangePair K A B ↔ A ∈ K.faces ∧ B.Nonempty ∧ B ∉ K.faces ∧ Disjoint A B ∧
      ∀ t, Disjoint t A → (A ∪ t ∈ K.faces ↔ ¬ B ⊆ t ∧ A ∪ t \ B ∈ K.faces) := by
  constructor
  · intro h
    refine ⟨h.mem, h.nonempty, h.notMem, h.disjoint, fun t ht => ?_⟩
    obtain ⟨L, hL, hK⟩ := h.exists_link_eq
    have hd : Disjoint (t \ B) A := ht.mono_left Finset.sdiff_subset
    rw [← eq_empty_or_mem_link_iff h.mem ht, ← eq_empty_or_mem_link_iff h.mem hd, hK]
    rcases t.eq_empty_or_nonempty with rfl | hn
    · simpa using h.nonempty.ne_empty
    · rw [mem_join_simplexBoundary_iff h.nonempty hL hn]
      rcases (t \ B).eq_empty_or_nonempty with h0 | h0
      · simp [hn.ne_empty, h0]
      · have : ¬ B ⊆ t \ B := fun hB => by
          obtain ⟨x, hx⟩ := h.nonempty
          exact (Finset.mem_sdiff.1 (hB hx)).2 hx
        rw [mem_join_simplexBoundary_iff h.nonempty hL h0]
        simp [hn.ne_empty, h0.ne_empty, this]
  · rintro ⟨hA, hB, hB', hd, h⟩
    let L : PreAbstractSimplicialComplex V :=
      { faces := {t | t ∈ (K.link A).faces ∧ Disjoint t B}
        isRelLowerSet_faces := fun t ht => ⟨ht.1.1, fun u hu hn =>
          ⟨((K.link A).isRelLowerSet_faces ht.1).2 hu hn, ht.2.mono_left hu⟩⟩ }
    have hL : Disjoint L.vertices B := Set.disjoint_left.2 fun x hx hxB =>
      Finset.disjoint_left.1 hx.2 (Finset.mem_singleton_self x) hxB
    have hs (t : Finset V) : t \ B ∈ L.faces ↔ t \ B ∈ (K.link A).faces :=
      ⟨fun h => h.1, fun h => ⟨h, Finset.sdiff_disjoint⟩⟩
    refine ⟨hA, hB, hB', L, hL, PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)⟩
    rcases t.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun h => absurd h.1 Finset.not_nonempty_empty, fun h =>
        absurd ((join _ L).isRelLowerSet_faces h).1 Finset.not_nonempty_empty⟩
    rw [mem_join_simplexBoundary_iff hB hL hn, hs]
    by_cases ht : Disjoint t A
    · have h1 := eq_empty_or_mem_link_iff hA ht
      rw [or_iff_right hn.ne_empty] at h1
      rw [h1, h t ht, eq_empty_or_mem_link_iff hA (ht.mono_left Finset.sdiff_subset)]
    · refine iff_of_false (fun h' => ht h'.2.1) fun h' => ht ?_
      have h2 : Disjoint (t \ B) A := by
        rcases h'.2 with h2 | h2
        · rw [h2]
          exact Finset.disjoint_empty_left A
        · exact h2.2.1
      rw [← Finset.sdiff_union_inter t B, Finset.disjoint_union_left]
      exact ⟨h2, hd.symm.mono_left Finset.inter_subset_right⟩

/-- For an exchange pair any set `t` forms a simplex with `A` exactly when it does not contain `B`
and its part outside `A ∪ B` forms a simplex with `A`. -/
theorem IsExchangePair.union_mem_iff (h : IsExchangePair K A B) (t : Finset V) :
    A ∪ t ∈ K.faces ↔ ¬ B ⊆ t ∧ A ∪ t \ (A ∪ B) ∈ K.faces := by
  have h1 := (isExchangePair_iff.1 h).2.2.2.2 (t \ A) Finset.sdiff_disjoint
  have h2 : B ⊆ t \ A ↔ B ⊆ t := by
    rw [Finset.subset_sdiff, and_iff_left h.disjoint.symm]
  rwa [Finset.union_sdiff_self_eq_union, h2, sdiff_sdiff_left] at h1

/-- A simplex of a complex after an exchange that contains `B`. -/
theorem IsExchangePair.union_mem_exchange_iff (h : IsExchangePair K A B) (t : Finset V) :
    B ∪ t ∈ (exchange K A B).faces ↔ ¬ A ⊆ t ∧ A ∪ t \ (A ∪ B) ∈ K.faces := by
  have h1 : A ⊆ B ∪ t ↔ A ⊆ t := by
    refine ⟨fun h' x hx => (Finset.mem_union.1 (h' hx)).resolve_left fun hB =>
      Finset.disjoint_left.1 h.disjoint hx hB, fun h' => h'.trans Finset.subset_union_right⟩
  have h2 : (B ∪ t) \ (A ∪ B) = t \ (A ∪ B) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have h3 : B ∪ t ∉ K.faces := fun h' => h.notMem
    ((K.isRelLowerSet_faces h').2 Finset.subset_union_left h.nonempty)
  simp only [exchange, Set.mem_union, Set.mem_ofPred_eq, h1, h2, h3, false_and, false_or,
    h.nonempty.mono Finset.subset_union_left, true_and]

/-- The simplices of a complex after an exchange that do not contain `B` are those simplices of the
complex before it that do not contain `A`. -/
theorem IsExchangePair.mem_exchange_iff (h : IsExchangePair K A B) (t : Finset V) (ht : ¬ B ⊆ t) :
    t ∈ (exchange K A B).faces ↔ t ∈ K.faces ∧ ¬ A ⊆ t := by
  constructor
  · rintro (h' | ⟨hn, hA, h'⟩)
    · exact h'
    · exact ⟨(K.isRelLowerSet_faces ((h.union_mem_iff t).2 ⟨ht, h'⟩)).2
        Finset.subset_union_right hn, hA⟩
  · exact fun h' => Or.inl h'

/-- An exchange `κ(A, B)` can be undone by the exchange `κ(B, A)`. -/
theorem IsExchangePair.symm (h : IsExchangePair K A B) : IsExchangePair (exchange K A B) B A := by
  have hA := (K.isRelLowerSet_faces h.mem).1
  have hB := h.union_mem_exchange_iff
  refine isExchangePair_iff.2 ⟨?_, hA, ?_, h.disjoint.symm, fun t ht => ?_⟩
  · have := (hB ∅).2 ⟨fun h' => hA.ne_empty (Finset.subset_empty.1 h'), by simpa using h.mem⟩
    rwa [Finset.union_empty] at this
  · rintro (h' | h')
    · exact h'.2 le_rfl
    · exact h'.2.1 le_rfl
  · have h1 : ¬ A ⊆ t \ A := fun h' => by
      obtain ⟨x, hx⟩ := hA
      exact (Finset.mem_sdiff.1 (h' hx)).2 hx
    rw [hB, hB, sdiff_sdiff_left, Finset.sup_eq_union, Finset.union_left_idem]
    simp [h1]

/-- The exchange `κ(B, A)` gives back the complex before the exchange `κ(A, B)`. -/
theorem IsExchangePair.exchange_exchange (h : IsExchangePair K A B) :
    exchange (exchange K A B) B A = K := by
  have hA := (K.isRelLowerSet_faces h.mem).1
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  have h1 : ¬ A ⊆ t \ (A ∪ B) := fun h' => by
    obtain ⟨x, hx⟩ := hA
    exact (Finset.mem_sdiff.1 (h' hx)).2 (Finset.mem_union_left _ hx)
  have h2 := h.union_mem_exchange_iff (t \ (A ∪ B))
  rw [sdiff_sdiff_left, sup_idem] at h2
  by_cases hB : B ⊆ t
  · refine iff_of_false ?_ fun h' => h.notMem ((K.isRelLowerSet_faces h').2 hB h.nonempty)
    rintro (h' | h')
    · exact h'.2 hB
    · exact h'.2.1 hB
  · have h3 : t ∈ (exchange (exchange K A B) B A).faces ↔
        (t ∈ K.faces ∧ ¬ A ⊆ t) ∨ t.Nonempty ∧ A ∪ t ∈ K.faces := by
      rw [h.union_mem_iff t, ← h.mem_exchange_iff t hB]
      simp only [exchange, Set.mem_union, Set.mem_ofPred_eq, hB, not_false_eq_true, and_true,
        true_and]
      rw [Finset.union_comm B A]
      exact or_congr Iff.rfl (and_congr Iff.rfl (h2.trans (and_iff_right h1)))
    rw [h3]
    constructor
    · rintro (h' | h')
      · exact h'.1
      · exact (K.isRelLowerSet_faces h'.2).2 Finset.subset_union_right h'.1
    · intro h'
      by_cases hAt : A ⊆ t
      · exact Or.inr ⟨(K.isRelLowerSet_faces h').1, by rwa [Finset.union_eq_right.2 hAt]⟩
      · exact Or.inl ⟨h', hAt⟩

/-- An exchange is a stellar subdivision followed by the inverse of one: before and after the
exchange `κ(A, B)` the complexes have the same subdivision with a new vertex `a`, at `A` and at `B`.
-/
theorem IsExchangePair.stellarSubdivisionB_eq (h : IsExchangePair K A B) (a : V) :
    K.stellarSubdivisionB A a = (exchange K A B).stellarSubdivisionB B a := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  have h1 : t ∈ K.faces ∧ ¬ A ⊆ t ↔ t ∈ (exchange K A B).faces ∧ ¬ B ⊆ t := by
    constructor
    · intro h'
      have hB : ¬ B ⊆ t := fun hB => h.notMem ((K.isRelLowerSet_faces h'.1).2 hB h.nonempty)
      exact ⟨(h.mem_exchange_iff t hB).2 h', hB⟩
    · exact fun h' => (h.mem_exchange_iff t h'.2).1 h'.1
  have h2 : ¬ A ⊆ t.erase a ∧ t.erase a ∪ A ∈ K.faces ↔
      ¬ B ⊆ t.erase a ∧ t.erase a ∪ B ∈ (exchange K A B).faces := by
    rw [Finset.union_comm _ A, Finset.union_comm _ B, h.union_mem_iff, h.union_mem_exchange_iff]
    tauto
  simp only [PreAbstractSimplicialComplex.stellarSubdivisionB, Set.mem_union, Set.mem_ofPred_eq, h1,
    h2]

/-- The exchange `κ(A, {b})` can be made if `b` is a new vertex. -/
theorem isExchangePair_singleton (hA : A ∈ K.faces) {b : V} (hb : b ∉ K.vertices) :
    IsExchangePair K A {b} := by
  have hb' (t : Finset V) (ht : t ∈ K.faces) : b ∉ t := fun h => hb (mem_vertices_iff.2 ⟨t, ht, h⟩)
  refine isExchangePair_iff.2 ⟨hA, Finset.singleton_nonempty b, hb,
    Finset.disjoint_singleton_right.2 (hb' A hA), fun t _ => ?_⟩
  rw [Finset.singleton_subset_iff]
  constructor
  · intro h
    have : b ∉ t := fun h' => hb' _ h (Finset.mem_union_right A h')
    exact ⟨this, by rwa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem this]⟩
  · rintro ⟨h, h'⟩
    rwa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h] at h'

/-- The exchange `κ(A, {b})` with a new vertex `b` is the stellar subdivision at `A`. -/
theorem exchange_singleton (hA : A ∈ K.faces) {b : V} (hb : b ∉ K.vertices) :
    exchange K A {b} = K.stellarSubdivisionB A b := by
  have h := isExchangePair_singleton hA hb
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  by_cases hbt : b ∈ t
  · have h1 := h.union_mem_exchange_iff (t.erase b)
    have h2 := h.union_mem_iff (t.erase b)
    rw [← Finset.insert_eq, Finset.insert_erase hbt] at h1
    rw [h1]
    have h3 : t ∉ K.faces := fun h' => hb (mem_vertices_iff.2 ⟨t, h', hbt⟩)
    simp [PreAbstractSimplicialComplex.stellarSubdivisionB, h3, hbt, Finset.union_comm _ A, h2]
  · rw [h.mem_exchange_iff t (by rwa [Finset.singleton_subset_iff])]
    simp [PreAbstractSimplicialComplex.stellarSubdivisionB, hbt]

/-- A bistellar move is a stellar exchange. -/
theorem IsBistellarPair.isExchangePair {n : ℕ} (h : IsBistellarPair n K A B) :
    IsExchangePair K A B :=
  ⟨h.mem, h.nonempty, h.notMem, ⊥,
    by simp [PreAbstractSimplicialComplex.vertices, Bot.bot],
    h.link_eq.trans (PreAbstractSimplicialComplex.ext (by simp [join, Bot.bot]))⟩

/-- After the exchange `κ(A, B)` with link `∂B` the new simplices are the nonempty sets of vertices
of `A` and `B` that do not contain `A`. -/
theorem IsBistellarPair.exchange_eq {n : ℕ} (h : IsBistellarPair n K A B) :
    exchange K A B = K.bistellarFlip A B := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => or_congr Iff.rfl
    (and_congr_right fun _ => and_comm.trans (and_congr_left fun _ => ?_)))
  rw [← eq_empty_or_mem_link_iff h.mem (Finset.sdiff_disjoint.mono_right Finset.subset_union_left),
    h.link_eq, ← Finset.sdiff_eq_empty_iff_subset, or_iff_left]
  rintro ⟨⟨x, hx⟩, h'⟩
  exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_right A (h'.1 hx))

/-- One complex arises from another by a bistellar move of dimension `n` exactly when it arises by
an exchange of a bistellar pair. -/
theorem isBistellarMoveOfDim_iff {n : ℕ} {L : PreAbstractSimplicialComplex V} :
    K.IsBistellarMoveOfDim n L ↔ ∃ A B, IsBistellarPair n K A B ∧ L = exchange K A B := by
  constructor
  · rintro ⟨A, B, hA, hB, hd, hB', hl, hc, rfl⟩
    have h : IsBistellarPair n K A B := ⟨hA, hB, hB', PreAbstractSimplicialComplex.ext hl, hc⟩
    exact ⟨A, B, h, h.exchange_eq.symm⟩
  · rintro ⟨A, B, h, rfl⟩
    exact ⟨A, B, h.mem, h.nonempty, h.isExchangePair.disjoint, h.notMem, by rw [h.link_eq]; rfl,
      h.card_add_card, h.exchange_eq⟩

/-- After an exchange a finite complex is finite. -/
theorem finite_exchange (hK : K.faces.Finite) : (exchange K A B).faces.Finite := by
  have hv : K.vertices.Finite := (hK.biUnion fun t _ => t.finite_toSet).subset fun v hv => by
    obtain ⟨s, hs, hv⟩ := mem_vertices_iff.1 hv
    exact Set.mem_biUnion hs hv
  refine (hv.toFinset ∪ (A ∪ B)).powerset.finite_toSet.subset ?_
  rintro t ht
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => ?_)
  rcases ht with ht | ht
  · exact Finset.mem_union_left _ (hv.mem_toFinset.2 (mem_vertices_iff.2 ⟨t, ht.1, hx⟩))
  · by_cases hx' : x ∈ A ∪ B
    · exact Finset.mem_union_right _ hx'
    · exact Finset.mem_union_left _ (hv.mem_toFinset.2 (mem_vertices_iff.2
        ⟨_, ht.2.2, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)⟩))

end Published3
