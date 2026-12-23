/-
Collapsing a contractible subgraph edge by edge.
-/
import Canon.Lemmas.Surface.FatGraph.ChainCount
import Canon.Lemmas.Surface.FatGraph.Contract.Homotopy
import Canon.Lemmas.Surface.FatGraph.Contract.InsertRealised
import Canon.Lemmas.Surface.FatGraph.RealisedComp

/-!
# Collapsing a forest

A contractible subgraph `A` of a connected fat graph which is not everything is collapsed edge by
edge: there is a graph on the other darts with a realised map `q` to the given one which only
inserts darts of `A`, and every fat map with a letter off `A` in each image factors through `q`,
up to homotopy of blow-ups, by deleting the darts of `A`.

## Main results

* `Surface.FatGraph.IsContractible.exists_isCollapsibleEdge`: such a subgraph has an edge which
  can be collapsed.
* `Surface.FatGraph.IsContractible.collapseEdge`: it stays contractible.
* `Surface.FatGraph.exists_nextContraction`, `Surface.FatGraph.exists_contraction`: the collapse.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

/-- Deleting the edge and inserting it again gives a map with homotopic blow-up. -/
theorem FatMap.IsBlowUpSpaceMap.homotopic_collapseEdge {K : FatGraph} {g : FatMap K G}
    (he : G.IsCollapsibleEdge e) (hne : ∀ d, ∃ x ∈ g.word d, ¬ G.OnEdge e x)
    {Q : C((G.collapseEdge he).blowUp.Space, G.blowUp.Space)}
    {P : C(K.blowUp.Space, (G.collapseEdge he).blowUp.Space)}
    {M : C(K.blowUp.Space, G.blowUp.Space)} (hQ : (collapseInsert he).IsBlowUpSpaceMap Q)
    (hP : (g.collapseEdge he hne).IsBlowUpSpaceMap P) (hM : g.IsBlowUpSpaceMap M) :
    M.Homotopic (Q.comp P) := by
  obtain ⟨hb, hhw, hhb, hP⟩ := hP
  obtain ⟨qb, hqw, hqb, hQ⟩ := hQ
  obtain ⟨gb, hgw, hgb, hM⟩ := hM
  obtain ⟨N, hN⟩ := (qb.comp hb).exists_isSpaceMap
  exact ((g.homotopic_collapseEdge he hne hgw hgb hqw hqb hhw hhb).isSpaceMap hM hN).trans
    (WalkMap.homotopic_comp (g := hb) (g' := qb) (w := qb.comp hb)
      (fun _ => SameVertex.refl _ _) (fun _ => Relation.EqvGen.refl _) hP hQ hN)

/-- The reduced path has no other darts. -/
theorem mem_of_mem_reduce {l : List G.Dart} {x : G.Dart} (h : x ∈ G.reduce l) : x ∈ l := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [reduce_cons] at h
    have hsub : x = a ∨ x ∈ G.reduce l := by
      cases hl : G.reduce l with
      | nil =>
        rw [hl] at h
        exact Or.inl (List.mem_singleton.1 h)
      | cons b m =>
        rw [hl, push] at h
        split_ifs at h
        · exact Or.inr (List.mem_cons_of_mem b h)
        · exact List.mem_cons.1 h
    exact List.mem_cons.2 (hsub.imp_right ih)

/-- Deleting the darts of an edge keeps paths equivalent up to backtracks. -/
theorem pathEquiv_keptWord (he : G.IsCollapsibleEdge e) {l l' : List G.Dart}
    (h : G.PathEquiv l l') : (G.collapseEdge he).PathEquiv (keptWord he l) (keptWord he l') := by
  refine PathEquiv.map (keptWord he) ?_ h
  rintro _ _ ⟨p, q, a⟩
  by_cases ha : G.OnEdge e a
  · have hτ : G.OnEdge e (G.τ a) := ha.τ
    exact PathEquiv.of_eq (by simp [keptWord, ha, hτ])
  · have hτ : ¬ G.OnEdge e (G.τ a) := fun k => ha (onEdge_τ_iff.1 k)
    refine (Cancels.pathEquiv ?_)
    simpa [keptWord, ha, hτ] using
      Cancels.intro (G := G.collapseEdge he) (keptWord he p) (keptWord he q) ⟨a, ha⟩

/-- Insertion and deletion of the edge give back the dart. -/
theorem filter_insertWord {A : Set G.Dart} (hA : G.IsSubgraph A) (heA : e ∈ A) (d : G.Dart) :
    (G.insertWord e d).filter (fun x => x ∉ A) = [d].filter (fun x => x ∉ A) := by
  have hτ : G.τ e ∈ A := hA e heA
  simp only [insertWord, insertPre, List.filter_append, List.filter_cons]
  split_ifs <;> simp_all [revWalk, G.τ_τ]

/-- Inserting the edge adds only darts of the subgraph. -/
theorem filter_flatMap_insertWord (he : G.IsCollapsibleEdge e) {A : Set G.Dart}
    (hA : G.IsSubgraph A) (heA : e ∈ A) (l : List (G.collapseEdge he).Dart) :
    ((l.flatMap fun x => G.insertWord e x.1).filter fun y => y ∉ A) =
      (l.filter fun x => x.1 ∉ A).map Subtype.val := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.filter_append, ih, filter_insertWord hA heA]
    by_cases hx : x.1 ∈ A <;> simp [hx]

/-- The edge path of the collapsed graph under the insertion, with the edge deleted again. -/
theorem keptWord_wordImage_collapseInsert (he : G.IsCollapsibleEdge e)
    (l : List (G.collapseEdge he).Dart) :
    keptWord he ((collapseInsert he).toWalkMap.wordImage l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 : keptWord he (G.insertWord e x.1) = [x] := by
      have hx := x.2
      have h0 : G.OnEdge e e := Or.inl rfl
      have h0' : G.OnEdge e (G.τ e) := Or.inr rfl
      simp only [insertWord, insertPre, keptWord]
      split_ifs <;> simp [hx, h0, h0', revWalk, G.τ_τ]
    show keptWord he (G.insertWord e x.1 ++ (collapseInsert he).toWalkMap.wordImage l) = x :: l
    rw [keptWord, List.filterMap_append]
    exact congrArg₂ (· ++ ·) h1 ih

variable {A : Set G.Dart}

/-- A contractible subgraph of a connected graph, neither empty nor everything, has an edge which
can be collapsed. -/
theorem IsContractible.exists_isCollapsibleEdge (hA : G.IsContractible A) (hG : G.IsConnected)
    (hne : A ≠ Set.univ) (hA' : A.Nonempty) : ∃ e ∈ A, G.IsCollapsibleEdge e := by
  obtain ⟨d, hd⟩ := hA'
  have key : ∀ c ∈ A, c ∉ G.marked → G.IsCollapsibleEdge c := by
    intro c hc hm
    refine ⟨(hA.2 c (G.τ c) [c] (List.cons_ne_nil _ _) (by simpa using hc)
      (isWalk_singleton c) (List.IsChain.singleton _)).1, hm, ?_⟩
    by_contra h
    push Not at h
    refine hne (Set.eq_univ_of_forall fun x => ?_)
    have hfix : ∀ y z, G.SameVertex y z → G.σ y = y → z = y := by
      intro y z hyz hy
      obtain ⟨n, rfl⟩ := hyz.exists_nat_pow_eq
      clear hyz
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hy]
    have hwalk : ∀ (l : List G.Dart) (y : G.Dart), (y = c ∨ y = G.τ c) → G.IsWalk y l x →
        x = c ∨ x = G.τ c := by
      intro l
      induction l with
      | nil =>
        rintro y (rfl | rfl) hw
        exacts [Or.inl (hfix _ _ hw h.1), Or.inr (hfix _ _ hw h.2)]
      | cons a l ih =>
        rintro y (rfl | rfl) ⟨h₁, h₂⟩
        · exact ih _ (Or.inr (congrArg G.τ (hfix _ _ h₁ h.1))) h₂
        · exact ih _ (Or.inl ((congrArg G.τ (hfix _ _ h₁ h.2)).trans (G.τ_τ c))) h₂
    obtain ⟨l, hl⟩ := hG.2 c x
    rcases hwalk l c (Or.inl rfl) hl with rfl | rfl
    exacts [hc, hA.1 c hc]
  by_cases hm : d ∈ G.marked
  · refine ⟨G.τ d, hA.1 d hd, key _ (hA.1 d hd) fun hm' => ?_⟩
    exact (hA.2 d (G.τ d) [d] (List.cons_ne_nil _ _) (by simpa using hd)
      (isWalk_singleton d) (List.IsChain.singleton _)).2 ⟨hm, hm'⟩
  · exact ⟨d, hd, key d hd hm⟩

/-- The other edges of a contractible subgraph stay contractible when one is collapsed. -/
theorem IsContractible.collapseEdge (hA : G.IsContractible A) (he : G.IsCollapsibleEdge e)
    (heA : e ∈ A) : (G.collapseEdge he).IsContractible {x | x.1 ∈ A} := by
  refine ⟨fun x hx => hA.1 x.1 hx, fun u v l hl hlA hw hr => ?_⟩
  have hτ : G.τ e ∈ A := hA.1 e heA
  set q := collapseInsert he with hq
  have hne : G.reduce (q.toWalkMap.wordImage l) ≠ [] := fun h0 => hl <| by
    have h := pathEquiv_keptWord he (pathEquiv_reduce (q.toWalkMap.wordImage l))
    rw [h0, keptWord_wordImage_collapseInsert] at h
    exact h.eq_of_isReduced hr List.IsChain.nil
  have hmem : ∀ y ∈ G.reduce (q.toWalkMap.wordImage l), y ∈ A := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 (mem_of_mem_reduce hy)
    by_contra hyA
    have : y ∈ List.filter (fun x => decide (x ∉ A)) (G.insertWord e x.1) :=
      List.mem_filter.2 ⟨hy, decide_eq_true hyA⟩
    rw [filter_insertWord hA.1 heA] at this
    obtain ⟨h1, h2⟩ := List.mem_filter.1 this
    exact hyA (List.mem_singleton.1 h1 ▸ hlA x hx)
  obtain ⟨h1, h2⟩ := hA.2 (q.base u) (q.base v) _ hne hmem
    (q.toWalkMap.isWalk_wordImage hw).reduce (isReduced_reduce _)
  exact ⟨fun h => h1 (q.toWalkMap.sameVertex_base h),
    fun h => h2 ⟨q.base_mem_marked u h.1, q.base_mem_marked v h.2⟩⟩

/-- The collapsed graph is connected. -/
theorem IsConnected.collapseEdge (hG : G.IsConnected) (he : G.IsCollapsibleEdge e) :
    (G.collapseEdge he).IsConnected := by
  refine ⟨?_, fun a b => ?_⟩
  · rcases he.exists_other with h | h
    · exact ⟨⟨G.σ e, fun k => k.elim h (he.apply_ne e (Or.inl rfl))⟩⟩
    · exact ⟨⟨G.σ (G.τ e), fun k =>
        k.elim (fun k => he.apply_ne (G.τ e) (Or.inr rfl) (k.trans (G.τ_τ e).symm)) h⟩⟩
  · obtain ⟨l, hl⟩ := hG.2 a.1 b.1
    exact ⟨_, FatMap.isWalk_keptWord he hl (Or.inl (SameVertex.refl _ _))
      (Or.inl (SameVertex.refl _ _))⟩

/-- A boundary cycle of the collapsed graph skips the darts of the edge. -/
theorem exists_next_iterate (he : G.IsCollapsibleEdge e) {A : Set G.Dart} (hA : G.IsSubgraph A)
    (heA : e ∈ A) (x : (G.collapseEdge he).Dart) : ∀ j : ℕ,
    (∀ i < j, ((G.collapseEdge he).next^[i + 1] x).1 ∈ A) →
      ∃ m : ℕ, ((G.collapseEdge he).next^[j + 1] x).1 = G.next^[m + 1] x.1 ∧
        ∀ i < m, G.next^[i + 1] x.1 ∈ A := by
  have hon : ∀ y, G.OnEdge e y → y ∈ A := by
    rintro y (rfl | rfl)
    exacts [heA, hA e heA]
  have step : ∀ y : (G.collapseEdge he).Dart, ∃ m : ℕ,
      ((G.collapseEdge he).next y).1 = G.next^[m + 1] y.1 ∧
        ∀ i < m, G.next^[i + 1] y.1 ∈ A := by
    intro y
    show ∃ m : ℕ, G.skipEdge e G.σ (G.τ y.1) = _ ∧ _
    simp only [skipEdge]
    split_ifs with h₁ h₂
    · refine ⟨2, rfl, fun i hi => ?_⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [hon _ h₁, hon _ h₂]
    · refine ⟨1, rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact hon _ h₁
    · exact ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  intro j hj
  induction j with
  | zero => exact step x
  | succ j ih =>
    obtain ⟨m, hm, hmA⟩ := ih fun i hi => hj i (Nat.lt_succ_of_lt hi)
    obtain ⟨m', hm', hmA'⟩ := step ((G.collapseEdge he).next^[j + 1] x)
    refine ⟨m + m' + 1, ?_, fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply', hm', hm, ← Function.iterate_add_apply,
        show m' + 1 + (m + 1) = m + m' + 1 + 1 by omega]
    · rcases lt_trichotomy i m with h | rfl | h
      · exact hmA i h
      · rw [← hm]
        exact hj j (Nat.lt_succ_self j)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
        have := hmA' r (by omega)
        rwa [hm, ← Function.iterate_add_apply,
          show r + 1 + (m + 1) = m + r + 1 + 1 by omega] at this

/-- **Collapsing a forest**, with the boundary cycles: the next dart is the first one off the
subgraph. -/
theorem exists_nextContraction {G : FatGraph} {A : Set G.Dart} (hG : G.IsConnected)
    (hA : G.IsContractible A) (hne : A ≠ Set.univ) :
    ∃ (G' : FatGraph) (ι : G'.Dart → G.Dart) (q : FatMap G' G), Function.Injective ι ∧
      (∀ d, d ∉ A ↔ ∃ z, ι z = d) ∧ (∀ z, ι (G'.τ z) = G.τ (ι z)) ∧ q.IsRealised ∧
      (∀ z, (q.word z).filter (fun x => x ∉ A) = [ι z]) ∧
      (∀ z, ∃ j : ℕ, ι (G'.next z) = G.next^[j + 1] (ι z) ∧
        ∀ i < j, G.next^[i + 1] (ι z) ∈ A) ∧
      ∀ (K : FatGraph) (k : FatMap K G), (∀ d, ∃ x ∈ k.word d, x ∉ A) → ∃ k' : FatMap K G',
        (∀ d, (k'.word d).map ι = (k.word d).filter fun x => x ∉ A) ∧
        ∀ P Q M, k'.IsBlowUpSpaceMap P → q.IsBlowUpSpaceMap Q → k.IsBlowUpSpaceMap M →
          M.Homotopic (Q.comp P) := by
  induction hn : Nat.card A using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · refine ⟨G, id, FatMap.id G, fun _ _ h => h, fun d => by simp, fun _ => rfl,
      FatMap.isRealised_id G, fun z => by simp, fun z => ⟨0, rfl, by simp⟩,
      fun K k _ => ⟨k, fun d => by simp, ?_⟩⟩
    intro P Q M hP hQ hM
    rw [← FatMap.id_comp k] at hM
    exact hP.homotopic_comp hQ hM
  obtain ⟨e, heA, he⟩ := hA.exists_isCollapsibleEdge hG hne hA'
  set A' : Set (G.collapseEdge he).Dart := {x | x.1 ∈ A} with hA₁
  have hoff : ∀ d ∉ A, ¬ G.OnEdge e d := by
    rintro d hd (rfl | rfl)
    exacts [hd heA, hd (hA.1 e heA)]
  have hne' : A' ≠ Set.univ := fun h => hne (Set.eq_univ_of_forall fun d => by
    by_contra hd
    exact hd (Set.eq_univ_iff_forall.1 h ⟨d, hoff d hd⟩))
  have hcard : Nat.card A' < n := by
    rw [← hn, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective A' Subtype.val_injective]
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).2 ⟨e, heA, ?_⟩) (Set.toFinite A)
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · rintro ⟨x, -, hx⟩
      exact x.2 (Or.inl hx)
  obtain ⟨G', ι, q, hι, hrange, hιτ, hq, hfilter, hnext, hlift⟩ :=
    ih _ hcard (hG.collapseEdge he) (hA.collapseEdge he heA) hne' rfl
  refine ⟨G', fun z => (ι z).1, (collapseInsert he).comp q,
    Subtype.val_injective.comp hι, fun d => ⟨fun hd => ?_, ?_⟩, fun z => ?_,
    he.isRealised_collapseInsert.comp_map hq, fun z => ?_, fun z => ?_, fun K k hk => ?_⟩
  · obtain ⟨z, hz⟩ := (hrange ⟨d, hoff d hd⟩).1 hd
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z, rfl⟩
    exact (hrange (ι z)).2 ⟨z, rfl⟩
  · exact congrArg Subtype.val (hιτ z)
  · rw [FatMap.comp_word]
    exact (filter_flatMap_insertWord he hA.1 heA (q.word z)).trans
      ((congrArg (List.map Subtype.val) (hfilter z)).trans rfl)
  · obtain ⟨j, hj, hjA⟩ := hnext z
    obtain ⟨m, hm, hmA⟩ := exists_next_iterate he hA.1 heA (ι z) j hjA
    exact ⟨m, (congrArg Subtype.val hj).trans hm, hmA⟩
  have hk₀ : ∀ d, ∃ x ∈ k.word d, ¬ G.OnEdge e x := fun d =>
    (hk d).imp fun x hx => ⟨hx.1, hoff x hx.2⟩
  set k₁ := k.collapseEdge he hk₀ with hk₁
  have hw₁ : ∀ d, ((k₁.word d).filter fun x => x ∉ A').map Subtype.val =
      (k.word d).filter fun x => x ∉ A := by
    intro d
    have h := congrArg (List.filter fun x => decide (x ∉ A))
      (k.map_val_collapseEdge_word he hk₀ d)
    rw [List.filter_map, List.filter_filter] at h
    refine h.trans (List.filter_congr fun x _ => ?_)
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hoff x hx]
  obtain ⟨k', hk', hhom⟩ := hlift K k₁ fun d => by
    obtain ⟨x, hx, hxA⟩ := hk d
    have : x ∈ ((k₁.word d).filter fun y => y ∉ A').map Subtype.val := by
      rw [hw₁]
      simp [hx, hxA]
    obtain ⟨y, hy, -⟩ := List.mem_map.1 this
    exact ⟨y, (List.mem_filter.1 hy).1, of_decide_eq_true (List.mem_filter.1 hy).2⟩
  refine ⟨k', fun d => ?_, fun P Q M hP hQ hM => ?_⟩
  · rw [← hw₁, ← hk', List.map_map]
    rfl
  obtain ⟨P₁, hP₁⟩ := k₁.exists_isBlowUpSpaceMap
  obtain ⟨Q₀, hQ₀⟩ := (collapseInsert he).exists_isBlowUpSpaceMap
  obtain ⟨Q₁, hQ₁⟩ := q.exists_isBlowUpSpaceMap
  have h1 : M.Homotopic (Q₀.comp P₁) := hQ₀.homotopic_collapseEdge he hk₀ hP₁ hM
  have h2 : P₁.Homotopic (Q₁.comp P) := hhom P Q₁ P₁ hP hQ₁ hP₁
  have h3 : Q.Homotopic (Q₀.comp Q₁) := hQ₁.homotopic_comp hQ₀ hQ
  exact h1.trans ((ContinuousMap.Homotopic.comp (.refl Q₀) h2).trans
    (ContinuousMap.Homotopic.comp h3.symm (.refl P)))

/-- **Collapsing a forest.** -/
theorem exists_contraction {G : FatGraph} {A : Set G.Dart} (hG : G.IsConnected)
    (hA : G.IsContractible A) (hne : A ≠ Set.univ) :
    ∃ (G' : FatGraph) (ι : G'.Dart → G.Dart) (q : FatMap G' G), Function.Injective ι ∧
      (∀ d, d ∉ A ↔ ∃ z, ι z = d) ∧ (∀ z, ι (G'.τ z) = G.τ (ι z)) ∧ q.IsRealised ∧
      (∀ z, (q.word z).filter (fun x => x ∉ A) = [ι z]) ∧
      ∀ (K : FatGraph) (k : FatMap K G), (∀ d, ∃ x ∈ k.word d, x ∉ A) → ∃ k' : FatMap K G',
        (∀ d, (k'.word d).map ι = (k.word d).filter fun x => x ∉ A) ∧
        ∀ P Q M, k'.IsBlowUpSpaceMap P → q.IsBlowUpSpaceMap Q → k.IsBlowUpSpaceMap M →
          M.Homotopic (Q.comp P) := by
  obtain ⟨G', ι, q, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := exists_nextContraction hG hA hne
  exact ⟨G', ι, q, h₁, h₂, h₃, h₄, h₅, h₆⟩

end FatGraph

end Surface

end
