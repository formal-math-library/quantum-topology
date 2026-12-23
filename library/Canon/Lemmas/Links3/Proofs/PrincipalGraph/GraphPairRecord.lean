import Canon.Published3.PrincipalGraph.GraphPair

/-!
# Translated extensions, recorded depth by depth

A graph pair is a translated extension of a finite graph pair `P` when its vertices can be listed,
depth by depth, with the edges and the duals of `P`, above two chains of one even length.

## Main results

* `Published3.Links.GraphPairRecord.exists_isRecord`, `IsRecord.isExtension`: the extensions of the
  translations of `P` are the graph pairs with such lists.
-/

namespace Published3.Links.GraphPairRecord

open FiniteGraphPair

universe u

variable {W : Bool → Type u}

/-- The vertices of a graph pair `Γ` are recorded from the depth `2 * t` on: below there are chains
`c`, and the lists `lv s i` of the vertices of the depths `2 * t + i` have the edges and the duals
of the finite graph pair `P`. -/
structure IsRecord (P : FiniteGraphPair) (Γ : GraphPair W) (t : ℕ) (c : ∀ s, ℕ → W s)
    (lv : ∀ s, ℕ → List (W s)) : Prop where
  /-- A depth of the chain has one vertex. -/
  chain : ∀ s, ∀ k ≤ 2 * t, ∀ v, Γ.depth s v = k ↔ v = c s k
  /-- Consecutive vertices of the chain are joined by one edge. -/
  chain_adj : ∀ s, ∀ k < 2 * t, (Γ.graph s).adj (c s k) (c s (k + 1)) = 1
  /-- A list has no repetitions. -/
  nodup : ∀ s, ∀ i ≤ (P.rows s).length, (lv s i).Nodup
  /-- A list consists of the vertices of its depth. -/
  mem_iff : ∀ s, ∀ i ≤ (P.rows s).length, ∀ v, v ∈ lv s i ↔ Γ.depth s v = 2 * t + i
  /-- A list has as many vertices as `P` has in this depth. -/
  length_eq : ∀ s, ∀ i ≤ (P.rows s).length, (lv s i).length = levelSize (P.rows s) i
  /-- The edges are those of `P`. -/
  adj : ∀ s, ∀ i < (P.rows s).length, ∀ (j j' : ℕ) (p w : W s), (lv s i)[j]? = some p →
    (lv s (i + 1))[j']? = some w → (Γ.graph s).adj p w = P.edges s i j j'
  /-- The duals of the vertices of an odd depth are those at the same places on the other graph. -/
  odd : ∀ s, ∀ i ≤ (P.rows s).length, ¬ Even i → ∀ (j : ℕ) (v : W s), (lv s i)[j]? = some v →
    ∃ w, (lv (!s) i)[j]? = some w ∧ Γ.dual ⟨s, v⟩ = ⟨!s, w⟩
  /-- The duals of the vertices of an even depth are those of `P`. -/
  even : ∀ s, ∀ i ≤ (P.rows s).length, Even i → ∀ (j : ℕ) (v : W s), (lv s i)[j]? = some v →
    ∃ w, (lv s i)[P.dualPlace s i j]? = some w ∧ Γ.dual ⟨s, v⟩ = ⟨s, w⟩

variable {P : FiniteGraphPair} {Γ : GraphPair W} {t : ℕ}

/-- The vertices of an extension of a translation of `P` can be listed with the edges and the duals
of `P`. -/
theorem exists_isRecord (hne : ∀ s, levelSize (P.rows s) (P.rows s).length ≠ 0)
    (h : (P.toGraphPair.translate t).IsExtension Γ) : ∃ c lv, IsRecord P Γ t c lv := by
  obtain ⟨k, f, hf, hd, ha, hdual⟩ := h
  have hk (s) : 2 * t + (P.rows s).length ≤ k := by
    have h := (Set.ext_iff.1 (hf s).2 (f s (.inr ⟨Fin.last _, 0, Nat.pos_of_ne_zero (hne s)⟩))).1
      ⟨_, rfl⟩
    exact (hd s _).symm.trans_le h
  have hcover (s) (v : W s) (hv : Γ.depth s v ≤ 2 * t + (P.rows s).length) :
      ∃ x, f s x = v := (Set.ext_iff.1 (hf s).2 v).2 (hv.trans (hk s))
  let lv (s) (i : ℕ) : List (W s) := if hi : i < (P.rows s).length + 1 then
    List.ofFn fun j => f s (.inr ⟨⟨i, hi⟩, j⟩) else []
  have hlv (s) (i : ℕ) (hi : i < (P.rows s).length + 1) :
      lv s i = List.ofFn fun j => f s (.inr ⟨⟨i, hi⟩, j⟩) := dif_pos hi
  let c (s) (a : ℕ) : W s := if ha : a < 2 * t then f s (.inl ⟨a, ha⟩) else
    f s (.inr ⟨0, 0, Nat.one_pos⟩)
  have hlv' (s) (i : ℕ) (hi : i < (P.rows s).length + 1) (j : ℕ) (v : W s)
      (h : (lv s i)[j]? = some v) : ∃ hj : j < levelSize (P.rows s) i,
        f s (.inr ⟨⟨i, hi⟩, j, hj⟩) = v := by
    rw [hlv s i hi, List.getElem?_ofFn] at h
    split_ifs at h with hj
    exact ⟨hj, Option.some_injective _ h⟩
  have hlv'' (s) (i : ℕ) (hi : i < (P.rows s).length + 1) (j : ℕ)
      (hj : j < levelSize (P.rows s) i) : (lv s i)[j]? = some (f s (.inr ⟨⟨i, hi⟩, j, hj⟩)) := by
    rw [hlv s i hi, List.getElem?_ofFn, dif_pos hj]
  have hc (s) (a : ℕ) (ha : a < 2 * t) : c s a = f s (.inl ⟨a, ha⟩) := dif_pos ha
  have hc' (s) : c s (2 * t) = f s (.inr ⟨0, 0, Nat.one_pos⟩) := dif_neg (lt_irrefl _)
  have hdual' (s) (x : P.Vertex s) : Γ.dual ⟨s, f s (.inr x)⟩ =
      ⟨(P.dual ⟨s, x⟩).1, f _ (.inr (P.dual ⟨s, x⟩).2)⟩ := hdual ⟨s, .inr x⟩
  refine ⟨c, lv, fun s a ha' v => ⟨fun hv => ?_, ?_⟩, fun s a ha' => ?_, fun s i hi => ?_,
    fun s i hi v => ⟨fun hv => ?_, fun hv => ?_⟩, fun s i hi => ?_, fun s i hi j j' p w hp hw => ?_,
    fun s i hi he j v hv => ?_, fun s i hi he j v hv => ?_⟩
  · obtain ⟨x, rfl⟩ := hcover s v (by omega)
    rw [hd] at hv
    rcases x with b | ⟨⟨i, hi⟩, j, hj⟩
    · obtain rfl : b.1 = a := hv
      exact (hc s _ b.2).symm
    · have hv' : 2 * t + i = a := hv
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      obtain rfl : a = 2 * t := hv'.symm
      exact (hc' s).symm
  · rintro rfl
    rcases ha'.lt_or_eq with h | rfl
    · exact (congrArg (Γ.depth s) (hc s a h)).trans (hd s _)
    · exact (congrArg (Γ.depth s) (hc' s)).trans (hd s _)
  · rw [hc s a ha']
    rcases (Nat.succ_le_of_lt ha').lt_or_eq with h | h
    · rw [hc s (a + 1) h, ha]
      exact if_pos (.inl rfl)
    · rw [show a + 1 = 2 * t from h, hc' s, ha]
      exact if_pos ⟨h, rfl⟩
  · rw [hlv s i (Nat.lt_succ_of_le hi), List.nodup_ofFn]
    intro j j' h
    have := Sum.inr_injective ((hf s).1 h)
    simpa using this
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨h, h'⟩ := hlv' s i (Nat.lt_succ_of_le hi) j _ (List.getElem?_eq_getElem hj)
    exact (congrArg (Γ.depth s) h'.symm).trans (hd s _)
  · obtain ⟨x, rfl⟩ := hcover s v (by omega)
    rw [hd] at hv
    rcases x with b | ⟨⟨i', hi'⟩, j, hj⟩
    · have hv' : b.1 = 2 * t + i := hv
      omega
    · have hv' : 2 * t + i' = 2 * t + i := hv
      obtain rfl : i' = i := by omega
      exact List.mem_of_getElem? (hlv'' s i' hi' j hj)
  · rw [hlv s i (Nat.lt_succ_of_le hi), List.length_ofFn]
  · obtain ⟨hj, rfl⟩ := hlv' s i (by omega) j p hp
    obtain ⟨hj', rfl⟩ := hlv' s (i + 1) (by omega) j' w hw
    rw [ha]
    exact (if_neg (show ¬i = i + 1 + 1 by omega)).trans (if_pos rfl)
  · obtain ⟨hj, rfl⟩ := hlv' s i (by omega) j v hv
    rw [hdual', FiniteGraphPair.dual, dif_neg he]
    exact ⟨_, hlv'' _ i _ j _, rfl⟩
  · obtain ⟨hj, rfl⟩ := hlv' s i (by omega) j v hv
    rw [hdual', FiniteGraphPair.dual, dif_pos he]
    exact ⟨_, hlv'' _ i _ _ _, rfl⟩

/-- A graph pair whose vertices are listed with the edges and the duals of `P` is an extension of a
translation of `P`. -/
theorem IsRecord.isExtension {c : ∀ s, ℕ → W s} {lv : ∀ s, ℕ → List (W s)}
    (hlen : (P.rows true).length = (P.rows false).length) (h : IsRecord P Γ t c lv) :
    (P.toGraphPair.translate t).IsExtension Γ := by
  have hlen' (s) : (P.rows s).length = (P.rows true).length := by cases s; exacts [hlen.symm, rfl]
  have hlt (s) (x : P.Vertex s) : x.2.1 < (lv s x.1).length :=
    (h.length_eq s x.1 (Nat.le_of_lt_succ x.1.2)).symm ▸ x.2.2
  let f (s) : Fin (2 * t) ⊕ P.Vertex s → W s :=
    Sum.elim (fun a => c s a) fun x => (lv s x.1)[x.2.1]'(hlt s x)
  have hd (s) (v : Fin (2 * t) ⊕ P.Vertex s) :
      Γ.depth s (f s v) = (P.toGraphPair.translate t).depth s v := by
    rcases v with a | x
    · exact (h.chain s a a.2.le _).2 rfl
    · exact (h.mem_iff s x.1 (Nat.le_of_lt_succ x.1.2) _).1 (List.getElem_mem _)
  have hzero (s) (v w : Fin (2 * t) ⊕ P.Vertex s)
      (hvw : ¬((P.toGraphPair.translate t).depth s v = (P.toGraphPair.translate t).depth s w + 1 ∨
        (P.toGraphPair.translate t).depth s w = (P.toGraphPair.translate t).depth s v + 1)) :
      (Γ.graph s).adj (f s v) (f s w) = 0 := by
    by_contra hn
    have := Γ.depth_adj s _ _ hn
    rw [hd, hd] at this
    exact hvw this
  refine ⟨2 * t + (P.rows true).length, f, fun s => ⟨fun v w hvw => ?_, ?_⟩, hd, fun s v w => ?_,
    fun x => ?_⟩
  · have hvw' := (hd s v).symm.trans ((congrArg (Γ.depth s) hvw).trans (hd s w))
    rcases v with a | ⟨⟨i, hi⟩, j, hj⟩ <;> rcases w with b | ⟨⟨i', hi'⟩, j', hj'⟩
    · exact congrArg Sum.inl (Fin.ext hvw')
    · have : a.1 = 2 * t + i' := hvw'
      omega
    · have : 2 * t + i = b.1 := hvw'
      omega
    · have : 2 * t + i = 2 * t + i' := hvw'
      obtain rfl : i = i' := by omega
      obtain rfl : j = j' := (h.nodup s i (Nat.le_of_lt_succ hi)).getElem_inj_iff.1 hvw
      rfl
  · refine Set.ext fun v => ⟨?_, fun hv => ?_⟩
    · rintro ⟨x, rfl⟩
      refine (hd s x).trans_le ?_
      rcases x with a | x
      · exact a.2.le.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add_left (hlen' s ▸ Nat.le_of_lt_succ x.1.2) _
    · rcases lt_or_ge (Γ.depth s v) (2 * t) with hlt' | hge
      · exact ⟨.inl ⟨_, hlt'⟩, ((h.chain s _ hlt'.le v).1 rfl).symm⟩
      · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hge
        have hv' : Γ.depth s v ≤ 2 * t + (P.rows true).length := hv
        have hi' : i ≤ (P.rows s).length := by rw [hlen']; omega
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((h.mem_iff s i hi' v).2 hi)
        exact ⟨.inr ⟨⟨i, Nat.lt_succ_of_le hi'⟩, j, h.length_eq s i hi' ▸ hj⟩, rfl⟩
  · -- the edges from the chain
    have hchain (a : Fin (2 * t)) (x : P.Vertex s) : (Γ.graph s).adj (f s (.inl a)) (f s (.inr x)) =
        ((P.toGraphPair.translate t).graph s).adj (.inl a) (.inr x) := by
      by_cases hax : a.1 + 1 = 2 * t ∧ x.1.1 = 0
      · refine Eq.trans ?_ (if_pos hax).symm
        have hx : f s (.inr x) = c s (a + 1) :=
          (h.chain s _ a.2 _).1 ((hd s _).trans (by
            change 2 * t + x.1.1 = a.1 + 1
            omega))
        rw [hx]
        exact h.chain_adj s a a.2
      · refine Eq.trans (hzero s _ _ fun hc => hax ?_) (if_neg hax).symm
        have hc' : a.1 = 2 * t + x.1.1 + 1 ∨ 2 * t + x.1.1 = a.1 + 1 := hc
        omega
    have hedge (x y : P.Vertex s) (hxy : x.1.1 = y.1.1 + 1) :
        (Γ.graph s).adj (f s (.inr x)) (f s (.inr y)) = P.edges s y.1 y.2 x.2 := by
      obtain ⟨⟨i, hi⟩, j, hj⟩ := x
      obtain ⟨⟨i', hi'⟩, j', hj'⟩ := y
      obtain rfl : i = i' + 1 := hxy
      rw [(Γ.graph s).adj_comm]
      exact h.adj s i' (Nat.lt_of_succ_lt_succ hi) _ _ _ _ (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _)
    rcases v with a | x <;> rcases w with b | y
    · by_cases hab : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
      · refine Eq.trans ?_ (if_pos hab).symm
        rcases hab with hab | hab
        · have := h.chain_adj s a a.2
          rwa [hab] at this
        · have := h.chain_adj s b b.2
          rwa [hab, (Γ.graph s).adj_comm] at this
      · refine Eq.trans (hzero s _ _ fun hc => hab ?_) (if_neg hab).symm
        have hc' : a.1 = b.1 + 1 ∨ b.1 = a.1 + 1 := hc
        omega
    · exact hchain a y
    · rw [(Γ.graph s).adj_comm, ((P.toGraphPair.translate t).graph s).adj_comm]
      exact hchain b x
    · by_cases hxy : x.1.1 = y.1.1 + 1
      · exact (hedge x y hxy).trans (if_pos hxy).symm
      · by_cases hyx : y.1.1 = x.1.1 + 1
        · rw [(Γ.graph s).adj_comm]
          exact (hedge y x hyx).trans ((if_neg hxy).trans (if_pos hyx)).symm
        · refine Eq.trans (hzero s _ _ fun hc => ?_) ((if_neg hxy).trans (if_neg hyx)).symm
          have hc' : 2 * t + x.1.1 = 2 * t + y.1.1 + 1 ∨ 2 * t + y.1.1 = 2 * t + x.1.1 + 1 := hc
          omega
  · obtain ⟨s, a | ⟨⟨i, hi⟩, j, hj⟩⟩ := x
    · have hca : Γ.depth s (c s a) = a := (h.chain s a a.2.le _).2 rfl
      change Γ.dual ⟨s, c s a⟩ = ⟨if Even a.1 then s else !s, c (if Even a.1 then s else !s) a⟩
      have h₁ := Γ.depth_dual ⟨s, c s a⟩
      have h₂ := Γ.dual_fst ⟨s, c s a⟩
      generalize Γ.dual ⟨s, c s a⟩ = y at h₁ h₂
      obtain ⟨s', v⟩ := y
      obtain rfl : v = c s' a := (h.chain s' a a.2.le v).1 (h₁.trans hca)
      refine congrArg (fun b => (⟨b, c b a⟩ : Σ s, W s)) ?_
      rw [hca] at h₂
      split_ifs with ha
      · exact h₂.2 ha
      · exact Bool.eq_not.2 (mt h₂.1 ha)
    · have hi' := Nat.le_of_lt_succ hi
      have hx : (lv s i)[j]? = some (f s (.inr ⟨⟨i, hi⟩, j, hj⟩)) := List.getElem?_eq_getElem _
      change Γ.dual ⟨s, f s (.inr ⟨⟨i, hi⟩, j, hj⟩)⟩ =
        ⟨(P.dual ⟨s, ⟨i, hi⟩, j, hj⟩).1, f _ (.inr (P.dual ⟨s, ⟨i, hi⟩, j, hj⟩).2)⟩
      by_cases he : Even i
      · obtain ⟨w, hw, hw'⟩ := h.even s i hi' he j _ hx
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
        rw [hw', FiniteGraphPair.dual, dif_pos he]
        rfl
      · obtain ⟨w, hw, hw'⟩ := h.odd s i hi' he j _ hx
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
        rw [hw', FiniteGraphPair.dual, dif_neg he]
        rfl

end Published3.Links.GraphPairRecord
