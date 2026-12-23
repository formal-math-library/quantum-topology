import Canon.Lemmas.WFoam.Numbering.CapSplit

/-!
# Splitting a cap respects the congruence without disc unzips

If every step of a relation stays congruent when a cap is split, with the type of the new vertex
kept or changed once for all types (`WFoamB.SplitSteps`), then so does the congruence that it
generates for the operations that create no cap (`WFoamB.EdgeCong.capSplit`). In the step for a
disjoint union the new vertex and the new cap are moved behind those of the right diagram, by a
permutation of the numbers.
-/

namespace WFoamB

open Diagram

/-- The permutation that moves the number `n` behind the `m` numbers that follow it. -/
def moveLast (n m : ℕ) : Equiv.Perm ℕ where
  toFun k := if k < n then k else if k = n then n + m else if k ≤ n + m then k - 1 else k
  invFun k := if k < n then k else if k = n + m then n else if k < n + m then k + 1 else k
  left_inv k := by dsimp only; split_ifs <;> omega
  right_inv k := by dsimp only; split_ifs <;> omega

/-- The permutation moves only numbers up to `n + m`. -/
theorem fixesFrom_moveLast (n m : ℕ) : FixesFrom (n + m + 1) (moveLast n m) := fun k hk => by
  change (if k < n then k else if k = n then n + m else if k ≤ n + m then k - 1 else k) = k
  split_ifs <;> omega

/-- The permutation keeps the numbers below `n`. -/
theorem moveLast_of_lt {n m k : ℕ} (h : k < n) : moveLast n m k = k := if_pos h

/-- The permutation sends `n` behind the numbers that follow it. -/
theorem moveLast_self (n m : ℕ) : moveLast n m n = n + m :=
  (if_neg (Nat.lt_irrefl n)).trans (if_pos rfl)

/-- The permutation lowers the numbers that follow `n` by one. -/
theorem moveLast_add {n m k : ℕ} (h : k < m) : moveLast n m (k + (n + 1)) = k + n := by
  change (if k + (n + 1) < n then _ else if k + (n + 1) = n then _ else if k + (n + 1) ≤ n + m
    then _ else _) = _
  split_ifs <;> omega

/-- The types of the vertices when the type of a middle vertex is moved to the end. -/
theorem renumberTypes_moveLast (A B : List Bool) (t : Bool) :
    renumberTypes (moveLast A.length B.length).symm ((A ++ [t]) ++ B) = (A ++ B) ++ [t] := by
  refine List.ext_getElem? fun i => ?_
  have hi : (moveLast A.length B.length).symm i = if i < A.length then i
      else if i = A.length + B.length then A.length
      else if i < A.length + B.length then i + 1 else i := rfl
  rw [getElem?_renumberTypes, hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_cons, List.length_nil, List.getElem?_cons]
  by_cases h1 : i < A.length
  · simp [h1, show i < A.length + (0 + 1) + B.length by omega,
      show i < A.length + B.length by omega, show i < A.length + (0 + 1) by omega]
  by_cases h2 : i = A.length + B.length
  · subst h2
    simp [show ¬A.length + B.length < A.length by omega]
  by_cases h3 : i < A.length + B.length
  · simp [h1, h2, h3, show i < A.length + (0 + 1) + B.length by omega,
      show ¬i + 1 < A.length + (0 + 1) by omega, show i + 1 - (A.length + (0 + 1)) = i - A.length
        by omega, List.getElem?_eq_getElem (show i - A.length < B.length by omega)]
  · simp [h3, show ¬i < A.length + (0 + 1) + B.length by omega,
      show ¬i - (A.length + B.length) = 0 by omega]

/-- A cap of the left diagram of a disjoint union is split in the left diagram, and then the new
vertex and the new cap are numbered after those of the right diagram. -/
theorem same_capSplit_juxt_left {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) (t : Bool)
    {c : ℕ} (hc : c < a.caps) :
    Same ((juxt a b).capSplit t c) ((juxt (a.capSplit t c) b).permute
      (moveLast a.vertices.length b.vertices.length) (moveLast a.caps b.caps)) := by
  have hlen : (juxt a b).vertices.length = a.vertices.length + b.vertices.length :=
    List.length_append
  have hu : ∀ f : ℕ → ℕ, ([] : List Mark).map (Mark.map f) = [] := fun _ => rfl
  refine Same.symm ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (renumberTypes_moveLast a.vertices b.vertices t).symm
  · change a.caps + b.caps + 1 = a.caps + 1 + b.caps
    omega
  · change (a.chords ++ b.chords) ++ [] = (a.chords ++ []) ++ b.chords
    rw [List.append_nil, List.append_nil]
  · obtain ⟨g, hg⟩ : ∃ g, g = moveLast a.vertices.length b.vertices.length := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = moveLast a.caps b.caps := ⟨_, rfl⟩
    rw [← hg, ← hk]
    change ((juxt a b).capSplit t c).strands.Perm
      ((((a.capSplit t c).strands ++ b.strands.map _)).map _)
    unfold capSplit
    rw [strands_capSplitWith hu t (Nat.lt_add_right _ hc), strands_capSplitWith hu t hc, hlen,
      List.map_append, List.map_append, List.map_map, List.map_map]
    have hfix : ∀ ε ∈ a.skeletonEnds, capStemSwap (a.vertices.length + b.vertices.length) c ε =
        End.map id g k (capStemSwap a.vertices.length c ε) := by
      intro ε hε
      rcases mem_skeletonEnds_cases hε with ⟨q, -, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [capStemSwap_tangle, capStemSwap_tangle]
        rfl
      · rw [capStemSwap_leg _ _ (fun h => by omega), capStemSwap_leg _ _ (fun h => by omega)]
        exact congrArg (fun n => End.leg n l) (hg ▸ (moveLast_of_lt hv).symm)
      · by_cases h : q = c
        · subst h
          rw [capStemSwap_left, capStemSwap_left]
          exact congrArg (fun n => End.leg n 0) (hg ▸ (moveLast_self _ _).symm)
        · rw [capStemSwap_cap _ _ h, capStemSwap_cap _ _ h]
          exact congrArg End.cap (hk ▸ (moveLast_of_lt hq).symm)
    have hshift : ∀ ε ∈ b.skeletonEnds,
        capStemSwap (a.vertices.length + b.vertices.length) c
          (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) ε) =
        End.map id g k (End.map (· + a.ends) (· + (a.capSplit t c).vertices.length)
          (· + (a.caps + 1)) ε) := by
      intro ε hε
      rcases mem_skeletonEnds_cases hε with ⟨q, -, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨q, hq, rfl⟩
      · exact capStemSwap_tangle _ _ _
      · refine (capStemSwap_leg _ _ (fun h => by dsimp only at h; omega)).trans ?_
        refine congrArg (fun n => End.leg n l) ?_
        change v + a.vertices.length = g (v + (a.vertices ++ [t]).length)
        rw [hg, List.length_append, List.length_singleton]
        exact (moveLast_add hv).symm
      · refine (capStemSwap_cap _ _ (by dsimp only; omega)).trans ?_
        exact congrArg End.cap (hk ▸ (moveLast_add hq).symm)
    have eY : List.map (fun s : Strand => (End.map id g k s.1, s.2.1, End.map id g k s.2.2))
        [(End.leg a.vertices.length 1, [], End.cap c), (End.leg a.vertices.length 2, [],
          End.cap a.caps)] =
        [(End.leg (a.vertices.length + b.vertices.length) 1, [], End.cap c),
          (End.leg (a.vertices.length + b.vertices.length) 2, [], End.cap (juxt a b).caps)] := by
      have e1 : g a.vertices.length = a.vertices.length + b.vertices.length :=
        hg ▸ moveLast_self _ _
      have e2 : k a.caps = a.caps + b.caps := hk ▸ moveLast_self _ _
      have e3 : k c = c := hk ▸ moveLast_of_lt hc
      change [(End.leg (g a.vertices.length) 1, [], End.cap (k c)),
        (End.leg (g a.vertices.length) 2, [], End.cap (k a.caps))] = _
      rw [e1, e2, e3]
      rfl
    rw [eY, List.append_assoc]
    refine List.Perm.trans ?_ (List.perm_append_comm.append_left _)
    change (List.map _ (a.strands ++ b.strands.map _) ++ _).Perm _
    rw [List.map_append, List.map_map, List.append_assoc]
    refine (List.Perm.of_eq ?_).append (List.Perm.of_eq (congrArg (· ++ _) ?_))
    · refine List.map_congr_left fun s hs => ?_
      exact Prod.ext (hfix _ (ha.ends_mem hs).1) (Prod.ext rfl (hfix _ (ha.ends_mem hs).2))
    · refine List.map_congr_left fun s hs => ?_
      refine Prod.ext (hshift _ (hb.ends_mem hs).1) (Prod.ext ?_ (hshift _ (hb.ends_mem hs).2))
      change s.2.1.map _ = s.2.1.map (Mark.map (· + (a.chords ++ []).length))
      rw [List.append_nil]
  · have e : ((juxt a b).capSplit t c).loops = ((juxt (a.capSplit t c) b).permute
        (moveLast a.vertices.length b.vertices.length) (moveLast a.caps b.caps)).loops := by
      change (a.loops ++ b.loops.map _) ++ [] = (a.loops ++ []) ++ b.loops.map fun w =>
        w.map (Mark.map (· + (a.chords ++ []).length))
      rw [List.append_nil, List.append_nil, List.append_nil]
    rw [e]

/-- Every step of the relation stays congruent when a cap is split, the type of the new vertex
being kept or changed once for all types. -/
def SplitSteps (M : Diagram Bool → Diagram Bool → Prop) (o : Bool) : Prop :=
  ∀ a b, M a b → ∀ c < a.caps, ∃ δ : Bool, ∀ t,
    EdgeCong M o (a.capSplit t c) (b.capSplit (t != δ) c)

/-- Valid diagrams are congruent, and stay so when a cap is split. -/
def SplitCong (M : Diagram Bool → Diagram Bool → Prop) (o : Bool) (a b : Diagram Bool) : Prop :=
  a.Valid ∧ b.Valid ∧ ParityEq a b ∧ EdgeCong M o a b ∧ ∀ c < a.caps, ∃ δ : Bool, ∀ t,
    EdgeCong M o (a.capSplit t c) (b.capSplit (t != δ) c)

/-- The deletion of a long strand keeps the number of caps. -/
theorem Diagram.caps_delete {σ : Type} (ε : End) (d : Diagram σ) :
    (Diagram.delete ε d).caps = d.caps := by
  unfold Diagram.delete
  rcases d.strandAt ε with _ | ⟨_ | _, w, _ | _⟩
  all_goals first | rfl | (dsimp only; split_ifs <;> rfl)

namespace SplitCong

variable {M : Diagram Bool → Diagram Bool → Prop} {o : Bool} {a a' b b' : Diagram Bool}

/-- Reflexivity on valid diagrams. -/
theorem refl (ha : a.Valid) : SplitCong M o a a :=
  ⟨ha, ha, .refl _, Cong.refl _ _ _, fun _ _ => ⟨false, fun t => by
    rw [Bool.bne_false]
    exact Cong.refl _ _ _⟩⟩

/-- Symmetry. -/
theorem symm (h : SplitCong M o a b) : SplitCong M o b a := by
  obtain ⟨ha, hb, hp, hc, hs⟩ := h
  refine ⟨hb, ha, hp.symm, hc.symm M _, fun c hc' => ?_⟩
  obtain ⟨δ, hδ⟩ := hs c (hp.2.2.1.symm ▸ hc')
  refine ⟨δ, fun t => ?_⟩
  have := (hδ (t != δ)).symm M _
  rwa [Bool.bne_assoc, bne_self_eq_false, Bool.bne_false] at this

/-- Transitivity. -/
theorem trans (h : SplitCong M o a a') (h' : SplitCong M o a' b) : SplitCong M o a b := by
  obtain ⟨ha, -, hp, hc, hs⟩ := h
  obtain ⟨-, hb, hp', hc', hs'⟩ := h'
  refine ⟨ha, hb, hp.trans hp', hc.trans M _ hc', fun c hlt => ?_⟩
  obtain ⟨δ, hδ⟩ := hs c hlt
  obtain ⟨δ', hδ'⟩ := hs' c (hp.2.2.1 ▸ hlt)
  exact ⟨δ != δ', fun t => (hδ t).trans M _ (Bool.bne_assoc t δ δ' ▸ hδ' (t != δ))⟩

/-- It is respected by disjoint unions. -/
theorem juxt (hM : IsMoves M) (h : SplitCong M o a a') (h' : SplitCong M o b b') :
    SplitCong M o (Diagram.juxt a b) (Diagram.juxt a' b') := by
  obtain ⟨ha, ha', hp, hc, hs⟩ := h
  obtain ⟨hb, hb', hq, hc', hs'⟩ := h'
  refine ⟨ha.juxt hb, ha'.juxt hb', hp.juxt ha.1 ha'.1 hq,
    Cong.juxt_of_valid ha ha' hb hb' hc hc', fun c hlt => ?_⟩
  by_cases h : c < a.caps
  · obtain ⟨δ, hδ⟩ := hs c h
    refine ⟨δ, fun t => ?_⟩
    have h2 : c < a'.caps := hp.2.2.1 ▸ h
    have v1 := (ha.capSplit t h).juxt hb
    have v2 := (ha'.capSplit (t != δ) h2).juxt hb'
    have hJ := Cong.juxt_of_valid (ha.capSplit t h) (ha'.capSplit (t != δ) h2) hb hb' (hδ t) hc'
    have hg : FixesFrom (Diagram.juxt (a.capSplit t c) b).vertices.length
        (moveLast a.vertices.length b.vertices.length) := (fixesFrom_moveLast _ _).mono (by
      change _ ≤ ((a.vertices ++ [t]) ++ b.vertices).length
      simp only [List.length_append, List.length_singleton]
      omega)
    have hk : FixesFrom (Diagram.juxt (a.capSplit t c) b).caps (moveLast a.caps b.caps) :=
      (fixesFrom_moveLast _ _).mono (by
        change _ ≤ a.caps + 1 + b.caps
        omega)
    have hP := EdgeCong.permute hM v1 hJ hg hk
    have s1 := same_capSplit_juxt_left ha hb t h
    have s2 := same_capSplit_juxt_left ha' hb' (t != δ) h2
    rw [← hp.2.1, ← hq.2.1, ← hp.2.2.1, ← hq.2.2.1] at s2
    have hg' : FixesFrom (Diagram.juxt (a'.capSplit (t != δ) c) b').vertices.length
        (moveLast a.vertices.length b.vertices.length) := (fixesFrom_moveLast _ _).mono (by
      change _ ≤ ((a'.vertices ++ [t != δ]) ++ b'.vertices).length
      simp only [List.length_append, List.length_singleton, ← hp.2.1, ← hq.2.1]
      omega)
    have hk' : FixesFrom (Diagram.juxt (a'.capSplit (t != δ) c) b').caps
        (moveLast a.caps b.caps) := (fixesFrom_moveLast _ _).mono (by
      change _ ≤ a'.caps + 1 + b'.caps
      rw [← hp.2.2.1, ← hq.2.2.1]
      omega)
    exact (Cong.of_same hM.ofORel ((ha.juxt hb).capSplit t hlt) (v1.permute hg hk) s1).trans M _
      (hP.trans M _ ((Cong.of_same hM.ofORel
        ((ha'.juxt hb').capSplit (t != δ) (Nat.lt_add_right _ h2)) (v2.permute hg' hk') s2).symm
          M _))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have hk : k < b.caps := by
      have : a.caps + k < a.caps + b.caps := hlt
      omega
    obtain ⟨δ, hδ⟩ := hs' k hk
    refine ⟨δ, fun t => ?_⟩
    rw [capSplit_juxt_right ha, hp.2.2.1, capSplit_juxt_right ha']
    exact Cong.juxt_of_valid ha ha' (hb.capSplit t hk) (hb'.capSplit _ (hq.2.2.1 ▸ hk)) hc (hδ t)

/-- It is respected by the action of a wiring diagram. -/
theorem rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (h : SplitCong M o a b) : SplitCong M o (Diagram.rewire D a) (Diagram.rewire D b) := by
  obtain ⟨ha, hb, hp, hc, hs⟩ := h
  have hcap : ∀ x : Diagram Bool, (Diagram.rewire D x).caps = x.caps := fun x =>
    caps_rewire D x
  refine ⟨ha.rewire D, hb.rewire D, hp.rewire D ha hb,
    Cong.rewire_of_valid D ha hb (ha.rewire D) (hb.rewire D) hc, fun c hlt => ?_⟩
  rw [hcap] at hlt
  obtain ⟨δ, hδ⟩ := hs c hlt
  refine ⟨δ, fun t => ?_⟩
  rw [capSplit_rewire, capSplit_rewire]
  have v1 := ha.capSplit t hlt
  have v2 := hb.capSplit (t != δ) (hp.2.2.1 ▸ hlt)
  exact Cong.rewire_of_valid D v1 v2 (v1.rewire D) (v2.rewire D) (hδ t)

/-- It is respected by the operations that create no cap. -/
theorem edgeAux (i : (End ⊕ ℕ ⊕ End) ⊕ {_u : Unit // o = true}) (h : SplitCong M o a b) :
    SplitCong M o (WFoamB.edgeAux o i a) (WFoamB.edgeAux o i b) := by
  obtain ⟨ha, hb, hp, hc, hs⟩ := h
  have hmem : ∀ {ε : End}, ε ∈ a.skeletonEnds → ε ∈ b.skeletonEnds := fun {ε} hε => by
    unfold skeletonEnds at hε ⊢
    rwa [← hp.1, ← hp.2.1, ← hp.2.2.1]
  refine ⟨valid_edgeAux ha i, valid_edgeAux hb i, parityEq_edgeAux ha hb hp i,
    Cong.aux_of_valid i ha hb (valid_edgeAux ha i) (valid_edgeAux hb i) hc, fun c hlt => ?_⟩
  have step : ∀ (j : (End ⊕ ℕ ⊕ End) ⊕ {_u : Unit // o = true}) (δ : Bool), c < a.caps →
      (∀ t, EdgeCong M o (a.capSplit t c) (b.capSplit (t != δ) c)) → ∀ t,
        EdgeCong M o (WFoamB.edgeAux o j (a.capSplit t c))
          (WFoamB.edgeAux o j (b.capSplit (t != δ) c)) := fun j δ hlt' hδ t =>
    Cong.aux_of_valid j (ha.capSplit t hlt') (hb.capSplit _ (hp.2.2.1 ▸ hlt'))
      (valid_edgeAux (ha.capSplit t hlt') j) (valid_edgeAux (hb.capSplit _ (hp.2.2.1 ▸ hlt')) j)
      (hδ t)
  rcases i with (ε | v | ε) | u
  · change c < (switchEdge ε a).caps at hlt
    rw [caps_switchEdge] at hlt
    obtain ⟨δ, hδ⟩ := hs c hlt
    refine ⟨δ, fun t => ?_⟩
    change EdgeCong M o ((switchEdge ε a).capSplit t c) ((switchEdge ε b).capSplit (t != δ) c)
    by_cases hε : ε ∈ a.skeletonEnds
    · rw [capSplit_switchEdge ha hε, capSplit_switchEdge hb (hmem hε), ← hp.2.1]
      exact step (Sum.inl (Sum.inl _)) δ hlt hδ t
    · obtain ⟨e1, e2⟩ := Steady.strandAt_none ha hb hp hε
      have ea : switchEdge ε a = a := by unfold switchEdge Diagram.switch; rw [e1]
      have eb : switchEdge ε b = b := by unfold switchEdge Diagram.switch; rw [e2]
      rw [ea, eb]
      exact hδ t
  · change c < (edgeUnzipFrom v a).caps at hlt
    by_cases hu : ∃ v', EdgeUnzippable v v' a
    · obtain ⟨v', hu⟩ := hu
      obtain ⟨-, -, -, hcap, -⟩ := edgeUnzipFrom_spec ha.1 hu
      rw [hcap] at hlt
      obtain ⟨δ, hδ⟩ := hs c hlt
      refine ⟨δ, fun t => ?_⟩
      change EdgeCong M o ((edgeUnzipFrom v a).capSplit t c)
        ((edgeUnzipFrom v b).capSplit (t != δ) c)
      rw [capSplit_edgeUnzipFrom ha hu,
        capSplit_edgeUnzipFrom hb ((hp.edgeUnzippable_iff ha.1 hb.1 v v').1 hu)]
      exact step (Sum.inl (Sum.inr (Sum.inl v))) δ hlt hδ t
    · have ea : edgeUnzipFrom v a = a := edgeUnzipFrom_of_not fun v' h => hu ⟨v', h⟩
      have eb : edgeUnzipFrom v b = b := edgeUnzipFrom_of_not fun v' h =>
        hu ⟨v', (hp.edgeUnzippable_iff ha.1 hb.1 v v').2 h⟩
      rw [ea] at hlt
      obtain ⟨δ, hδ⟩ := hs c hlt
      refine ⟨δ, fun t => ?_⟩
      change EdgeCong M o ((edgeUnzipFrom v a).capSplit t c)
        ((edgeUnzipFrom v b).capSplit (t != δ) c)
      rw [ea, eb]
      exact hδ t
  · change c < (Diagram.delete ε a).caps at hlt
    rw [caps_delete] at hlt
    obtain ⟨δ, hδ⟩ := hs c hlt
    refine ⟨δ, fun t => ?_⟩
    change EdgeCong M o ((Diagram.delete ε a).capSplit t c)
      ((Diagram.delete ε b).capSplit (t != δ) c)
    by_cases hε : ε ∈ a.skeletonEnds
    · rw [capSplit_delete ha hε, capSplit_delete hb (hmem hε), ← hp.2.1]
      exact step (Sum.inl (Sum.inr (Sum.inr _))) δ hlt hδ t
    · obtain ⟨e1, e2⟩ := Steady.strandAt_none ha hb hp hε
      have ea : Diagram.delete ε a = a := by unfold Diagram.delete; rw [e1]
      have eb : Diagram.delete ε b = b := by unfold Diagram.delete; rw [e2]
      rw [ea, eb]
      exact hδ t
  · obtain ⟨δ, hδ⟩ := hs c hlt
    refine ⟨δ, fun t => ?_⟩
    have := step (Sum.inr u) δ hlt hδ (!t)
    change EdgeCong M o (wenjugate (a.capSplit (!t) c))
      (wenjugate (b.capSplit ((!t) != δ) c)) at this
    rw [wenjugate_capSplit, wenjugate_capSplit, Bool.not_not] at this
    cases t <;> cases δ <;> exact this

end SplitCong

variable {M : Diagram Bool → Diagram Bool → Prop} {o : Bool} {a b : Diagram Bool}

/-- Congruent valid diagrams stay congruent when a cap is split. -/
theorem EdgeCong.capSplit (hM : IsMoves M) (hS : SplitSteps M o) (ha : a.Valid)
    (h : EdgeCong M o a b) {c : ℕ} (hc : c < a.caps) :
    ∃ δ : Bool, ∀ t, EdgeCong M o (a.capSplit t c) (b.capSplit (t != δ) c) := by
  have hp : ∀ {a b : Diagram Bool}, (a = b ∨ SplitCong M o a b) →
      SplitCong M o a.proper b.proper := by
    rintro a b (rfl | h)
    · exact .refl (valid_proper a)
    · rw [proper_of_valid h.1, proper_of_valid h.2.1]
      exact h
  have key : a = b ∨ SplitCong M o a b := by
    refine h (fun a b => a = b ∨ SplitCong M o a b) ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      (fun a b hab => Or.inr ⟨(hM.valid a b hab).1, (hM.valid a b hab).2.1,
        (hM.valid a b hab).2.2, Cong.of _ _ hab, hS a b hab⟩)
      (fun a a' b b' h h' => Or.inr ((hp h).juxt hM (hp h'))) ?_ ?_
    · rintro a b (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h.symm
    · rintro a b c (rfl | h) (rfl | h')
      · exact Or.inl rfl
      · exact Or.inr h'
      · exact Or.inr h
      · exact Or.inr (h.trans h')
    · intro ins out D a b h
      have hS := hp h
      refine Or.inr ?_
      unfold properOp
      rw [if_pos (hS.1.rewire D), if_pos (hS.2.1.rewire D)]
      exact hS.rewire D
    · intro i a b h
      have hS := hp h
      refine Or.inr ?_
      unfold properOp
      rw [if_pos (valid_edgeAux hS.1 i), if_pos (valid_edgeAux hS.2.1 i)]
      exact hS.edgeAux i
  rcases key with rfl | h
  · exact (SplitCong.refl ha).2.2.2.2 c hc
  · exact h.2.2.2.2 c hc

end WFoamB
