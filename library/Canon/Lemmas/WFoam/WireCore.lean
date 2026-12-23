import Canon.Lemmas.WFoam.WireJoin

/-!
# Wires that pass through

The action of a wiring diagram glues its input points to the tangle ends of a diagram, the
last pair first (`WFoamB.Diagram.contractLast`). This file follows the gluing while the wires
that remain run from an input point to an output point: the state after the input points
`m, m + 1, …` have been glued is `WFoamB.Diagram.passState`, one gluing leads from a state to
the next (`WFoamB.Diagram.strandPerm_contract_passState`), and in the end every pending end of
the edges carries the number of the output point of its wire
(`WFoamB.Diagram.strandPerm_contractLast_passState`).
-/

namespace WFoamB

namespace Diagram

variable {σ : Type}

/-- The number that the tangle end `l` of the edges carries in the state in which the input
points `0, …, m - 1` are still to be glued. The ends are given by `l < n`, an output point,
which keeps its number, and by `l = n + c`, the end of the diagram that is glued to the input
point `c`: it has the number `n + m + c` while `c < m`, and afterwards the number `π c` of the
output point of the wire at `c`. -/
def passLabel (n m : ℕ) (π : ℕ → ℕ) (l : ℕ) : ℕ :=
  if l < n then l else if l - n < m then l + m else π (l - n)

/-- The wire at the input point `k`, which has the number `n + k`: it runs to the output point
`π k` when an edge of the diagram stops at the end glued to `k` (`dir k`), and from the output
point `π k` otherwise. -/
def passWire (n : ℕ) (π : ℕ → ℕ) (dir : ℕ → Bool) (k : ℕ) : Strand :=
  if dir k then (End.tangle (n + k), [], End.tangle (π k))
  else (End.tangle (π k), [], End.tangle (n + k))

/-- The state of the gluing in which the input points `0, …, m - 1` are still to be glued: the
wires at these points, and the edges `R` with their ends renumbered by `passLabel`. -/
def passState (n : ℕ) (π : ℕ → ℕ) (dir : ℕ → Bool) (V : List Bool) (C : ℕ) (R : List Strand)
    (Lp : List (List Mark)) (Ch : List σ) (m : ℕ) : Diagram σ :=
  mk (n + 2 * m) V C ((List.range m).map (passWire n π dir) ++
    R.map (relS (End.map (passLabel n m π) id id))) Lp Ch

/-- The edges `R` can be glued to `M` wires that pass through: their ends are pairwise
different, their tangle ends have numbers below `n + M`, and for every `m < M` one of them
stops at the end `n + m` if `dir m` holds and starts there otherwise. -/
def PassReady (n M : ℕ) (dir : ℕ → Bool) (R : List Strand) : Prop :=
  (endsOf R).Nodup ∧
    (∀ s ∈ R, ∀ l, s.1 = End.tangle l ∨ s.2.2 = End.tangle l → l < n + M) ∧
    ∀ m < M, if dir m = true then End.tangle (n + m) ∈ R.map (fun s => s.2.2)
      else End.tangle (n + m) ∈ R.map (fun s => s.1)

/-- Among edges with pairwise different ends, an edge has two different ends, and no other
edge has one of them. -/
theorem exists_perm_cons_of_mem {R : List Strand} (hR : (endsOf R).Nodup) {S : Strand}
    (hS : S ∈ R) :
    ∃ L, R.Perm (S :: L) ∧ S.1 ≠ S.2.2 ∧
      ∀ s ∈ L, s.1 ≠ S.1 ∧ s.2.2 ≠ S.1 ∧ s.1 ≠ S.2.2 ∧ s.2.2 ≠ S.2.2 := by
  have hp := List.perm_cons_erase hS
  have hnd : (endsOf (S :: R.erase S)).Nodup := (endsOf_perm hp).nodup_iff.1 hR
  have he : endsOf (S :: R.erase S) = [S.1, S.2.2] ++ endsOf (R.erase S) := by
    unfold endsOf
    rw [List.flatMap_cons]
  rw [he, List.nodup_append] at hnd
  obtain ⟨h1, -, h3⟩ := hnd
  have hmem : ∀ s ∈ R.erase S, s.1 ∈ endsOf (R.erase S) ∧ s.2.2 ∈ endsOf (R.erase S) :=
    fun s hs => ⟨List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩,
      List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  refine ⟨R.erase S, hp, fun h => ?_, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [h] at h1
    simp at h1
  · exact fun h => h3 S.1 List.mem_cons_self s.1 (hmem s hs).1 h.symm
  · exact fun h => h3 S.1 List.mem_cons_self s.2.2 (hmem s hs).2 h.symm
  · exact fun h => h3 S.2.2 (List.mem_cons_of_mem _ List.mem_cons_self) s.1 (hmem s hs).1 h.symm
  · exact fun h =>
      h3 S.2.2 (List.mem_cons_of_mem _ List.mem_cons_self) s.2.2 (hmem s hs).2 h.symm

section Step

variable {n M : ℕ} {π : ℕ → ℕ} {m : ℕ}

/-- Gluing the input point `m` turns the number of a tangle end in the state before into its
number in the state after. -/
theorem glueEnd_passLabel (hπ : ∀ c < M, π c < n) {l : ℕ} (hl : l < n + M)
    (hne : l ≠ n + m) :
    glueEnd (n + m) (n + 2 * m + 1) (End.tangle (passLabel n (m + 1) π l)) =
      End.tangle (passLabel n m π l) := by
  unfold passLabel
  by_cases h1 : l < n
  · rw [if_pos h1, if_pos h1]
    exact glueEnd_tangle_of_lt (by omega) (by omega)
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : l - n < m
    · rw [if_pos (by omega), if_pos h2, glueEnd_tangle_of_between (by omega) (by omega)]
      exact congrArg End.tangle (by omega)
    · rw [if_neg (by omega), if_neg h2]
      exact glueEnd_tangle_of_lt (by have := hπ (l - n) (by omega); omega)
        (by have := hπ (l - n) (by omega); omega)

/-- Gluing the input point `m` turns the name of an end in the state before into its name in
the state after. -/
theorem glueEnd_map_passLabel (hπ : ∀ c < M, π c < n) {ε : End}
    (hε : ∀ l, ε = End.tangle l → l < n + M ∧ l ≠ n + m) :
    glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id ε) =
      End.map (passLabel n m π) id id ε := by
  rcases ε with l | ⟨v, k⟩ | c
  · exact glueEnd_passLabel hπ (hε l rfl).1 (hε l rfl).2
  · rfl
  · rfl

/-- The end that is glued to the input point `m` has the number `n + 2 * m + 1` before the
gluing. -/
theorem map_passLabel_succ_self :
    End.map (passLabel n (m + 1) π) id id (End.tangle (n + m)) = End.tangle (n + 2 * m + 1) := by
  change End.tangle (passLabel n (m + 1) π (n + m)) = _
  unfold passLabel
  rw [if_neg (by omega), if_pos (by omega)]
  exact congrArg End.tangle (by omega)

/-- The end that is glued to the input point `m` has the number of the output point of the
wire after the gluing. -/
theorem map_passLabel_self :
    End.map (passLabel n m π) id id (End.tangle (n + m)) = End.tangle (π m) := by
  change End.tangle (passLabel n m π (n + m)) = _
  unfold passLabel
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

end Step

variable {n M : ℕ} {π : ℕ → ℕ} {dir : ℕ → Bool} {V : List Bool} {C : ℕ} {R : List Strand}
  {Lp : List (List Mark)} {Ch : List σ}

/-- **One gluing.** Gluing the input point `m` to its end of the diagram leads from the state
in which the input points `0, …, m` are to be glued to the state in which the input points
`0, …, m - 1` are, up to the order of the edges. -/
theorem strandPerm_contract_passState (hπ : ∀ c < M, π c < n) (hR : PassReady n M dir R)
    {m : ℕ} (hm : m < M) (hsk : (passState n π dir V C R Lp Ch (m + 1)).HasSkeleton) :
    StrandPerm (passState n π dir V C R Lp Ch m)
      (contract (n + m) (n + 2 * m + 1) (passState n π dir V C R Lp Ch (m + 1))) := by
  obtain ⟨hnd, hlab, hmem⟩ := hR
  have hmm := hmem m hm
  have hγπ : glueEnd (n + m) (n + 2 * m + 1) (End.tangle (π m)) = End.tangle (π m) :=
    glueEnd_tangle_of_lt (by have := hπ m hm; omega) (by have := hπ m hm; omega)
  have hwire : ∀ k ∈ List.range m, relS (glueEnd (n + m) (n + 2 * m + 1)) (passWire n π dir k) =
      passWire n π dir k := by
    intro k hk
    have hk' : k < m := List.mem_range.1 hk
    have h1 : glueEnd (n + m) (n + 2 * m + 1) (End.tangle (n + k)) = End.tangle (n + k) :=
      glueEnd_tangle_of_lt (by omega) (by omega)
    have h2 : glueEnd (n + m) (n + 2 * m + 1) (End.tangle (π k)) = End.tangle (π k) :=
      glueEnd_tangle_of_lt (by have := hπ k (by omega); omega)
        (by have := hπ k (by omega); omega)
    unfold passWire relS
    split_ifs
    · simp only [h1, h2]
    · simp only [h1, h2]
  have hwires : ((List.range m).map (passWire n π dir)).map
      (relS (glueEnd (n + m) (n + 2 * m + 1))) = (List.range m).map (passWire n π dir) := by
    rw [List.map_map]
    exact List.map_congr_left hwire
  have hi : n + m < (passState n π dir V C R Lp Ch (m + 1)).ends := by
    change n + m < n + 2 * (m + 1)
    omega
  have hj : n + 2 * m + 1 < (passState n π dir V C R Lp Ch (m + 1)).ends := by
    change n + 2 * m + 1 < n + 2 * (m + 1)
    omega
  have hij : n + m ≠ n + 2 * m + 1 := by omega
  have hrange : (List.range (m + 1)).map (passWire n π dir) =
      (List.range m).map (passWire n π dir) ++ [passWire n π dir m] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
  have hperm : ∀ (A B : List Strand) (x y : Strand),
      ((A ++ [y]) ++ x :: B).Perm (x :: y :: (A ++ B)) := by
    intro A B x y
    refine List.perm_middle.trans (List.Perm.cons x ?_)
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle
  by_cases hdir : dir m = true
  · rw [if_pos hdir] at hmm
    obtain ⟨S, hS, hSe⟩ := List.mem_map.1 hmm
    obtain ⟨L₀, hp, hne, hL⟩ := exists_perm_cons_of_mem hnd hS
    have hw : passWire n π dir m = (End.tangle (n + m), [], End.tangle (π m)) := by
      unfold passWire
      rw [if_pos hdir]
    have hstr : (passState n π dir V C R Lp Ch (m + 1)).strands.Perm
        (relS (End.map (passLabel n (m + 1) π) id id) S :: passWire n π dir m ::
          ((List.range m).map (passWire n π dir) ++
            L₀.map (relS (End.map (passLabel n (m + 1) π) id id)))) := by
      change ((List.range (m + 1)).map (passWire n π dir) ++
        R.map (relS (End.map (passLabel n (m + 1) π) id id))).Perm _
      rw [hrange]
      refine ((hp.map _).append_left _).trans ?_
      rw [List.map_cons]
      exact hperm _ _ _ _
    have hxa : (relS (End.map (passLabel n (m + 1) π) id id) S).2.2 =
        End.tangle (n + 2 * m + 1) := by
      change End.map (passLabel n (m + 1) π) id id S.2.2 = _
      rw [hSe, map_passLabel_succ_self]
    have hyb : (passWire n π dir m).1 = End.tangle (n + m) := by rw [hw]
    have hxy : relS (End.map (passLabel n (m + 1) π) id id) S ≠ passWire n π dir m := by
      intro h
      have h' := congrArg (fun s : Strand => s.2.2) h
      simp only [hxa, hw] at h'
      have := hπ m hm
      have h'' : n + 2 * m + 1 = π m := Sum.inl.inj h'
      omega
    have key := strandPerm_contract_of_perm hsk hi hj hij (Or.inr ⟨rfl, rfl⟩) hstr hxy hxa hyb
    refine StrandPerm.trans (e := _) ?_ key
    refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
    · change n + 2 * (m + 1) - 2 = n + 2 * m
      omega
    · change (((relS (End.map (passLabel n (m + 1) π) id id) S).1,
        (relS (End.map (passLabel n (m + 1) π) id id) S).2.1 ++ (passWire n π dir m).2.1,
        (passWire n π dir m).2.2) :: ((List.range m).map (passWire n π dir) ++
          L₀.map (relS (End.map (passLabel n (m + 1) π) id id)))).map
            (relS (glueEnd (n + m) (n + 2 * m + 1))) |>.Perm
        ((List.range m).map (passWire n π dir) ++ R.map (relS (End.map (passLabel n m π) id id)))
      have hjoin : relS (glueEnd (n + m) (n + 2 * m + 1))
          ((relS (End.map (passLabel n (m + 1) π) id id) S).1,
            (relS (End.map (passLabel n (m + 1) π) id id) S).2.1 ++ (passWire n π dir m).2.1,
            (passWire n π dir m).2.2) = relS (End.map (passLabel n m π) id id) S := by
        rw [hw]
        change (glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id S.1),
          S.2.1 ++ [], glueEnd (n + m) (n + 2 * m + 1) (End.tangle (π m))) =
          (End.map (passLabel n m π) id id S.1, S.2.1, End.map (passLabel n m π) id id S.2.2)
        rw [hγπ, List.append_nil, hSe, map_passLabel_self,
          glueEnd_map_passLabel hπ fun l hl => ⟨hlab S hS l (Or.inl hl), fun h => hne
            (by rw [hl, h, hSe])⟩]
      have hrest : (L₀.map (relS (End.map (passLabel n (m + 1) π) id id))).map
          (relS (glueEnd (n + m) (n + 2 * m + 1))) =
          L₀.map (relS (End.map (passLabel n m π) id id)) := by
        rw [List.map_map]
        refine List.map_congr_left fun s hs => ?_
        have hsR : s ∈ R := hp.symm.subset (List.mem_cons_of_mem _ hs)
        change (glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id s.1),
          s.2.1, glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id s.2.2)) =
          (End.map (passLabel n m π) id id s.1, s.2.1, End.map (passLabel n m π) id id s.2.2)
        rw [glueEnd_map_passLabel hπ fun l hl => ⟨hlab s hsR l (Or.inl hl), fun h =>
            (hL s hs).2.2.1 (by rw [hl, h, hSe])⟩,
          glueEnd_map_passLabel hπ fun l hl => ⟨hlab s hsR l (Or.inr hl), fun h =>
            (hL s hs).2.2.2 (by rw [hl, h, hSe])⟩]
      rw [List.map_cons, hjoin, List.map_append, hrest, hwires]
      refine List.Perm.trans ?_ ((hp.map _).append_left _).symm
      rw [List.map_cons]
      exact List.perm_middle.symm
  · rw [if_neg hdir] at hmm
    obtain ⟨S, hS, hSe⟩ := List.mem_map.1 hmm
    obtain ⟨L₀, hp, hne, hL⟩ := exists_perm_cons_of_mem hnd hS
    have hw : passWire n π dir m = (End.tangle (π m), [], End.tangle (n + m)) := by
      unfold passWire
      rw [if_neg hdir]
    have hstr : (passState n π dir V C R Lp Ch (m + 1)).strands.Perm
        (passWire n π dir m :: relS (End.map (passLabel n (m + 1) π) id id) S ::
          ((List.range m).map (passWire n π dir) ++
            L₀.map (relS (End.map (passLabel n (m + 1) π) id id)))) := by
      change ((List.range (m + 1)).map (passWire n π dir) ++
        R.map (relS (End.map (passLabel n (m + 1) π) id id))).Perm _
      rw [hrange]
      refine ((hp.map _).append_left _).trans ?_
      rw [List.map_cons]
      exact (hperm _ _ _ _).trans (List.Perm.swap _ _ _)
    have hyb : (relS (End.map (passLabel n (m + 1) π) id id) S).1 =
        End.tangle (n + 2 * m + 1) := by
      change End.map (passLabel n (m + 1) π) id id S.1 = _
      rw [hSe, map_passLabel_succ_self]
    have hxa : (passWire n π dir m).2.2 = End.tangle (n + m) := by rw [hw]
    have hxy : passWire n π dir m ≠ relS (End.map (passLabel n (m + 1) π) id id) S := by
      intro h
      have h' := congrArg (fun s : Strand => s.1) h
      simp only [hyb, hw] at h'
      have := hπ m hm
      have h'' : π m = n + 2 * m + 1 := Sum.inl.inj h'
      omega
    have key := strandPerm_contract_of_perm hsk hi hj hij (Or.inl ⟨rfl, rfl⟩) hstr hxy hxa hyb
    refine StrandPerm.trans (e := _) ?_ key
    refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
    · change n + 2 * (m + 1) - 2 = n + 2 * m
      omega
    · change (((passWire n π dir m).1,
        (passWire n π dir m).2.1 ++ (relS (End.map (passLabel n (m + 1) π) id id) S).2.1,
        (relS (End.map (passLabel n (m + 1) π) id id) S).2.2) ::
          ((List.range m).map (passWire n π dir) ++
            L₀.map (relS (End.map (passLabel n (m + 1) π) id id)))).map
              (relS (glueEnd (n + m) (n + 2 * m + 1))) |>.Perm
        ((List.range m).map (passWire n π dir) ++ R.map (relS (End.map (passLabel n m π) id id)))
      have hjoin : relS (glueEnd (n + m) (n + 2 * m + 1))
          ((passWire n π dir m).1,
            (passWire n π dir m).2.1 ++ (relS (End.map (passLabel n (m + 1) π) id id) S).2.1,
            (relS (End.map (passLabel n (m + 1) π) id id) S).2.2) =
          relS (End.map (passLabel n m π) id id) S := by
        rw [hw]
        change (glueEnd (n + m) (n + 2 * m + 1) (End.tangle (π m)), [] ++ S.2.1,
          glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id S.2.2)) =
          (End.map (passLabel n m π) id id S.1, S.2.1, End.map (passLabel n m π) id id S.2.2)
        rw [hγπ, List.nil_append, hSe, map_passLabel_self,
          glueEnd_map_passLabel hπ fun l hl => ⟨hlab S hS l (Or.inr hl), fun h => hne
            (by rw [hl, h, hSe])⟩]
      have hrest : (L₀.map (relS (End.map (passLabel n (m + 1) π) id id))).map
          (relS (glueEnd (n + m) (n + 2 * m + 1))) =
          L₀.map (relS (End.map (passLabel n m π) id id)) := by
        rw [List.map_map]
        refine List.map_congr_left fun s hs => ?_
        have hsR : s ∈ R := hp.symm.subset (List.mem_cons_of_mem _ hs)
        change (glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id s.1),
          s.2.1, glueEnd (n + m) (n + 2 * m + 1) (End.map (passLabel n (m + 1) π) id id s.2.2)) =
          (End.map (passLabel n m π) id id s.1, s.2.1, End.map (passLabel n m π) id id s.2.2)
        rw [glueEnd_map_passLabel hπ fun l hl => ⟨hlab s hsR l (Or.inl hl), fun h =>
            (hL s hs).1 (by rw [hl, h, hSe])⟩,
          glueEnd_map_passLabel hπ fun l hl => ⟨hlab s hsR l (Or.inr hl), fun h =>
            (hL s hs).2.1 (by rw [hl, h, hSe])⟩]
      rw [List.map_cons, hjoin, List.map_append, hrest, hwires]
      refine List.Perm.trans ?_ ((hp.map _).append_left _).symm
      rw [List.map_cons]
      exact List.perm_middle.symm

/-- **All the gluings.** Gluing the input points `m - 1, …, 0` to their ends of the diagram
leads from the state in which they are to be glued to the state in which every end of the
edges carries the number of the output point of its wire, up to the order of the edges. -/
theorem strandPerm_contractLast_passState (hπ : ∀ c < M, π c < n) (hR : PassReady n M dir R) :
    ∀ m, m ≤ M → (passState n π dir V C R Lp Ch m).HasSkeleton →
      StrandPerm (passState n π dir V C R Lp Ch 0)
        (contractLast n m (passState n π dir V C R Lp Ch m))
  | 0, _, _ => StrandPerm.refl _
  | m + 1, hm, hsk => by
    have h1 := strandPerm_contract_passState (V := V) (C := C) (Lp := Lp) (Ch := Ch) hπ hR
      (Nat.lt_of_succ_le hm) hsk
    have hsk' : (passState n π dir V C R Lp Ch m).HasSkeleton :=
      h1.symm.hasSkeleton (hsk.contract _ _)
    have h2 := strandPerm_contractLast_passState hπ hR m (Nat.le_of_succ_le hm) hsk'
    exact h2.trans (StrandPerm.contractLast n m h1 hsk')

end Diagram

end WFoamB
