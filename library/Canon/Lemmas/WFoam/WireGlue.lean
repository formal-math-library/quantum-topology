import Canon.Lemmas.WFoam.WirePass

/-!
# The wiring diagram that glues the last two tangle ends

The wiring diagram that joins the last two input points by a wire, while the other input
points pass through to the output points of the same numbers
(`WFoamB.Diagram.glueLastWiring`), acts on a valid diagram by joining the edge that stops at
the last tangle end but one to the edge that starts at the last tangle end
(`WFoamB.Diagram.strandPerm_rewire_glueLastWiring`): the new edge carries the word of the
first edge followed by the word of the second.
-/

namespace WFoamB

namespace Diagram

variable {σ : Type} {ins : List (List Bool)} {out : List Bool}


/-- The partner of the boundary point `p` in the wiring diagram with `n` output points and
`n + 2` input points whose wires join the input point `k < n` to the output point `k` and the
input point `n` to the input point `n + 1`. -/
def glueFun (n : ℕ) (p : ℕ) : ℕ :=
  if p < n then n + p else if p < n + n then p - n else if p = n + n then n + n + 1 else n + n

/-- The last two input points of a wiring diagram can be joined by a wire while the others
pass through: there are two more input points than output points, the input point `k` and the
output point `k` have the same direction, the last input point but one is an outgoing end and
the last one an incoming end. -/
def IsGlueLast (ins : List (List Bool)) (out : List Bool) : Prop :=
  ins.flatten.length = out.length + 2 ∧
    (∀ k < out.length, out.getD k false = ins.flatten.getD k false) ∧
    ins.flatten.getD out.length false = true ∧ ins.flatten.getD (out.length + 1) false = false

/-- The wiring diagram that joins the last two input points by a wire and the other input
points to the output points of the same numbers. -/
def glueLastWiring (ins : List (List Bool)) (out : List Bool) (h : IsGlueLast ins out) :
    WiringDiagram ins out :=
  WiringDiagram.ofFun (glueFun out.length)
    (by
      intro p hp
      rw [length_wireStops, h.1] at hp ⊢
      unfold glueFun
      split_ifs <;> omega)
    (by
      intro p hp
      rw [length_wireStops, h.1] at hp
      unfold glueFun
      split_ifs <;> omega)
    (by
      intro p hp
      rw [length_wireStops, h.1] at hp
      by_cases h1 : p < out.length
      · have hf : glueFun out.length p = out.length + p := by
          unfold glueFun
          rw [if_pos h1]
        rw [hf, getD_wireStops_of_lt h1, getD_wireStops_of_ge (by omega),
          Nat.add_sub_cancel_left, h.2.1 p h1]
      · by_cases h2 : p < out.length + out.length
        · have hf : glueFun out.length p = p - out.length := by
            unfold glueFun
            rw [if_neg h1, if_pos h2]
          rw [hf, getD_wireStops_of_lt (by omega), getD_wireStops_of_ge (by omega),
            h.2.1 _ (by omega), Bool.not_not]
        · by_cases h3 : p = out.length + out.length
          · have hf : glueFun out.length p = out.length + out.length + 1 := by
              unfold glueFun
              rw [if_neg h1, if_neg h2, if_pos h3]
            have e1 : out.length + out.length + 1 - out.length = out.length + 1 := by omega
            have e2 : p - out.length = out.length := by omega
            rw [hf, getD_wireStops_of_ge (by omega), getD_wireStops_of_ge (by omega), e1, e2,
              h.2.2.1, h.2.2.2]
            rfl
          · have hf : glueFun out.length p = out.length + out.length := by
              unfold glueFun
              rw [if_neg h1, if_neg h2, if_neg h3]
            have e1 : out.length + out.length - out.length = out.length := by omega
            have e2 : p - out.length = out.length + 1 := by omega
            rw [hf, getD_wireStops_of_ge (by omega), getD_wireStops_of_ge (by omega), e1, e2,
              h.2.2.1, h.2.2.2]
            rfl)

/-- The wires of the wiring diagram that glues the last two tangle ends, up to their order:
the wire between the last two input points, and one wire for every other input point. -/
theorem strands_ofWiring_glueLastWiring_perm (h : IsGlueLast ins out) :
    (ofWiring (glueLastWiring ins out h) : Diagram σ).strands.Perm
      ((End.tangle (out.length + out.length), [], End.tangle (out.length + out.length + 1)) ::
        (List.range out.length).map
          (passWire out.length id fun k => ins.flatten.getD k false)) := by
  unfold glueLastWiring
  rw [strands_ofWiring_ofFun]
  have hw : ∀ k, (passWire out.length id (fun k => ins.flatten.getD k false) k).1 =
      End.tangle (out.length + k) ∨
      (passWire out.length id (fun k => ins.flatten.getD k false) k).1 = End.tangle k := by
    intro k
    unfold passWire
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 ?_
  · exact (List.nodup_range.filter _).map fun a b hab => Sum.inl.inj (Prod.mk.inj hab).1
  · refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨k, hk, e⟩ := List.mem_map.1 hmem
      have hk' := List.mem_range.1 hk
      have e1 : (passWire out.length id (fun k => ins.flatten.getD k false) k).1 =
          End.tangle (out.length + out.length) := by rw [e]
      rcases hw k with h1 | h1
      · have := Sum.inl.inj (h1.symm.trans e1)
        omega
      · have := Sum.inl.inj (h1.symm.trans e1)
        omega
    · refine List.Nodup.map_on (fun k hk k' hk' e => ?_) List.nodup_range
      have hk1 := List.mem_range.1 hk
      have hk2 := List.mem_range.1 hk'
      have e1 : (passWire out.length id (fun k => ins.flatten.getD k false) k).1 =
          (passWire out.length id (fun k => ins.flatten.getD k false) k').1 := by rw [e]
      rcases hw k with h1 | h1 <;> rcases hw k' with h2 | h2
      · have := Sum.inl.inj (h1.symm.trans (e1.trans h2))
        omega
      · have := Sum.inl.inj (h1.symm.trans (e1.trans h2))
        omega
      · have := Sum.inl.inj (h1.symm.trans (e1.trans h2))
        omega
      · exact Sum.inl.inj (h1.symm.trans (e1.trans h2))
  · intro s
    simp only [List.mem_map, List.mem_filter, List.mem_range, List.mem_cons]
    constructor
    · rintro ⟨p, ⟨hp, hst⟩, rfl⟩
      rw [length_wireStops, h.1] at hp
      by_cases h1 : p < out.length
      · rw [getD_wireStops_of_lt h1, h.2.1 p h1] at hst
        refine Or.inr ⟨p, h1, ?_⟩
        have hd : ¬ins.flatten.getD p false = true := by simpa using hst
        unfold passWire glueFun
        rw [if_neg hd, if_pos h1]
        rfl
      · by_cases h2 : p < out.length + out.length
        · rw [getD_wireStops_of_ge (by omega)] at hst
          refine Or.inr ⟨p - out.length, by omega, ?_⟩
          have hd : ins.flatten.getD (p - out.length) false = true := by simpa using hst
          unfold passWire glueFun
          rw [if_pos hd, if_neg h1, if_pos h2, Nat.add_sub_cancel' (by omega)]
          rfl
        · by_cases h3 : p = out.length + out.length
          · refine Or.inl ?_
            unfold glueFun
            rw [if_neg h1, if_neg h2, if_pos h3, h3]
          · exfalso
            have e2 : p - out.length = out.length + 1 := by omega
            rw [getD_wireStops_of_ge (by omega), e2, h.2.2.2] at hst
            exact absurd hst (by decide)
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · refine ⟨out.length + out.length, ⟨by rw [length_wireStops, h.1]; omega, ?_⟩, ?_⟩
        · have e1 : out.length + out.length - out.length = out.length := by omega
          rw [getD_wireStops_of_ge (by omega), e1, h.2.2.1]
          rfl
        · unfold glueFun
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      · by_cases hd : ins.flatten.getD k false = true
        · refine ⟨out.length + k, ⟨by rw [length_wireStops, h.1]; omega, ?_⟩, ?_⟩
          · rw [getD_wireStops_of_ge (by omega), Nat.add_sub_cancel_left, hd]
            rfl
          · unfold passWire glueFun
            rw [if_pos hd, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
            rfl
        · refine ⟨k, ⟨by rw [length_wireStops, h.1]; omega, ?_⟩, ?_⟩
          · rw [getD_wireStops_of_lt hk, h.2.1 k hk]
            simpa using hd
          · unfold passWire glueFun
            rw [if_neg hd, if_pos hk]
            rfl

/-- Gluing two tangle ends lowers by one the numbers of the ends of a diagram placed between
the two. -/
theorem glueEnd_map_add_of_between {i j c : ℕ} {ε : End}
    (hε : ∀ l, ε = End.tangle l → i < l + (c + 1) ∧ l + (c + 1) < j) :
    glueEnd i j (End.map (· + (c + 1)) id id ε) = End.map (· + c) id id ε := by
  rcases ε with l | ⟨v, k⟩ | e
  · obtain ⟨h1, h2⟩ := hε l rfl
    refine (glueEnd_tangle_of_between h1 h2).trans (congrArg End.tangle ?_)
    change l + (c + 1) - 1 = l + c
    omega
  · rfl
  · rfl

/-- Among edges with pairwise different ends, the ends of the first two edges are different
from each other and from the ends of the other edges. -/
theorem nodup_endsOf_cons_cons {U V : Strand} {A : List Strand}
    (h : (endsOf (U :: V :: A)).Nodup) :
    (endsOf ((U.1, U.2.1 ++ V.2.1, V.2.2) :: A)).Nodup ∧ U.1 ≠ U.2.2 ∧ U.1 ≠ V.1 ∧
      V.2.2 ≠ U.2.2 ∧ V.2.2 ≠ V.1 ∧
      ∀ s ∈ A, s.1 ≠ U.2.2 ∧ s.1 ≠ V.1 ∧ s.2.2 ≠ U.2.2 ∧ s.2.2 ≠ V.1 := by
  have he : endsOf (U :: V :: A) = U.1 :: U.2.2 :: V.1 :: V.2.2 :: endsOf A := rfl
  have he' : endsOf ((U.1, U.2.1 ++ V.2.1, V.2.2) :: A) = U.1 :: V.2.2 :: endsOf A := rfl
  rw [he] at h
  rw [he']
  simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, h11⟩ := h
  have hmem : ∀ s ∈ A, s.1 ∈ endsOf A ∧ s.2.2 ∈ endsOf A :=
    fun s hs => ⟨List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩,
      List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  refine ⟨⟨⟨h3, h4⟩, h10, h11⟩, h1, h2, fun e => h6 e.symm, fun e => h8 e.symm,
    fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun e => h7 (e ▸ (hmem s hs).1)
  · exact fun e => h9 (e ▸ (hmem s hs).1)
  · exact fun e => h7 (e ▸ (hmem s hs).2)
  · exact fun e => h9 (e ▸ (hmem s hs).2)

/-- **The first two gluings.** In a diagram made of the wire between the last two input
points, the wires that pass through and the edges of a diagram, gluing the last two input
points joins the edge `U` that stops at the last end but one to the edge `V` that starts at
the last end, and leads to the state in which the other input points are to be glued. -/
theorem strandPerm_contract_contract_glue {n : ℕ} {dir : ℕ → Bool} {E : Diagram σ}
    (hE : E.HasSkeleton) (hends : E.ends = n + 2 * (n + 2)) {U V : Strand} {A : List Strand}
    (hp : E.strands.Perm ((End.tangle (n + n), [], End.tangle (n + n + 1)) ::
      ((List.range n).map (passWire n id dir) ++
        (U :: V :: A).map (relS (End.map (· + (n + (n + 1) + 1)) id id)))))
    (hU : U.2.2 = End.tangle n) (hV : V.1 = End.tangle (n + 1))
    (lowU : ∀ l, U.1 = End.tangle l → l < n) (lowV : ∀ l, V.2.2 = End.tangle l → l < n)
    (lowA : ∀ s ∈ A, (∀ l, s.1 = End.tangle l → l < n) ∧ ∀ l, s.2.2 = End.tangle l → l < n) :
    StrandPerm (passState n id dir E.vertices E.caps
      (((U.1, U.2.1 ++ V.2.1, V.2.2) :: A).map (relS (End.map (· + n) id id))) E.loops
      E.chords n)
      (contract (n + n) (n + 2 * n + 1) (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E)) := by
  -- the wires that pass through are not renamed
  have hwires : ∀ (i j : ℕ), n + n ≤ i → n + n ≤ j →
      ((List.range n).map (passWire n id dir)).map (relS (glueEnd i j)) =
        (List.range n).map (passWire n id dir) := by
    intro i j hi hj
    rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < n := List.mem_range.1 hk
    have h1 : glueEnd i j (End.tangle (n + k)) = End.tangle (n + k) :=
      glueEnd_tangle_of_lt (by omega) (by omega)
    have h2 : glueEnd i j (End.tangle k) = End.tangle k :=
      glueEnd_tangle_of_lt (by omega) (by omega)
    change relS (glueEnd i j) (passWire n id dir k) = passWire n id dir k
    unfold passWire relS
    split_ifs
    · simp only [h1, h2, id]
    · simp only [h1, h2, id]
  have hγ1 : ∀ ε : End, (∀ l, ε = End.tangle l → l ≤ n) →
      glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
        (End.map (· + (n + (n + 1) + 1)) id id ε) = End.map (· + (n + (n + 1))) id id ε :=
    fun ε hε => glueEnd_map_add_of_between fun l hl => by
      have := hε l hl
      exact ⟨by omega, by omega⟩
  have hγ2 : ∀ ε : End, (∀ l, ε = End.tangle l → l < n) →
      glueEnd (n + n) (n + 2 * n + 1)
        (End.map (· + (n + (n + 1))) id id ε) = End.map (· + (n + n)) id id ε :=
    fun ε hε => glueEnd_map_add_of_between (c := n + n) fun l hl => by
      have := hε l hl
      exact ⟨by omega, by omega⟩
  -- the first gluing
  have hp1 : E.strands.Perm ((End.tangle (n + n), [], End.tangle (n + n + 1)) ::
      relS (End.map (· + (n + (n + 1) + 1)) id id) V ::
        ((List.range n).map (passWire n id dir) ++
          relS (End.map (· + (n + (n + 1) + 1)) id id) U ::
            A.map (relS (End.map (· + (n + (n + 1) + 1)) id id)))) := by
    refine hp.trans (List.Perm.cons _ ?_)
    rw [List.map_cons, List.map_cons]
    have h1 := List.perm_middle (a := relS (End.map (· + (n + (n + 1) + 1)) id id) V)
      (l₁ := (List.range n).map (passWire n id dir) ++
        [relS (End.map (· + (n + (n + 1) + 1)) id id) U])
      (l₂ := A.map (relS (End.map (· + (n + (n + 1) + 1)) id id)))
    simpa only [List.append_assoc, List.singleton_append] using h1
  have hyb1 : (relS (End.map (· + (n + (n + 1) + 1)) id id) V).1 =
      End.tangle (n + 2 * (n + 1) + 1) := by
    change End.map (· + (n + (n + 1) + 1)) id id V.1 = _
    rw [hV]
    refine congrArg End.tangle ?_
    change n + 1 + (n + (n + 1) + 1) = _
    omega
  have hxy1 : ((End.tangle (n + n), ([] : List Mark), End.tangle (n + n + 1)) : Strand) ≠
      relS (End.map (· + (n + (n + 1) + 1)) id id) V := by
    intro e
    have e' : End.tangle (n + n) = End.tangle (n + 2 * (n + 1) + 1) :=
      (congrArg (fun s : Strand => s.1) e).trans hyb1
    have := Sum.inl.inj e'
    omega
  have key1 := strandPerm_contract_of_perm hE (i := n + (n + 1)) (j := n + 2 * (n + 1) + 1)
    (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) hp1 hxy1 rfl hyb1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := key1
  have e1' : (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).ends = E.ends - 2 := e1
  have hS1 : (((End.tangle (n + n), ([] : List Mark) ++
      (relS (End.map (· + (n + (n + 1) + 1)) id id) V).2.1,
      (relS (End.map (· + (n + (n + 1) + 1)) id id) V).2.2) ::
        ((List.range n).map (passWire n id dir) ++
          relS (End.map (· + (n + (n + 1) + 1)) id id) U ::
            A.map (relS (End.map (· + (n + (n + 1) + 1)) id id)))).map
              (relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)))) =
      (End.tangle (n + n), V.2.1, End.map (· + (n + (n + 1))) id id V.2.2) ::
        ((List.range n).map (passWire n id dir) ++
          relS (End.map (· + (n + (n + 1))) id id) U ::
            A.map (relS (End.map (· + (n + (n + 1))) id id))) := by
    rw [List.map_cons, List.map_append, List.map_cons,
      hwires _ _ (by omega) (by omega), List.map_map]
    have hhead : relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1))
        (End.tangle (n + n), ([] : List Mark) ++
          (relS (End.map (· + (n + (n + 1) + 1)) id id) V).2.1,
          (relS (End.map (· + (n + (n + 1) + 1)) id id) V).2.2) =
        (End.tangle (n + n), V.2.1, End.map (· + (n + (n + 1))) id id V.2.2) := by
      change (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1) (End.tangle (n + n)),
        [] ++ V.2.1, glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id V.2.2)) = _
      rw [glueEnd_tangle_of_lt (by omega) (by omega), List.nil_append,
        hγ1 _ fun l hl => (lowV l hl).le]
    have hUs : relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1))
        (relS (End.map (· + (n + (n + 1) + 1)) id id) U) =
        relS (End.map (· + (n + (n + 1))) id id) U := by
      change (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id U.1), U.2.1,
        glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id U.2.2)) = _
      rw [hγ1 _ fun l hl => (lowU l hl).le,
        hγ1 _ fun l hl => (Sum.inl.inj (hU.symm.trans hl)).symm.le]
      rfl
    have hAs : A.map (relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)) ∘
        relS (End.map (· + (n + (n + 1) + 1)) id id)) =
        A.map (relS (End.map (· + (n + (n + 1))) id id)) := by
      refine List.map_congr_left fun s hs => ?_
      change (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id s.1), s.2.1,
        glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id s.2.2)) = _
      rw [hγ1 _ fun l hl => ((lowA s hs).1 l hl).le,
        hγ1 _ fun l hl => ((lowA s hs).2 l hl).le]
      rfl
    rw [hhead, hUs, hAs]
  -- the second gluing
  have hsk1 : (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).HasSkeleton := hE.contract _ _
  have hp2 : (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).strands.Perm
      (relS (End.map (· + (n + (n + 1))) id id) U ::
        (End.tangle (n + n), V.2.1, End.map (· + (n + (n + 1))) id id V.2.2) ::
          ((List.range n).map (passWire n id dir) ++
            A.map (relS (End.map (· + (n + (n + 1))) id id)))) := by
    have e6' := e6
    change _ = _ at hS1
    change List.Perm _ (List.map _ _) at e6'
    rw [hS1] at e6'
    exact e6'.trans ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _))
  have hxa2 : (relS (End.map (· + (n + (n + 1))) id id) U).2.2 =
      End.tangle (n + 2 * n + 1) := by
    change End.map (· + (n + (n + 1))) id id U.2.2 = _
    rw [hU]
    refine congrArg End.tangle ?_
    change n + (n + (n + 1)) = _
    omega
  have hxy2 : relS (End.map (· + (n + (n + 1))) id id) U ≠
      (End.tangle (n + n), V.2.1, End.map (· + (n + (n + 1))) id id V.2.2) := by
    intro e
    have e' : End.map (· + (n + (n + 1))) id id U.1 = End.tangle (n + n) :=
      congrArg (fun s : Strand => s.1) e
    obtain ⟨l₀, -, h⟩ := exists_of_map_add_eq_tangle e'
    omega
  have key2 := strandPerm_contract_of_perm hsk1 (i := n + n) (j := n + 2 * n + 1)
    (by omega) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩) hp2 hxy2 hxa2 rfl
  refine StrandPerm.trans (e := _) ?_ key2
  refine ⟨?_, e2, e3, e4, e5, ?_⟩
  · change (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).ends - 2 = n + 2 * n
    omega
  · change ((((relS (End.map (· + (n + (n + 1))) id id) U).1,
        (relS (End.map (· + (n + (n + 1))) id id) U).2.1 ++ V.2.1,
        End.map (· + (n + (n + 1))) id id V.2.2) ::
          ((List.range n).map (passWire n id dir) ++
            A.map (relS (End.map (· + (n + (n + 1))) id id)))).map
              (relS (glueEnd (n + n) (n + 2 * n + 1)))).Perm
      ((List.range n).map (passWire n id dir) ++
        (((U.1, U.2.1 ++ V.2.1, V.2.2) :: A).map (relS (End.map (· + n) id id))).map
          (relS (End.map (passLabel n n id) id id)))
    have hL : ((((relS (End.map (· + (n + (n + 1))) id id) U).1,
        (relS (End.map (· + (n + (n + 1))) id id) U).2.1 ++ V.2.1,
        End.map (· + (n + (n + 1))) id id V.2.2) ::
          ((List.range n).map (passWire n id dir) ++
            A.map (relS (End.map (· + (n + (n + 1))) id id)))).map
              (relS (glueEnd (n + n) (n + 2 * n + 1)))) =
        (End.map (· + (n + n)) id id U.1, U.2.1 ++ V.2.1,
          End.map (· + (n + n)) id id V.2.2) ::
          ((List.range n).map (passWire n id dir) ++
            A.map (relS (End.map (· + (n + n)) id id))) := by
      rw [List.map_cons, List.map_append, hwires _ _ (by omega) (by omega), List.map_map]
      have hhead : relS (glueEnd (n + n) (n + 2 * n + 1))
          ((relS (End.map (· + (n + (n + 1))) id id) U).1,
            (relS (End.map (· + (n + (n + 1))) id id) U).2.1 ++ V.2.1,
            End.map (· + (n + (n + 1))) id id V.2.2) =
          (End.map (· + (n + n)) id id U.1, U.2.1 ++ V.2.1,
            End.map (· + (n + n)) id id V.2.2) := by
        change (glueEnd (n + n) (n + 2 * n + 1) (End.map (· + (n + (n + 1))) id id U.1),
          U.2.1 ++ V.2.1,
          glueEnd (n + n) (n + 2 * n + 1) (End.map (· + (n + (n + 1))) id id V.2.2)) = _
        rw [hγ2 _ lowU, hγ2 _ lowV]
      have hAs : A.map (relS (glueEnd (n + n) (n + 2 * n + 1)) ∘
          relS (End.map (· + (n + (n + 1))) id id)) =
          A.map (relS (End.map (· + (n + n)) id id)) := by
        refine List.map_congr_left fun s hs => ?_
        change (glueEnd (n + n) (n + 2 * n + 1) (End.map (· + (n + (n + 1))) id id s.1),
          s.2.1,
          glueEnd (n + n) (n + 2 * n + 1) (End.map (· + (n + (n + 1))) id id s.2.2)) = _
        rw [hγ2 _ (lowA s hs).1, hγ2 _ (lowA s hs).2]
        rfl
      rw [hhead, hAs]
    have hR : (((U.1, U.2.1 ++ V.2.1, V.2.2) :: A).map (relS (End.map (· + n) id id))).map
        (relS (End.map (passLabel n n id) id id)) =
        (End.map (· + (n + n)) id id U.1, U.2.1 ++ V.2.1,
          End.map (· + (n + n)) id id V.2.2) ::
          A.map (relS (End.map (· + (n + n)) id id)) := by
      rw [List.map_map, List.map_cons]
      have hhead : (relS (End.map (passLabel n n id) id id) ∘ relS (End.map (· + n) id id))
          (U.1, U.2.1 ++ V.2.1, V.2.2) =
          (End.map (· + (n + n)) id id U.1, U.2.1 ++ V.2.1,
            End.map (· + (n + n)) id id V.2.2) := by
        change (End.map (passLabel n n id) id id (End.map (· + n) id id U.1), U.2.1 ++ V.2.1,
          End.map (passLabel n n id) id id (End.map (· + n) id id V.2.2)) = _
        rw [map_passLabel_map_add lowU, map_passLabel_map_add lowV]
      have hAs : A.map (relS (End.map (passLabel n n id) id id) ∘
          relS (End.map (· + n) id id)) = A.map (relS (End.map (· + (n + n)) id id)) := by
        refine List.map_congr_left fun s hs => ?_
        change (End.map (passLabel n n id) id id (End.map (· + n) id id s.1), s.2.1,
          End.map (passLabel n n id) id id (End.map (· + n) id id s.2.2)) = _
        rw [map_passLabel_map_add (lowA s hs).1, map_passLabel_map_add (lowA s hs).2]
        rfl
      rw [hhead, hAs]
    rw [hL, hR]
    exact List.perm_middle.symm

/-- Renaming the tangle ends, the vertices and the caps by the identity does nothing. -/
theorem _root_.WFoamB.End.map_id_id_id (ε : End) : End.map id id id ε = ε := by
  rcases ε with l | ⟨v, k⟩ | c <;> rfl

/-- **The wiring diagram that glues the last two tangle ends joins two edges.** On a valid
diagram in which the edge `U` stops at the last tangle end but one and the edge `V` starts
at the last tangle end, the wiring diagram that joins its last two input points acts by
replacing the two edges by one, with the word of `U` followed by the word of `V`; the other
edges and the numbers of the other tangle ends do not change, up to the order of the
edges. -/
theorem strandPerm_rewire_glueLastWiring (h : IsGlueLast ins out) {d : Diagram σ}
    (hd : d.Valid) (hb : d.boundary = ins.flatten) {U V : Strand} {A : List Strand}
    (hp : d.strands.Perm (U :: V :: A)) (hU : U.2.2 = End.tangle out.length)
    (hV : V.1 = End.tangle (out.length + 1)) :
    StrandPerm (mk out.length d.vertices d.caps ((U.1, U.2.1 ++ V.2.1, V.2.2) :: A) d.loops
      d.chords) (rewire (glueLastWiring ins out h) d) := by
  have hends : d.ends = out.length + 2 := by rw [← length_boundary, hb, h.1]
  have hLw : (wireStops ins out).length = out.length + (out.length + 1) + 1 := by
    rw [length_wireStops, h.1]
    omega
  have hsk : d.HasSkeleton := hd.1
  have hnd : (endsOf (U :: V :: A)).Nodup :=
    (endsOf_perm hp).nodup_iff.1 hsk.nodup_strandEnds
  obtain ⟨hndJ, hU1, hU2, hV1, hV2, hA⟩ := nodup_endsOf_cons_cons hnd
  have hUm : U ∈ d.strands := hp.symm.subset List.mem_cons_self
  have hVm : V ∈ d.strands := hp.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hAm : ∀ s ∈ A, s ∈ d.strands := fun s hs =>
    hp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
  have low : ∀ {s : Strand}, s ∈ d.strands → ∀ {ε : End}, (s.1 = ε ∨ s.2.2 = ε) →
      ε ≠ U.2.2 → ε ≠ V.1 → ∀ l, ε = End.tangle l → l < out.length := by
    intro s hs ε hε h1 h2 l hl
    have h3 : l < d.ends :=
      hsk.lt_ends_of_mem hs (hε.imp (fun e => e.trans hl) fun e => e.trans hl)
    have h4 : l ≠ out.length := fun e => h1 (by rw [hl, e, hU])
    have h5 : l ≠ out.length + 1 := fun e => h2 (by rw [hl, e, hV])
    omega
  have lowU : ∀ l, U.1 = End.tangle l → l < out.length := low hUm (Or.inl rfl) hU1 hU2
  have lowV : ∀ l, V.2.2 = End.tangle l → l < out.length := low hVm (Or.inr rfl) hV1 hV2
  have lowA : ∀ s ∈ A, (∀ l, s.1 = End.tangle l → l < out.length) ∧
      ∀ l, s.2.2 = End.tangle l → l < out.length := fun s hs =>
    ⟨low (hAm s hs) (Or.inl rfl) (hA s hs).1 (hA s hs).2.1,
      low (hAm s hs) (Or.inr rfl) (hA s hs).2.2.1 (hA s hs).2.2.2⟩
  -- the disjoint union of the wires and the diagram
  have hsk0 : (juxt (ofWiring (glueLastWiring ins out h)) d).HasSkeleton :=
    ((valid_ofWiring _).juxt hd).1
  have hends0 : (juxt (ofWiring (glueLastWiring ins out h)) d).ends =
      out.length + 2 * (out.length + 2) := by
    rw [juxt_ofWiring_eq _ rfl]
    change (wireStops ins out).length + d.ends = _
    rw [hLw, hends]
    omega
  have hp0 : (juxt (ofWiring (glueLastWiring ins out h)) d).strands.Perm
      ((End.tangle (out.length + out.length), [], End.tangle (out.length + out.length + 1)) ::
        ((List.range out.length).map
            (passWire out.length id fun k => ins.flatten.getD k false) ++
          (U :: V :: A).map
            (relS (End.map (· + (out.length + (out.length + 1) + 1)) id id)))) := by
    rw [juxt_ofWiring_eq _ rfl]
    change ((ofWiring (glueLastWiring ins out h) : Diagram σ).strands ++
      d.strands.map (relS (End.map (· + (wireStops ins out).length) id id))).Perm _
    rw [hLw]
    exact (strands_ofWiring_glueLastWiring_perm h).append (hp.map _)
  have hv : (juxt (ofWiring (glueLastWiring ins out h)) d).vertices = d.vertices := by
    rw [juxt_ofWiring_eq _ rfl]
    rfl
  have hc : (juxt (ofWiring (glueLastWiring ins out h)) d).caps = d.caps := by
    rw [juxt_ofWiring_eq _ rfl]
    rfl
  have hl : (juxt (ofWiring (glueLastWiring ins out h)) d).loops = d.loops := by
    rw [juxt_ofWiring_eq _ rfl]
    rfl
  have hch : (juxt (ofWiring (glueLastWiring ins out h)) d).chords = d.chords := by
    rw [juxt_ofWiring_eq _ rfl]
    rfl
  have key := strandPerm_contract_contract_glue hsk0 hends0 hp0 hU hV lowU lowV lowA
  rw [hv, hc, hl, hch] at key
  -- the edges after the first two gluings are ready for the other gluings
  have hR : PassReady out.length out.length (fun k => ins.flatten.getD k false)
      (((U.1, U.2.1 ++ V.2.1, V.2.2) :: A).map (relS (End.map (· + out.length) id id))) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [endsOf_map_relS]
      exact hndJ.map (End.map_injective (add_left_injective _) Function.injective_id
        Function.injective_id)
    · intro s hs l hl
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
      have hlow : (∀ l, s₀.1 = End.tangle l → l < out.length) ∧
          ∀ l, s₀.2.2 = End.tangle l → l < out.length := by
        rcases List.mem_cons.1 hs₀ with h0 | hs₁
        · rw [h0]
          exact ⟨lowU, lowV⟩
        · exact lowA s₀ hs₁
      rcases hl with hl | hl
      · obtain ⟨l₀, h1, rfl⟩ := exists_of_map_add_eq_tangle hl
        have := hlow.1 l₀ h1
        omega
      · obtain ⟨l₀, h1, rfl⟩ := exists_of_map_add_eq_tangle hl
        have := hlow.2 l₀ h1
        omega
    · intro m hm
      change if ins.flatten.getD m false = true then _ else _
      rw [← hb, getD_boundary (by omega)]
      by_cases ho : d.isOut (End.tangle m) = true
      · rw [if_pos ho]
        obtain ⟨s₀, hs₀, he⟩ := List.mem_map.1 (isOut_iff.1 ho)
        have ht : ∃ t ∈ (U.1, U.2.1 ++ V.2.1, V.2.2) :: A, t.2.2 = End.tangle m := by
          rcases List.mem_cons.1 (hp.subset hs₀) with h0 | hs₂
          · exfalso
            rw [h0] at he
            have := Sum.inl.inj (hU.symm.trans he)
            omega
          · rcases List.mem_cons.1 hs₂ with h0 | hs₃
            · rw [h0] at he
              exact ⟨_, List.mem_cons_self, he⟩
            · exact ⟨s₀, List.mem_cons_of_mem _ hs₃, he⟩
        obtain ⟨t, ht, hte⟩ := ht
        refine List.mem_map.2 ⟨relS (End.map (· + out.length) id id) t,
          List.mem_map_of_mem ht, ?_⟩
        change End.map (· + out.length) id id t.2.2 = End.tangle (out.length + m)
        rw [hte]
        exact congrArg End.tangle (Nat.add_comm m _)
      · rw [if_neg ho]
        have h1 : End.tangle m ∈ d.starts :=
          (hsk.mem_starts_iff (by omega)).2 fun h' => ho (isOut_iff.2 h')
        obtain ⟨s₀, hs₀, he⟩ := List.mem_map.1 h1
        have ht : ∃ t ∈ (U.1, U.2.1 ++ V.2.1, V.2.2) :: A, t.1 = End.tangle m := by
          rcases List.mem_cons.1 (hp.subset hs₀) with h0 | hs₂
          · rw [h0] at he
            exact ⟨_, List.mem_cons_self, he⟩
          · rcases List.mem_cons.1 hs₂ with h0 | hs₃
            · exfalso
              rw [h0] at he
              have := Sum.inl.inj (hV.symm.trans he)
              omega
            · exact ⟨s₀, List.mem_cons_of_mem _ hs₃, he⟩
        obtain ⟨t, ht, hte⟩ := ht
        refine List.mem_map.2 ⟨relS (End.map (· + out.length) id id) t,
          List.mem_map_of_mem ht, ?_⟩
        change End.map (· + out.length) id id t.1 = End.tangle (out.length + m)
        rw [hte]
        exact congrArg End.tangle (Nat.add_comm m _)
  have hsk2 := key.symm.hasSkeleton ((hsk0.contract _ _).contract _ _)
  have core := strandPerm_contractLast_passState (π := id) (fun c hc => hc) hR out.length
    le_rfl hsk2
  have h2 := StrandPerm.contractLast out.length out.length key hsk2
  unfold rewire
  rw [if_pos hb, h.1]
  refine StrandPerm.trans (e := _) ?_ (core.trans h2)
  refine ⟨rfl, rfl, rfl, rfl, rfl, List.Perm.of_eq ?_⟩
  change [] ++ (((U.1, U.2.1 ++ V.2.1, V.2.2) :: A).map
    (relS (End.map (· + out.length) id id))).map
      (relS (End.map (passLabel out.length 0 id) id id)) = (U.1, U.2.1 ++ V.2.1, V.2.2) :: A
  rw [List.nil_append, List.map_map]
  have hid : ∀ s : Strand, (relS (End.map (passLabel out.length 0 id) id id) ∘
      relS (End.map (· + out.length) id id)) s = s := by
    intro s
    change (End.map (passLabel out.length 0 id) id id (End.map (· + out.length) id id s.1),
      s.2.1, End.map (passLabel out.length 0 id) id id (End.map (· + out.length) id id s.2.2)) =
      s
    rw [map_passLabel_zero_map_add, map_passLabel_zero_map_add, End.map_id_id_id,
      End.map_id_id_id]
  rw [List.map_congr_left fun s _ => hid s, List.map_id']

end Diagram

end WFoamB
