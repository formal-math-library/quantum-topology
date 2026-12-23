/-
Tracks in the insides conjugate the retracted darts into the edges.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.EdgePaths

/-!
# Inner tracks

Every node has a path in its inside from the base.  As the insides are simply connected in the
complex, these paths conjugate a retracted dart into its edge.

## Main definitions

* `PatternedComplex.Pattern.innerPath`.

## Main results

* `PatternedComplex.Pattern.IsInside.moves_edgePath`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (In : P.SplitNode → Prop)

/-- A path in the inside from the base to a node. -/
noncomputable def innerPath (u : P.SplitNode) : List P.SplitNode :=
  open Classical in
  if h : In u ∧ ∃ l : List P.SplitNode, l.head? = some (base P s In u) ∧ l.getLast? = some u ∧
      l.IsChain (P.InsideStep s In) ∧
      l.length ≤ 2 * Fintype.card (Point P.count) + C.size then h.2.choose
  else [u]

variable {P s In}

/-- Outside the path stands still. -/
theorem innerPath_of_not {u : P.SplitNode} (h : ¬ In u) : innerPath P s In u = [u] :=
  dif_neg fun e => h e.1

/-- The path from the base. -/
theorem IsInside.innerPath_spec (hIn : P.IsInside s In) (u : P.SplitNode) :
    (innerPath P s In u).head? = some (base P s In u) ∧
      (innerPath P s In u).getLast? = some u ∧
      (innerPath P s In u).IsChain (P.InsideStep s In) ∧
      (innerPath P s In u).length ≤ 2 * Fintype.card (Point P.count) + C.size + 1 := by
  classical
  by_cases hu : In u
  · have hex : In u ∧ ∃ l : List P.SplitNode, l.head? = some (base P s In u) ∧
        l.getLast? = some u ∧ l.IsChain (P.InsideStep s In) ∧
        l.length ≤ 2 * Fintype.card (Point P.count) + C.size := by
      obtain ⟨q, c, e, -, -, hreach⟩ := hIn.exists_base hu
      have hfin : Finite C.Vertex := Quotient.finite _
      have := Fintype.ofFinite C.Vertex
      have hcard : Fintype.card P.SplitNode ≤ 2 * Fintype.card (Point P.count) + C.size := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
        have := Fintype.card_le_of_surjective (C.vertexOf) Quotient.mk_surjective
        rw [Fintype.card_fin] at this
        omega
      obtain ⟨l, h₀, h₁, h₂, h₃⟩ := exists_chain_length_le_card (fun _ _ => hIn.insideStep_symm)
        ((Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hreach).symm)
      exact ⟨hu, l, by rw [h₀, e], h₁, h₂, h₃.trans hcard⟩
    rw [innerPath, dif_pos hex]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hex.2.choose_spec
    exact ⟨h₁, h₂, h₃, h₄.trans (Nat.le_succ _)⟩
  · rw [innerPath_of_not hu, base_of_not hu]
    exact ⟨rfl, rfl, List.isChain_singleton _, by simp⟩

/-- The steps of an inside are edges of the complex. -/
theorem InsideStep.cellFill {u v : P.SplitNode} (h : P.InsideStep s In u v) :
    C.CellFill (P.nodeVertex u) (P.nodeVertex u) (P.nodeVertex v) := by
  rcases h with ⟨h, -⟩ | ⟨p, q, b, h, -, rfl, rfl⟩ | ⟨p, b, -, rfl, rfl⟩
  · exact h.cellFill
  · exact (show P.SplitStep s _ _ from Or.inl ⟨p, q, b, h, rfl, rfl⟩).cellFill
  · exact cellFill_self (C := C) _

section

variable (hIn : P.IsInside s In)
include hIn

/-- A closed walk in an inside that may stand still is null. -/
theorem IsInside.null_of_still {u : P.SplitNode} :
    ∀ (k : ℕ) (l : List P.SplitNode), l.length ≤ k → l.head? = some u → l.getLast? = some u →
      (l.IsChain fun x y => P.InsideStep s In x y ∨ x = y) →
      ∃ n, MovesWithin C.CellFill n (l.map P.nodeVertex) [P.nodeVertex u]
  | 0, l, h, h₀, _, _ => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)] at h₀
    simp at h₀
  | k + 1, l, hk, h₀, h₁, hl => by
    by_cases hstrict : l.IsChain (P.InsideStep s In)
    · obtain ⟨t, rfl⟩ := exists_eq_cons h₀
      exact hIn.null u t hstrict h₁
    · have key : ∀ l : List P.SplitNode, ¬ l.IsChain (P.InsideStep s In) →
          (l.IsChain fun x y => P.InsideStep s In x y ∨ x = y) →
          ∃ x a c, l = a ++ x :: x :: c := by
        intro l
        induction l with
        | nil => exact fun h => (h List.isChain_nil).elim
        | cons y l ih =>
          intro h h'
          cases l with
          | nil => exact (h (List.isChain_singleton _)).elim
          | cons z l =>
            obtain ⟨e₁, e₂⟩ := List.isChain_cons_cons.1 h'
            rcases e₁ with e₁ | rfl
            · obtain ⟨x, a, c, e⟩ := ih (fun h'' => h (List.isChain_cons_cons.2 ⟨e₁, h''⟩)) e₂
              exact ⟨x, y :: a, c, by rw [e]; rfl⟩
            · exact ⟨y, [], l, rfl⟩
      obtain ⟨x, a, c, rfl⟩ := key l hstrict hl
      obtain ⟨n, hn⟩ := IsInside.null_of_still k (a ++ x :: c)
        (by simp only [List.length_append, List.length_cons] at hk ⊢; omega)
        (by rw [← h₀]; cases a <;> rfl)
        (by
          rw [← h₁, List.getLast?_append, List.getLast?_append, List.getLast?_cons_cons])
        (by
          refine List.isChain_append.2 ⟨(List.isChain_append.1 hl).1,
            (List.isChain_cons_cons.1 (List.isChain_append.1 hl).2.1).2, ?_⟩
          simpa using (List.isChain_append.1 hl).2.2)
      refine ⟨_, (MovesWithin.of_move (F := C.CellFill) ?_).trans hn⟩
      simpa using PathMove.repeated (F := C.CellFill) (a.map P.nodeVertex) (c.map P.nodeVertex)
        (P.nodeVertex x)

/-- A path in an inside between two bases is conjugated into a step by the paths from the
bases. -/
theorem IsInside.moves_conj {u v : P.SplitNode} {l : List P.SplitNode}
    (h₀ : l.head? = some (base P s In u)) (h₁ : l.getLast? = some (base P s In v))
    (hl : l.IsChain fun x y => P.InsideStep s In x y ∨ x = y)
    (huv : P.InsideStep s In u v ∨ u = v) :
    ∃ n, MovesWithin C.CellFill n (l.map P.nodeVertex)
      ((innerPath P s In u).map P.nodeVertex ++
        ((innerPath P s In v).map P.nodeVertex).reverse) := by
  obtain ⟨p₀, p₁, p₂, -⟩ := hIn.innerPath_spec u
  obtain ⟨q₀, q₁, q₂, -⟩ := hIn.innerPath_spec v
  set Q := innerPath P s In v
  set R := innerPath P s In u with hR
  have hsymm : ∀ {x y}, (P.InsideStep s In x y ∨ x = y) → P.InsideStep s In y x ∨ y = x :=
    fun e => e.imp hIn.insideStep_symm Eq.symm
  -- the closed walk
  obtain ⟨n, hn⟩ := hIn.null_of_still _ (R ++ Q.reverse ++ l.reverse) le_rfl
    (u := base P s In u) (by rw [List.append_assoc, List.head?_append, p₀]; rfl)
    (by rw [List.getLast?_append, List.getLast?_reverse, h₀]; rfl)
    (by
      refine (((p₂.imp fun _ _ e => Or.inl e).append
        (List.isChain_reverse.2 (q₂.imp fun _ _ e => hsymm (Or.inl e))) fun x hx y hy => ?_).append
          (List.isChain_reverse.2 (hl.imp fun _ _ e => hsymm e)) fun x hx y hy => ?_)
      · rw [p₁, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_reverse, q₁, Option.mem_def, Option.some.injEq] at hy
        exact hx ▸ hy ▸ huv
      · rw [List.getLast?_append, List.getLast?_reverse, q₀] at hx
        rw [List.head?_reverse, h₁, Option.mem_def, Option.some.injEq] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx
        exact Or.inr (hx.symm.trans hy))
  have htrack : IsTrack C.CellFill l.length (l.map P.nodeVertex) (P.nodeVertex (base P s In u))
      (P.nodeVertex (base P s In v)) :=
    ⟨by rw [List.head?_map, h₀]; rfl, by rw [List.getLast?_map, h₁]; rfl,
      (List.isChain_map _).2 (hl.imp fun x y e => IsWalkMap.track_step isFaceRel_cellFill
        (e.elim (fun e => e.cellFill) fun e => e ▸ cellFill_self _)), by simp⟩
  simp only [List.map_append, List.map_reverse] at hn
  set l' := l.map P.nodeVertex
  set R' := R.map P.nodeVertex
  set Q' := Q.map P.nodeVertex
  set e := P.nodeVertex (base P s In u)
  have hR' : R'.head? = some e := by simp [R', e, p₀]
  have hlast : (R' ++ Q'.reverse).getLast? = some (P.nodeVertex (base P s In v)) := by
    simp [Q', List.getLast?_append, q₀]
  have hl' : l'.head? = some e := by simp [l', e, h₀]
  obtain ⟨t, ht⟩ := exists_eq_cons hl'
  have e₁ : MovesWithin C.CellFill 1 ([e] ++ l') l' := by
    rw [ht]
    exact MovesWithin.of_move (PathMove.repeated (F := C.CellFill) [] t e)
  have e₂ : MovesWithin C.CellFill n ([e] ++ l') (R' ++ Q'.reverse ++ l'.reverse ++ l') :=
    hn.symm.append_right l'
  have e₃ := (htrack.moves_reverse_append.append_left (R' ++ Q'.reverse)).trans
    (MovesWithin.repeat_last (F := C.CellFill) hlast).symm
  rw [List.append_assoc (R' ++ Q'.reverse)] at e₂
  exact ⟨_, (e₁.symm.trans e₂).trans e₃⟩

/-- A step of the split graph is conjugated. -/
theorem IsInside.moves_step {u v : P.SplitNode} (h : P.SplitStep s u v) :
    ∃ n, MovesWithin C.CellFill n [retract P s In u, retract P s In v]
      ((innerPath P s In u).map P.nodeVertex ++
        ((innerPath P s In v).map P.nodeVertex).reverse) := by
  by_cases hu : In u
  · exact hIn.moves_conj (l := [base P s In u, base P s In v]) rfl rfl
      (List.isChain_pair.2 (Or.inr (hIn.base_eq hu ((hIn.step_iff _ _ h).1 hu)
        (Or.inl ⟨h, hu⟩)))) (Or.inl (Or.inl ⟨h, hu⟩))
  · have hv : ¬ In v := fun e => hu ((hIn.step_iff _ _ h).2 e)
    rw [retract, retract, innerPath_of_not hu, innerPath_of_not hv, base_of_not hu,
      base_of_not hv]
    exact ⟨0, .refl _ _⟩

/-- A crossing is conjugated. -/
theorem IsInside.moves_jump (p : Point P.count) (b : Bool) :
    ∃ n, MovesWithin C.CellFill n ((jump P s In p b).map P.nodeVertex)
      ((innerPath P s In (.inl (p, b))).map P.nodeVertex ++
        ((innerPath P s In (.inl (p, !b))).map P.nodeVertex).reverse) := by
  obtain ⟨h₀, h₁, -, -, -⟩ := hIn.jump_spec p b
  by_cases hd : P.IsDropped In p
  · have hflip : P.InsideStep s In (.inl (p, b)) (.inl (p, !b)) :=
      Or.inr (Or.inr ⟨p, b, hd, rfl, rfl⟩)
    refine hIn.moves_conj h₀ h₁ ?_ (Or.inl hflip)
    have hpath : ∀ c, In (.inl (p, c)) → ¬ In (.inl (p, !c)) →
        ((jumpPath P s In p c).map fun x => (Sum.inl (x, !c) : P.SplitNode)).IsChain
          fun x y => P.InsideStep s In x y ∨ x = y := by
      intro c hc hc'
      obtain ⟨q, k₀, k₁, k₂, -, -⟩ := hIn.jumpPath_spec hc hc'
      refine (List.isChain_map _).2 (List.IsChain.imp_of_mem_imp (fun x y hx _ e => ?_) k₂)
      exact Or.inl (Or.inr (Or.inl ⟨x, y, !c, e, (hIn.surface_chain c k₀ k₂ x hx).2.1 hd,
        rfl, rfl⟩))
    by_cases hb : In (.inl (p, b)) <;> by_cases hb' : In (.inl (p, !b))
    · rw [jump_of_iff (iff_of_true hb hb')]
      exact List.isChain_pair.2 (Or.inr (hIn.base_eq hb hb' hflip))
    · rw [jump, if_pos ⟨hb, hb'⟩]
      exact List.isChain_reverse.2 ((hpath b hb hb').imp fun x y e =>
        e.imp hIn.insideStep_symm Eq.symm)
    · rw [jump_of_out hb hb']
      simpa using hpath (!b) hb' (by rwa [Bool.not_not])
    · obtain ⟨c, hc⟩ := hd
      cases b <;> cases c <;> simp_all
  · have hb : ∀ c, ¬ In (.inl (p, c)) := fun c e => hd ⟨c, e⟩
    rw [jump_of_iff (iff_of_false (hb _) (hb _)), innerPath_of_not (hb _), innerPath_of_not (hb _),
      base_of_not (hb _), base_of_not (hb _)]
    exact ⟨0, .refl _ _⟩

omit hIn in
/-- Two conjugated paths one after the other. -/
theorem IsInside.moves_join (hIn : P.IsInside s In) {l l' : List C.Vertex}
    {u v v' : P.SplitNode} {z : C.Vertex}
    (hz : l'.head? = some z) (hl : l.getLast? = some z)
    (h : ∃ n, MovesWithin C.CellFill n l ((innerPath P s In u).map P.nodeVertex ++
      ((innerPath P s In v).map P.nodeVertex).reverse))
    (h' : ∃ n, MovesWithin C.CellFill n l' ((innerPath P s In v).map P.nodeVertex ++
      ((innerPath P s In v').map P.nodeVertex).reverse))
    (hv : P.nodeVertex v = P.nodeVertex u ∨ P.nodeVertex v = P.nodeVertex v') :
    ∃ n, MovesWithin C.CellFill n (l ++ l'.tail) ((innerPath P s In u).map P.nodeVertex ++
      ((innerPath P s In v').map P.nodeVertex).reverse) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  obtain ⟨t, rfl⟩ := exists_eq_cons hz
  obtain ⟨q₀, q₁, q₂, -⟩ := hIn.innerPath_spec v
  obtain ⟨-, p₁, -, -⟩ := hIn.innerPath_spec u
  obtain ⟨-, r₁, -, -⟩ := hIn.innerPath_spec v'
  set Q := (innerPath P s In v).map P.nodeVertex
  set R := (innerPath P s In u).map P.nodeVertex
  set S := ((innerPath P s In v').map P.nodeVertex).reverse
  have hQ : IsTrack C.CellFill Q.length Q (P.nodeVertex (base P s In v)) (P.nodeVertex v) :=
    ⟨by simp [Q, q₀], by simp [Q, q₁], (List.isChain_map _).2 (q₂.imp fun x y e =>
      IsWalkMap.track_step isFaceRel_cellFill e.cellFill), le_rfl⟩
  have e₀ : MovesWithin C.CellFill 1 (l ++ t) (l ++ z :: t) :=
    MovesWithin.repeat_join (F := C.CellFill) hl t
  have e₁ : MovesWithin C.CellFill (n + m) (l ++ z :: t) (R ++ Q.reverse ++ (Q ++ S)) :=
    (hn.append_right _).trans (hm.append_left _)
  have e₂ : MovesWithin C.CellFill (2 * Q.length) (R ++ Q.reverse ++ (Q ++ S))
      (R ++ ([P.nodeVertex v] ++ S)) := by
    simpa [List.append_assoc] using hQ.moves_reverse_append.congr R S
  have e₃ : MovesWithin C.CellFill 1 (R ++ ([P.nodeVertex v] ++ S)) (R ++ S) := by
    rcases hv with hv | hv <;> rw [hv]
    · exact (MovesWithin.repeat_join (F := C.CellFill) (by simp [R, p₁]) S).symm
    · obtain ⟨T, hT⟩ := exists_eq_cons (show S.head? = some (P.nodeVertex v') by simp [S, r₁])
      rw [hT]
      exact MovesWithin.of_move (PathMove.repeated (F := C.CellFill) R T _)
  exact ⟨_, ((e₀.trans e₁).trans e₂).trans e₃⟩

/-- The retracted stretch of a dart is conjugated into standing still at its tail. -/
theorem IsInside.moves_along (d : Fin C.size) :
    ∀ k (hk : k ≤ P.count d), ∃ n, MovesWithin C.CellFill n
      ((along P s In d k).map P.nodeVertex)
      ((innerPath P s In (.inr (C.vertexOf d))).map P.nodeVertex ++
        ((innerPath P s In (segTail s ⟨d, ⟨k, Nat.lt_succ_of_le hk⟩⟩)).map P.nodeVertex).reverse)
  | 0, _ => by
    rw [segTail_zero]
    exact hIn.moves_conj (l := [base P s In (.inr (C.vertexOf d))]) rfl rfl
      (List.isChain_singleton _) (Or.inr rfl)
  | k + 1, hk => by
    have hk' : k < P.count d := hk
    set p : Point P.count := ⟨d, ⟨k, hk'⟩⟩
    have hstep : P.SplitStep s (segTail s ⟨d, ⟨k, Nat.lt_succ_of_lt hk'⟩⟩) (.inl (p, !s p)) :=
      Or.inr ⟨_, Or.inl ⟨rfl, (segHead_lt hk').symm⟩⟩
    have h₁ := IsInside.moves_along d k hk'.le
    have h₂ := hIn.moves_step hstep
    have hz : ((along P s In d k).map P.nodeVertex).getLast? =
        some (retract P s In (segTail s ⟨d, ⟨k, Nat.lt_succ_of_lt hk'⟩⟩)) := by
      rw [List.getLast?_map, hIn.getLast?_along d hk'.le]
      rfl
    have h₁₂ := IsInside.moves_join hIn (z := _) rfl hz h₁ h₂ (Or.inl (by
      rw [nodeVertex_segTail]; rfl))
    have h₃ := hIn.moves_jump p (!s p)
    obtain ⟨j₀, -⟩ := hIn.jump_spec p (!s p)
    have hj : ((jump P s In p (!s p)).map P.nodeVertex).head? =
        some (retract P s In (.inl (p, !s p))) := by
      rw [List.head?_map, j₀]
      rfl
    obtain ⟨n, hn⟩ := IsInside.moves_join hIn hj (by simp) h₁₂ h₃ (Or.inl rfl)
    rw [segTail_succ hk', along_succ hk', List.map_append]
    rw [Bool.not_not] at hn
    obtain ⟨t, ht⟩ := exists_eq_cons hj
    rw [ht, List.tail_cons] at hn
    rw [ht]
    exact ⟨n, by simpa using hn⟩

/-- **The retracted dart is conjugated into its edge.** -/
theorem IsInside.moves_rimPath (d : Fin C.size) :
    ∃ n, MovesWithin C.CellFill n (rimPath P s In d)
      ((innerPath P s In (.inr (C.vertexOf d))).map P.nodeVertex ++
        ((innerPath P s In (.inr (C.vertexOf (C.flip d)))).map P.nodeVertex).reverse) := by
  have h₁ := hIn.moves_along d (P.count d) le_rfl
  have hz : ((along P s In d (P.count d)).map P.nodeVertex).getLast? =
      some (retract P s In (segTail s ⟨d, ⟨P.count d, Nat.lt_succ_self _⟩⟩)) := by
    rw [List.getLast?_map, hIn.getLast?_along d le_rfl]
    rfl
  have h₂ := hIn.moves_step (show P.SplitStep s (segTail s ⟨d, ⟨P.count d, Nat.lt_succ_self _⟩⟩)
    (.inr (C.vertexOf (C.flip d))) from Or.inr ⟨_, Or.inl ⟨rfl, (segHead_count d).symm⟩⟩)
  obtain ⟨n, hn⟩ := IsInside.moves_join hIn rfl hz h₁ h₂ (Or.inl (by rw [nodeVertex_segTail]; rfl))
  exact ⟨n, by simpa [rimPath, retract] using hn⟩

/-- **The path of an edge is conjugated into it.** -/
theorem IsInside.moves_edgePath (hC : C.IsTriangular) {a b : C.Vertex} (hab : C.CellFill a a b) :
    ∃ n, MovesWithin C.CellFill n (edgePath P s In a b)
      ((innerPath P s In (.inr a)).map P.nodeVertex ++
        ((innerPath P s In (.inr b)).map P.nodeVertex).reverse) := by
  by_cases h : a = b
  · subst h
    rw [show edgePath P s In a a = [retract P s In (.inr a)] by rw [edgePath, if_pos rfl]]
    exact hIn.moves_conj (l := [base P s In (.inr a)]) rfl rfl (List.isChain_singleton _)
      (Or.inr rfl)
  obtain ⟨d, ⟨h₁, h₂, e⟩ | ⟨h₁, h₂, e⟩⟩ := edgePath_eq (P := P) (s := s) (In := In) hC hab h
  · subst h₁ h₂
    rw [e]
    exact hIn.moves_rimPath d
  · subst h₁ h₂
    obtain ⟨n, hn⟩ := hIn.moves_rimPath d
    refine ⟨n, ?_⟩
    rw [e]
    have := hn.reverse fun _ _ _ e => e.symm
    rwa [List.reverse_append, List.reverse_reverse] at this

end

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
