/-
Retracted darts: the nodes of a dart with the crossings of frontiers replaced by jumps.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Near

/-!
# Retracted darts

The nodes of a dart are retracted to their bases and the crossings at its points are replaced by
jumps.  The retracted path of a dart splits at every place, steps of the split graph stay steps,
and jumps at two points next to each other on the surface are near.

## Main definitions

* `PatternedComplex.Pattern.retract`, `PatternedComplex.Pattern.dartJumps`.
* `PatternedComplex.Pattern.along`, `PatternedComplex.Pattern.ahead`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

variable (P) in
/-- The vertex of the base of a node. -/
noncomputable def retract (s : Point P.count → Bool) (In : P.SplitNode → Prop) (u : P.SplitNode) :
    C.Vertex :=
  P.nodeVertex (base P s In u)

variable (P) in
/-- The jumps at the points of a dart, each from its lower side. -/
noncomputable def dartJumps (s : Point P.count → Bool) (In : P.SplitNode → Prop)
    (d : Fin C.size) : List (List P.SplitNode) :=
  List.ofFn fun i : Fin (P.count d) => jump P s In ⟨d, i⟩ (!s ⟨d, i⟩)

variable (P) in
/-- The retracted dart from its tail through its first `k` points. -/
noncomputable def along (s : Point P.count → Bool) (In : P.SplitNode → Prop) (d : Fin C.size)
    (k : ℕ) : List P.SplitNode :=
  base P s In (.inr (C.vertexOf d)) :: ((dartJumps P s In d).take k).flatten

variable (P) in
/-- The retracted dart from the place after its first `k` points to its head. -/
noncomputable def ahead (s : Point P.count → Bool) (In : P.SplitNode → Prop) (d : Fin C.size)
    (k : ℕ) : List P.SplitNode :=
  ((dartJumps P s In d).drop k).flatten ++ [base P s In (.inr (C.vertexOf (C.flip d)))]

variable {s : Point P.count → Bool} {In : P.SplitNode → Prop}

/-- One more point along a dart. -/
theorem along_succ {d : Fin C.size} {k : ℕ} (hk : k < P.count d) :
    along P s In d (k + 1) = along P s In d k ++ jump P s In ⟨d, ⟨k, hk⟩⟩ (!s ⟨d, ⟨k, hk⟩⟩) := by
  have hl : k < (dartJumps P s In d).length := by simpa [dartJumps] using hk
  rw [along, along, List.take_succ_eq_append_getElem hl, List.flatten_append]
  simp [dartJumps]

/-- One point fewer ahead. -/
theorem ahead_eq {d : Fin C.size} {k : ℕ} (hk : k < P.count d) :
    ahead P s In d k = jump P s In ⟨d, ⟨k, hk⟩⟩ (!s ⟨d, ⟨k, hk⟩⟩) ++ ahead P s In d (k + 1) := by
  have hl : k < (dartJumps P s In d).length := by simpa [dartJumps] using hk
  rw [ahead, ahead, List.drop_eq_getElem_cons hl, List.flatten_cons, List.append_assoc]
  simp [dartJumps]

/-- At the end only the head is ahead. -/
theorem ahead_count (d : Fin C.size) :
    ahead P s In d (P.count d) = [base P s In (.inr (C.vertexOf (C.flip d)))] := by
  rw [ahead, List.drop_of_length_le (by simp [dartJumps])]
  rfl

/-- The dart is the part along it and the part ahead. -/
theorem along_append_ahead (d : Fin C.size) (k : ℕ) :
    along P s In d k ++ ahead P s In d k =
      along P s In d (P.count d) ++ [base P s In (.inr (C.vertexOf (C.flip d)))] := by
  rw [along, along, ahead, List.take_of_length_le (l := dartJumps P s In d) (i := P.count d)
    (by simp [dartJumps])]
  simp only [List.cons_append, ← List.append_assoc, ← List.flatten_append, List.take_append_drop]

/-- The part ahead ends at the head. -/
theorem getLast?_ahead (d : Fin C.size) (k : ℕ) :
    (ahead P s In d k).getLast? = some (base P s In (.inr (C.vertexOf (C.flip d)))) :=
  List.getLast?_concat

/-- The tail is the first node of a dart. -/
theorem segTail_zero (d : Fin C.size) :
    segTail s (⟨d, ⟨0, Nat.succ_pos _⟩⟩ : Place P.count) = .inr (C.vertexOf d) :=
  dif_pos rfl

/-- The head is the last node of a dart. -/
theorem segHead_count (d : Fin C.size) :
    segHead s (⟨d, ⟨P.count d, Nat.lt_succ_self _⟩⟩ : Place P.count) =
      .inr (C.vertexOf (C.flip d)) :=
  dif_neg (lt_irrefl _)

/-- The node after a point is its upper side. -/
theorem segTail_succ {d : Fin C.size} {k : ℕ} (hk : k < P.count d) :
    segTail s (⟨d, ⟨k + 1, Nat.succ_lt_succ hk⟩⟩ : Place P.count) =
      .inl (⟨d, ⟨k, hk⟩⟩, s ⟨d, ⟨k, hk⟩⟩) :=
  dif_neg (Nat.succ_ne_zero k)

/-- The node before a point is its lower side. -/
theorem segHead_lt {d : Fin C.size} {k : ℕ} (hk : k < P.count d) :
    segHead s (⟨d, ⟨k, Nat.lt_succ_of_lt hk⟩⟩ : Place P.count) =
      .inl (⟨d, ⟨k, hk⟩⟩, !s ⟨d, ⟨k, hk⟩⟩) :=
  dif_pos hk

section

variable (hIn : P.IsInside s In)
include hIn

/-- Steps of the split graph stay steps at the bases. -/
theorem IsInside.base_step {u v : P.SplitNode} (h : P.SplitStep s u v) :
    P.SplitStep s (base P s In u) (base P s In v) ∨ base P s In u = base P s In v := by
  by_cases hu : In u
  · exact Or.inr (hIn.base_eq hu ((hIn.step_iff _ _ h).1 hu) (Or.inl ⟨h, hu⟩))
  · rw [base_of_not hu, base_of_not fun hv => hu ((hIn.step_iff _ _ h).2 hv)]
    exact Or.inl h

/-- The last node along a dart. -/
theorem IsInside.getLast?_along (d : Fin C.size) :
    ∀ {k : ℕ} (hk : k ≤ P.count d), (along P s In d k).getLast? =
      some (base P s In (segTail s ⟨d, ⟨k, Nat.lt_succ_of_le hk⟩⟩))
  | 0, _ => by rw [segTail_zero]; rfl
  | k + 1, hk => by
    rw [along_succ hk, List.getLast?_append, (hIn.jump_spec _ _).2.1, Bool.not_not,
      segTail_succ hk]
    rfl

/-- The first node ahead. -/
theorem IsInside.head?_ahead (d : Fin C.size) {k : ℕ} (hk : k ≤ P.count d) :
    (ahead P s In d k).head? = some (base P s In (segHead s ⟨d, ⟨k, Nat.lt_succ_of_le hk⟩⟩)) := by
  rcases Nat.lt_or_eq_of_le hk with h | h
  · rw [ahead_eq h, List.head?_append, (hIn.jump_spec _ _).1, segHead_lt h]
    rfl
  · subst h
    rw [ahead_count, segHead_count]
    rfl

/-- A crossing is short, and so is a stretch of a dart. -/
theorem IsInside.length_along (d : Fin C.size) (k : ℕ) :
    (along P s In d k).length ≤ (Fintype.card (Point P.count) + 2) * P.count d + 1 ∧
      (ahead P s In d k).length ≤ (Fintype.card (Point P.count) + 2) * P.count d + 1 := by
  have h : ∀ l : List (List P.SplitNode), l.Sublist (dartJumps P s In d) →
      l.flatten.length ≤ (Fintype.card (Point P.count) + 2) * P.count d := by
    intro l hl
    rw [List.length_flatten]
    refine (List.sum_le_card_nsmul _ (Fintype.card (Point P.count) + 2) ?_).trans ?_
    · intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hl.subset hm)
      exact (hIn.jump_spec _ _).2.2.2.1
    · have := hl.length_le
      rw [smul_eq_mul, List.length_map, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by simpa [dartJumps] using this)
  constructor
  · rw [along, List.length_cons]
    exact Nat.succ_le_succ (h _ (List.take_sublist _ _))
  · rw [ahead, List.length_append, List.length_singleton]
    exact Nat.succ_le_succ (h _ (List.drop_sublist _ _))

/-- The retracted dart goes along edges. -/
theorem IsInside.isChain_along (d : Fin C.size) :
    ((along P s In d (P.count d) ++ [base P s In (.inr (C.vertexOf (C.flip d)))]).map
      P.nodeVertex).IsChain fun x y => C.CellFill x x y := by
  rw [List.isChain_map]
  have hstep : ∀ {u v : P.SplitNode}, P.SplitStep s u v →
      C.CellFill (P.nodeVertex (base P s In u)) (P.nodeVertex (base P s In u))
        (P.nodeVertex (base P s In v)) := fun h =>
    (hIn.base_step h).elim (fun e => e.cellFill) fun e => e ▸ cellFill_self _
  have key : ∀ k (hk : k ≤ P.count d), (along P s In d k).IsChain fun u v =>
      C.CellFill (P.nodeVertex u) (P.nodeVertex u) (P.nodeVertex v) := by
    intro k
    induction k with
    | zero => exact fun _ => List.isChain_singleton _
    | succ k ih =>
      intro hk
      rw [along_succ hk]
      refine (ih (by omega)).append (hIn.jump_spec _ _).2.2.2.2 fun x hx y hy => ?_
      rw [hIn.getLast?_along d (Nat.le_of_succ_le hk), Option.mem_def, Option.some.injEq] at hx
      rw [(hIn.jump_spec _ _).1, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      rw [← segHead_lt hk]
      exact hstep (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩)
  refine (key _ le_rfl).append (List.isChain_singleton _) fun x hx y hy => ?_
  rw [hIn.getLast?_along d le_rfl, Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx hy
  rw [← segHead_count (P := P) (s := s) d]
  exact hstep (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩)

variable {V : Type*} {F : V → V → V → Prop} {L A : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V}

/-- **Nodes beside each other in one cell.**  Two lists of such nodes with the same ends retract
to near paths. -/
theorem IsInside.near_region (hπ : IsWalkMap C.CellFill F L A f π) {d : Fin C.size}
    {l l' : List P.SplitNode} {u v : P.SplitNode} (hu : l.head? = some u)
    (hu' : l'.head? = some u) (hv : l.getLast? = some v) (hv' : l'.getLast? = some v)
    (hl : l.IsChain fun x y => P.SplitStep s x y ∨ x = y)
    (hl' : l'.IsChain fun x y => P.SplitStep s x y ∨ x = y)
    (hcell : ∀ x ∈ l ++ l', P.nodeVertex x ∈ C.cellVertices d) :
    IsNear F f π ((l.length + l'.length) * A) (l.map (retract P s In))
      (l'.map (retract P s In)) := by
  have key : ∀ {l : List P.SplitNode} {u : P.SplitNode}, l.head? = some u →
      (l.IsChain fun x y => P.SplitStep s x y ∨ x = y) → ∀ x ∈ l,
        (In u ↔ In x) ∧ (In u → base P s In x = base P s In u) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro u hu hl x hx
      obtain rfl : a = u := by simpa using hu
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨Iff.rfl, fun _ => rfl⟩
      cases l with
      | nil => simp at hx
      | cons a' l =>
        obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 hl
        obtain ⟨e₁, e₂⟩ := ih rfl h₂ x hx
        rcases h₁ with h₁ | rfl
        · refine ⟨(hIn.step_iff _ _ h₁).trans e₁, fun ha => ?_⟩
          have ha' := (hIn.step_iff _ _ h₁).1 ha
          exact (e₂ ha').trans (hIn.base_eq ha ha' (Or.inl ⟨h₁, ha⟩)).symm
        · exact ⟨e₁, e₂⟩
  have hmem : ∀ x ∈ l ++ l', (In u ↔ In x) ∧ (In u → base P s In x = base P s In u) :=
    fun x hx => (List.mem_append.1 hx).elim (key hu hl x) (key hu' hl' x)
  have hS : ∃ S : Set C.Vertex, (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, C.CellFill a b c) ∧
      ∀ x ∈ l ++ l', retract P s In x ∈ S := by
    by_cases h : In u
    · refine ⟨{retract P s In u}, ?_, fun x hx => ?_⟩
      · rintro a rfl b rfl c rfl
        exact cellFill_self _
      · exact congrArg P.nodeVertex ((hmem x hx).2 h)
    · refine ⟨C.cellVertices d, cellFill_of_mem d, fun x hx => ?_⟩
      rw [retract, base_of_not fun e => h ((hmem x hx).1.2 e)]
      exact hcell x hx
  obtain ⟨S, hS, hin⟩ := hS
  have := IsNear.of_filled (F := F) hπ hS (l := l.map (retract P s In))
    (l' := l'.map (retract P s In)) (a := retract P s In u) (b := retract P s In v)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hin y (List.mem_append_left _ hy))
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hin y (List.mem_append_right _ hy))
    (by rw [List.head?_map, hu]; rfl) (by rw [List.head?_map, hu']; rfl)
    (by rw [List.getLast?_map, hv]; rfl) (by rw [List.getLast?_map, hv']; rfl)
  simpa using this

/-- **Jumps at neighbours are near.** -/
theorem IsInside.near_square (hπ : IsWalkMap C.CellFill F L A f π)
    (hrev : ∀ a b, π b a = (π a b).reverse) (hF : ∀ a b c, F a b c → F c b a) {N : ℕ}
    (hsurf : ∀ (l l' : List (Point P.count)) (p q : Point P.count), P.IsDropped In p →
      l.head? = some p → l.getLast? = some q → l.IsChain P.SurfaceStep →
      l'.head? = some p → l'.getLast? = some q → l'.IsChain P.SurfaceStep →
      l.length + l'.length ≤ 2 * Fintype.card (Point P.count) + 1 →
      IsNear F f π N (l.map pointVertex) (l'.map pointVertex))
    {p q : Point P.count} (h : P.SurfaceStep p q) (b : Bool) :
    IsNear F f π (N + 6 * A)
      ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
      ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex) := by
  -- out on the side `b`
  have hout : ∀ {p q : Point P.count}, P.SurfaceStep p q → ∀ b, ¬ In (.inl (p, b)) →
      In (.inl (p, !b)) → IsNear F f π N
        ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
        ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex) := by
    intro p q h b hp hp'
    have hq : ¬ In (.inl (q, b)) := fun e => hp ((hIn.surface h b).1.2 e)
    have hq' : In (.inl (q, !b)) := (hIn.surface h _).1.1 hp'
    obtain ⟨e, h₀, h₁, h₂, h₃, he⟩ := hIn.jumpPath_spec hp' (by rwa [Bool.not_not])
    obtain ⟨e', k₀, k₁, k₂, k₃, he'⟩ := hIn.jumpPath_spec hq' (by rwa [Bool.not_not])
    have hbase := hIn.base_eq hp' hq' (Or.inr (Or.inl ⟨p, q, !b, h, ⟨_, hp'⟩, rfl, rfl⟩))
    rw [he, he'] at hbase
    obtain rfl : e = e' := congrArg Prod.fst (Sum.inl.inj hbase)
    have hnear := hsurf (jumpPath P s In p (!b)) (p :: jumpPath P s In q (!b)) p e ⟨_, hp'⟩
      h₀ h₁ h₂ rfl (by rw [List.getLast?_cons, k₁]; rfl)
      (List.isChain_cons.2 ⟨fun y hy => by
        rw [k₀, Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ h, k₂⟩) (by simp only [List.length_cons]; omega)
    rw [jump_of_out hp hp', jump_of_out hq hq', retract, retract, base_of_not hp, he']
    simp only [List.map_map, Function.comp_def, nodeVertex, Sum.elim_inl, List.singleton_append]
    have hend := IsNear.join (F := F) hπ (l := (jumpPath P s In p (!b)).map pointVertex)
      (a := pointVertex e) (b := pointVertex p) (by rw [List.getLast?_map, h₁]; rfl)
      (l' := [pointVertex e]) rfl (by rw [List.head?_map, h₀]; rfl)
    rw [List.tail_cons, List.append_nil] at hend
    exact (hend.trans hnear).mono (by omega)
  by_cases hiff : In (.inl (p, b)) ↔ In (.inl (p, !b))
  · have hiff' : In (.inl (q, b)) ↔ In (.inl (q, !b)) := by
      rw [← (hIn.surface h b).1, ← (hIn.surface h (!b)).1, hiff]
    rw [jump_of_iff hiff, jump_of_iff hiff']
    have hS : ∃ S : Set C.Vertex, (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, C.CellFill a b c) ∧
        ∀ u ∈ [(Sum.inl (p, b) : P.SplitNode), .inl (p, !b), .inl (q, b), .inl (q, !b)],
          retract P s In u ∈ S := by
      by_cases hp : In (.inl (p, b))
      · have hd : P.IsDropped In p := ⟨b, hp⟩
        have hq := (hIn.surface h b).1.1 hp
        have e₁ := hIn.base_eq hp (hiff.1 hp) (Or.inr (Or.inr ⟨p, b, hd, rfl, rfl⟩))
        have e₂ := hIn.base_eq hp hq (Or.inr (Or.inl ⟨p, q, b, h, hd, rfl, rfl⟩))
        have e₃ := hIn.base_eq hq (hiff'.1 hq) (Or.inr (Or.inr ⟨q, b, ⟨b, hq⟩, rfl, rfl⟩))
        refine ⟨{retract P s In (.inl (p, b))}, ?_, fun u hu => ?_⟩
        · rintro a rfl c rfl e rfl
          exact cellFill_self _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        exacts [rfl, (congrArg P.nodeVertex e₁).symm, (congrArg P.nodeVertex e₂).symm,
          (congrArg P.nodeVertex (e₂.trans e₃)).symm]
      · refine ⟨C.cellVertices p.1, cellFill_of_mem _, fun u hu => ?_⟩
        have hq : ¬ In (.inl (q, b)) := fun e => hp ((hIn.surface h b).1.2 e)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · rw [retract, base_of_not hp]
          exact vertexOf_mem_cellVertices (Setoid.refl' _ _)
        · rw [retract, base_of_not (hiff.not.1 hp)]
          exact vertexOf_mem_cellVertices (Setoid.refl' _ _)
        · rw [retract, base_of_not hq]
          exact h.cellFill
        · rw [retract, base_of_not (hiff'.not.1 hq)]
          exact h.cellFill
    obtain ⟨S, hS, hin⟩ := hS
    refine (IsNear.of_filled (F := F) hπ hS (fun x hx => ?_) (fun x hx => ?_) rfl rfl rfl rfl).mono
      (by simp)
    all_goals
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact hin _ (by simp)
  by_cases hp : In (.inl (p, b))
  · have hp' : ¬ In (.inl (p, !b)) := by tauto
    have := (hout h.symm (!b) (fun e => hp' ((hIn.surface h _).1.2 e))
      (by rw [Bool.not_not]; exact (hIn.surface h b).1.1 hp)).reverse hπ hrev hF
    simp only [jump_not, Bool.not_not, List.map_reverse, List.reverse_append,
      List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append] at this
    exact this.symm.mono (by omega)
  · exact (hout h b hp (by tauto)).mono (by omega)

end

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
