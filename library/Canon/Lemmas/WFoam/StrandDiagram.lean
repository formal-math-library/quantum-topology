import Canon.WFoam.StrandDiagram
import Mathlib.Data.Multiset.AddSub

/-!
# Stacking of arrow diagrams on strands

Lemmas on `WFoamB.StrandDiagram`: stacking is associative, the diagram without arrows is a
unit for it, and degrees add; moving an arrow end or renaming the arrows of a diagram that
stands between two others is the same operation on the stack of the three.
-/

namespace WFoamB

variable {n : ℕ}

namespace ArrowWord

/-- The list of all ends of `d` arrows. -/
theorem length_allEnds (d : ℕ) :
    ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]).length = 2 * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

/-- A valid family of words has twice as many letters as arrows. -/
theorem length_ends {w : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) :
    (ends w).length = 2 * degree w := by
  rw [h.length_eq, length_allEnds]

/-- A family of words whose letters are the ends of `d` arrows is valid, of degree `d`. -/
theorem isValid_of_perm {w : Fin n → List (ℕ ⊕ ℕ)} {d : ℕ}
    (h : (ends w).Perm ((List.range d).flatMap fun a => [Sum.inl a, Sum.inr a])) :
    degree w = d ∧ IsValid w := by
  have hd : degree w = d := by
    unfold degree
    rw [h.length_eq, length_allEnds]
    omega
  refine ⟨hd, ?_⟩
  unfold IsValid
  rw [hd]
  exact h

/-- The letters of two stacked families of words. -/
theorem ends_stack_perm (w w' : Fin n → List (ℕ ⊕ ℕ)) (f : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    (ends fun i => w i ++ (w' i).map f).Perm (ends w ++ (ends w').map f) := by
  unfold ends
  rw [List.map_flatMap]
  exact (List.flatMap_append_perm _ _ _).symm

/-- The ends of `a + b` arrows are those of the first `a` and those of the last `b`. -/
theorem allEnds_add (a b : ℕ) :
    ((List.range (a + b)).flatMap fun c => [(Sum.inl c : ℕ ⊕ ℕ), Sum.inr c]) =
      ((List.range a).flatMap fun c => [Sum.inl c, Sum.inr c]) ++
        ((List.range b).flatMap fun c => [(Sum.inl c : ℕ ⊕ ℕ), Sum.inr c]).map
          (Sum.map (· + a) (· + a)) := by
  rw [List.range_add, List.flatMap_append, List.map_flatMap, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun c _ => ?_
  simp [Nat.add_comm]

/-- Stacking two valid families of words gives a valid family, and the degrees add. -/
theorem isValid_stack {w w' : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) (h' : IsValid w') :
    degree (fun i => w i ++ (w' i).map (Sum.map (· + degree w) (· + degree w))) =
        degree w + degree w' ∧
      IsValid fun i => w i ++ (w' i).map (Sum.map (· + degree w) (· + degree w)) := by
  refine isValid_of_perm ((ends_stack_perm w w' _).trans ?_)
  rw [allEnds_add]
  exact List.Perm.append h (h'.map _)

/-- Two families of words with the same letters up to order have the same degree. -/
theorem degree_eq_of_perm {w w' : Fin n → List (ℕ ⊕ ℕ)} (h : (ends w).Perm (ends w')) :
    degree w = degree w' := by
  unfold degree
  rw [h.length_eq]

/-- Validity depends only on the letters up to order. -/
theorem isValid_iff_of_perm {w w' : Fin n → List (ℕ ⊕ ℕ)} (h : (ends w).Perm (ends w')) :
    IsValid w ↔ IsValid w' := by
  unfold IsValid
  rw [degree_eq_of_perm h]
  exact ⟨fun hw => h.symm.trans hw, fun hw => h.trans hw⟩

/-- The list of all ends of `d` arrows has no repetition. -/
theorem nodup_allEnds (d : ℕ) :
    ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => by simp, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := d))
  intro a b _ _ hab
  simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, Sum.inl.injEq,
    reduceCtorEq, or_false, List.not_mem_nil, Sum.inr.injEq, false_or, List.disjoint_nil_left,
    and_true]
  exact ⟨hab, hab⟩

/-- The letters of a valid family of words are pairwise different. -/
theorem IsValid.nodup {w : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) : (ends w).Nodup :=
  (List.Perm.nodup_iff h).2 (nodup_allEnds _)

/-- A letter is an end of a valid family of words exactly when its arrow has a number below
the degree. -/
theorem IsValid.mem_ends {w : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) (x : ℕ ⊕ ℕ) :
    x ∈ ends w ↔ Sum.elim id id x < degree w := by
  rw [List.Perm.mem_iff h]
  cases x <;> simp

/-- The letters of a word of a valid family belong to arrows with numbers below the degree. -/
theorem IsValid.lt {w : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) {i : Fin n} {x : ℕ ⊕ ℕ}
    (hx : x ∈ w i) : Sum.elim id id x < degree w :=
  (h.mem_ends x).1 (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hx⟩)

/-- The rule that moves the letter `m` next to the letter `m'`. -/
def move (m m' : ℕ ⊕ ℕ) (below : Bool) (e : ℕ ⊕ ℕ) : List (ℕ ⊕ ℕ) :=
  if e = m then [] else if e = m' then (if below then [m, m'] else [m', m]) else [e]

/-- Moving a letter of a list without repetition next to another one permutes the list. -/
theorem flatMap_move_perm {l : List (ℕ ⊕ ℕ)} (hl : l.Nodup) {m m' : ℕ ⊕ ℕ} (hm : m ∈ l)
    (hm' : m' ∈ l) (hne : m ≠ m') (below : Bool) : (l.flatMap (move m m' below)).Perm l := by
  have hfix : ∀ l' : List (ℕ ⊕ ℕ), m ∉ l' → m' ∉ l' → l'.flatMap (move m m' below) = l' := by
    intro l' h1 h2
    have : ∀ e ∈ l', move m m' below e = [e] := by
      intro e he
      unfold move
      rw [if_neg (fun h : e = m => h1 (h ▸ he)), if_neg (fun h : e = m' => h2 (h ▸ he))]
    rw [List.flatMap_congr this]
    simp
  have e1 : move m m' below m = [] := if_pos rfl
  have e2 : move m m' below m' = if below then [m, m'] else [m', m] := by
    unfold move
    rw [if_neg (Ne.symm hne), if_pos rfl]
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  have hnd := List.nodup_append.1 hl
  have hm1 : m ∉ l₁ := fun h => hnd.2.2 m h m List.mem_cons_self rfl
  have hm2 : m ∉ l₂ := (List.nodup_cons.1 hnd.2.1).1
  rw [List.flatMap_append, List.flatMap_cons, e1]
  rcases List.mem_append.1 hm' with h | h
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem h
    have hnd1 := List.nodup_append.1 hnd.1
    have ha : m' ∉ a := fun h' => hnd1.2.2 m' h' m' List.mem_cons_self rfl
    have hb : m' ∉ b := (List.nodup_cons.1 hnd1.2.1).1
    have hl2 : m' ∉ l₂ := fun h' =>
      hnd.2.2 m' (List.mem_append_right _ List.mem_cons_self) m' (List.mem_cons_of_mem _ h') rfl
    rw [List.flatMap_append, List.flatMap_cons, e2,
      hfix a (fun h' => hm1 (List.mem_append_left _ h')) ha,
      hfix b (fun h' => hm1 (List.mem_append_right _ (List.mem_cons_of_mem _ h'))) hb,
      hfix l₂ hm2 hl2]
    rw [← Multiset.coe_eq_coe]
    cases below <;>
    · simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
        Multiset.coe_nil, add_zero, if_true, if_false, Bool.false_eq_true]
      ac_rfl
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hne
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem h
      have hnd2 := List.nodup_append.1 (List.nodup_cons.1 hnd.2.1).2
      have ha : m' ∉ a := fun h' => hnd2.2.2 m' h' m' List.mem_cons_self rfl
      have hb : m' ∉ b := (List.nodup_cons.1 hnd2.2.1).1
      have hl1 : m' ∉ l₁ := fun h' =>
        hnd.2.2 m' h' m' (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
      rw [List.flatMap_append, List.flatMap_cons, e2, hfix l₁ hm1 hl1,
        hfix a (fun h' => hm2 (List.mem_append_left _ h')) ha,
        hfix b (fun h' => hm2 (List.mem_append_right _ (List.mem_cons_of_mem _ h'))) hb]
      rw [← Multiset.coe_eq_coe]
      cases below <;>
      · simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
          Multiset.coe_nil, add_zero, zero_add, if_true, if_false, Bool.false_eq_true]
        ac_rfl

/-- Moving an end of a valid family of words next to another end gives a valid family of the
same degree. -/
theorem isValid_move {w : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) {m m' : ℕ ⊕ ℕ}
    (hm : m ∈ ends w) (hm' : m' ∈ ends w) (hne : m ≠ m') (below : Bool) :
    degree (fun i => (w i).flatMap (move m m' below)) = degree w ∧
      IsValid fun i => (w i).flatMap (move m m' below) := by
  have hp : (ends fun i => (w i).flatMap (move m m' below)).Perm (ends w) := by
    unfold ends
    rw [← List.flatMap_assoc]
    exact flatMap_move_perm h.nodup hm hm' hne below
  exact ⟨degree_eq_of_perm hp, (isValid_iff_of_perm hp).2 h⟩

/-- Renaming the arrows of a family of words does not change its degree. -/
theorem degree_rename (σ : ℕ → ℕ) (w : Fin n → List (ℕ ⊕ ℕ)) :
    degree (rename σ w) = degree w := by
  unfold degree rename ends
  simp [List.length_flatMap]

end ArrowWord

namespace StrandDiagram

/-- The words of a valid family, as a diagram. -/
theorem ofWord_val {w : Fin n → List (ℕ ⊕ ℕ)} (h : ArrowWord.IsValid w) : (ofWord w).1 = w := by
  have h' : ofWord w = ⟨w, h⟩ := dif_pos h
  rw [h']

/-- The words of a stack of two diagrams. -/
theorem stack_val (D E : StrandDiagram n) :
    (stack D E).1 = fun i => D.1 i ++ (E.1 i).map (Sum.map (· + D.degree) (· + D.degree)) :=
  ofWord_val (ArrowWord.isValid_stack D.2 E.2).2

/-- Degrees add under stacking. -/
theorem degree_stack (D E : StrandDiagram n) : (stack D E).degree = D.degree + E.degree := by
  unfold degree
  rw [stack_val]
  exact (ArrowWord.isValid_stack D.2 E.2).1

/-- The diagram without arrows has degree zero. -/
theorem degree_empty (n : ℕ) : (empty n).degree = 0 := by
  simp [degree, empty, ArrowWord.degree, ArrowWord.ends]

/-- Stacking is associative. -/
theorem stack_assoc (D E F : StrandDiagram n) : stack (stack D E) F = stack D (stack E F) := by
  apply Subtype.ext
  rw [stack_val, stack_val, stack_val, stack_val, degree_stack]
  funext i
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  cases e <;> simp [Nat.add_comm, Nat.add_left_comm]

/-- The diagram without arrows is a left unit for stacking. -/
theorem empty_stack (D : StrandDiagram n) : stack (empty n) D = D := by
  apply Subtype.ext
  rw [stack_val, degree_empty]
  funext i
  have h : (Sum.map (fun x : ℕ => x) fun x : ℕ => x) = id := by
    funext e
    cases e <;> rfl
  simp [empty, h]

/-- The diagram without arrows is a right unit for stacking. -/
theorem stack_empty (D : StrandDiagram n) : stack D (empty n) = D := by
  apply Subtype.ext
  rw [stack_val]
  funext i
  simp [empty]

/-- Two families of words with the same letters up to order give diagrams of the same
degree. -/
theorem degree_ofWord_eq_of_perm {w w' : Fin n → List (ℕ ⊕ ℕ)}
    (h : (ArrowWord.ends w).Perm (ArrowWord.ends w')) :
    (ofWord w).degree = (ofWord w').degree := by
  by_cases hw : ArrowWord.IsValid w
  · have hw' := (ArrowWord.isValid_iff_of_perm h).1 hw
    unfold degree
    rw [ofWord_val hw, ofWord_val hw']
    exact ArrowWord.degree_eq_of_perm h
  · have hw' : ¬ArrowWord.IsValid w' := fun h' => hw ((ArrowWord.isValid_iff_of_perm h).2 h')
    have h1 : ofWord w = empty n := dif_neg hw
    have h2 : ofWord w' = empty n := dif_neg hw'
    rw [h1, h2]

/-- Moving an arrow end to either side of another end gives diagrams of the same degree. -/
theorem degree_reattach (D : StrandDiagram n) (m m' : ℕ ⊕ ℕ) :
    (D.reattach m m' true).degree = (D.reattach m m' false).degree := by
  refine degree_ofWord_eq_of_perm ?_
  unfold ArrowWord.ends
  refine List.Perm.flatMap_left _ fun i _ => List.Perm.flatMap_left _ fun e _ => ?_
  by_cases h1 : e = m
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : e = m'
    · rw [if_pos h2, if_pos h2]
      exact List.Perm.swap _ _ _
    · rw [if_neg h2, if_neg h2]

/-- A diagram has degree zero exactly when all its words are empty. -/
theorem degree_eq_zero_iff (D : StrandDiagram n) : D.degree = 0 ↔ ∀ i, D.1 i = [] := by
  have hl := ArrowWord.length_ends D.2
  constructor
  · intro h i
    have h0 : ArrowWord.ends D.1 = [] := by
      rw [← List.length_eq_zero_iff, hl]
      unfold degree at h
      rw [h]
    unfold ArrowWord.ends at h0
    rw [List.flatMap_eq_nil_iff] at h0
    exact h0 i (List.mem_finRange i)
  · intro h
    unfold degree ArrowWord.degree ArrowWord.ends
    have h0 : (List.finRange n).flatMap D.1 = [] :=
      List.flatMap_eq_nil_iff.2 fun i _ => h i
    rw [h0]
    rfl

/-- The words of a diagram in which an end is moved next to another end. -/
theorem reattach_val (D : StrandDiagram n) {m m' : ℕ ⊕ ℕ} (hm : m ∈ ArrowWord.ends D.1)
    (hm' : m' ∈ ArrowWord.ends D.1) (hne : m ≠ m') (below : Bool) :
    (D.reattach m m' below).1 = fun i => (D.1 i).flatMap (ArrowWord.move m m' below) :=
  ofWord_val (ArrowWord.isValid_move D.2 hm hm' hne below).2

/-- Moving an end next to another end does not change the degree. -/
theorem degree_reattach_eq (D : StrandDiagram n) {m m' : ℕ ⊕ ℕ} (hm : m ∈ ArrowWord.ends D.1)
    (hm' : m' ∈ ArrowWord.ends D.1) (hne : m ≠ m') (below : Bool) :
    (D.reattach m m' below).degree = D.degree := by
  unfold degree
  rw [reattach_val D hm hm' hne below]
  exact (ArrowWord.isValid_move D.2 hm hm' hne below).1

/-- The words of a diagram stacked between two others. -/
theorem stack_stack_val (D₀ X E₀ : StrandDiagram n) :
    (stack (stack D₀ X) E₀).1 = fun i =>
      D₀.1 i ++ (X.1 i).map (Sum.map (· + D₀.degree) (· + D₀.degree)) ++
        (E₀.1 i).map (Sum.map (· + (D₀.degree + X.degree)) (· + (D₀.degree + X.degree))) := by
  rw [stack_val, stack_val, degree_stack]

/-- An end of a diagram, shifted, is an end of the diagram stacked between two others. -/
theorem mem_ends_stack_stack (D₀ X E₀ : StrandDiagram n) {m : ℕ ⊕ ℕ}
    (hm : m ∈ ArrowWord.ends X.1) :
    Sum.map (· + D₀.degree) (· + D₀.degree) m ∈ ArrowWord.ends (stack (stack D₀ X) E₀).1 := by
  rw [ArrowWord.IsValid.mem_ends (stack (stack D₀ X) E₀).2]
  have h := (ArrowWord.IsValid.mem_ends X.2 m).1 hm
  have hd : ArrowWord.degree (stack (stack D₀ X) E₀).1 = D₀.degree + X.degree + E₀.degree := by
    change (stack (stack D₀ X) E₀).degree = _
    rw [degree_stack, degree_stack]
  rw [hd]
  unfold degree at h ⊢
  cases m <;> simp at h ⊢ <;> omega

/-- A relation that moves an end next to another end, read between two diagrams, is the same
move in the stack of the three diagrams. -/
theorem stack_reattach_stack (D₀ D E₀ : StrandDiagram n) {m m' : ℕ ⊕ ℕ}
    (hm : m ∈ ArrowWord.ends D.1) (hm' : m' ∈ ArrowWord.ends D.1) (hne : m ≠ m')
    (below : Bool) :
    stack (stack D₀ (D.reattach m m' below)) E₀ =
      (stack (stack D₀ D) E₀).reattach (Sum.map (· + D₀.degree) (· + D₀.degree) m)
        (Sum.map (· + D₀.degree) (· + D₀.degree) m') below := by
  have hinj : Function.Injective (Sum.map (· + D₀.degree) (· + D₀.degree) : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :=
    Sum.map_injective.2 ⟨add_left_injective _, add_left_injective _⟩
  apply Subtype.ext
  rw [stack_stack_val, reattach_val _ (mem_ends_stack_stack D₀ D E₀ hm)
    (mem_ends_stack_stack D₀ D E₀ hm') (fun h => hne (hinj h)) below,
    stack_stack_val, degree_reattach_eq D hm hm' hne below, reattach_val D hm hm' hne below]
  funext i
  have hlt := (ArrowWord.IsValid.mem_ends D.2 m).1 hm
  have hlt' := (ArrowWord.IsValid.mem_ends D.2 m').1 hm'
  rw [List.flatMap_append, List.flatMap_append]
  have h1 : (D₀.1 i).flatMap (ArrowWord.move (Sum.map (· + D₀.degree) (· + D₀.degree) m)
      (Sum.map (· + D₀.degree) (· + D₀.degree) m') below) = D₀.1 i := by
    have : ∀ e ∈ D₀.1 i, ArrowWord.move (Sum.map (· + D₀.degree) (· + D₀.degree) m)
        (Sum.map (· + D₀.degree) (· + D₀.degree) m') below e = [e] := by
      intro e he
      have hlt0 := ArrowWord.IsValid.lt D₀.2 he
      unfold ArrowWord.move
      rw [if_neg, if_neg]
      · rintro rfl
        unfold degree at hlt0
        cases m' <;> simp at hlt0 <;> omega
      · rintro rfl
        unfold degree at hlt0
        cases m <;> simp at hlt0 <;> omega
    rw [List.flatMap_congr this]
    simp
  have h3 : ((E₀.1 i).map (Sum.map (· + (D₀.degree + D.degree))
      (· + (D₀.degree + D.degree)))).flatMap
      (ArrowWord.move (Sum.map (· + D₀.degree) (· + D₀.degree) m)
        (Sum.map (· + D₀.degree) (· + D₀.degree) m') below) =
      (E₀.1 i).map (Sum.map (· + (D₀.degree + D.degree)) (· + (D₀.degree + D.degree))) := by
    have : ∀ e ∈ (E₀.1 i).map (Sum.map (· + (D₀.degree + D.degree)) (· + (D₀.degree + D.degree))),
        ArrowWord.move (Sum.map (· + D₀.degree) (· + D₀.degree) m)
          (Sum.map (· + D₀.degree) (· + D₀.degree) m') below e = [e] := by
      intro e he
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      unfold ArrowWord.move
      unfold degree at hlt hlt' ⊢
      rw [if_neg, if_neg]
      · intro h
        cases x <;> cases m' <;> simp at h hlt' <;> omega
      · intro h
        cases x <;> cases m <;> simp at h hlt <;> omega
    rw [List.flatMap_congr this]
    simp
  have h2 : ((D.1 i).map (Sum.map (· + D₀.degree) (· + D₀.degree))).flatMap
      (ArrowWord.move (Sum.map (· + D₀.degree) (· + D₀.degree) m)
        (Sum.map (· + D₀.degree) (· + D₀.degree) m') below) =
      ((D.1 i).flatMap (ArrowWord.move m m' below)).map
        (Sum.map (· + D₀.degree) (· + D₀.degree)) := by
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun e _ => ?_
    unfold ArrowWord.move
    by_cases he : e = m
    · rw [if_pos he, if_pos (congrArg _ he)]
      rfl
    · rw [if_neg he, if_neg (fun h => he (hinj h))]
      by_cases he' : e = m'
      · rw [if_pos he', if_pos (congrArg _ he')]
        cases below <;> simp
      · rw [if_neg he', if_neg (fun h => he' (hinj h))]
        rfl
  rw [h1, h2, h3]

/-- Renaming the arrows of a diagram read between two diagrams is a renaming of the arrows of
the stack of the three diagrams. -/
theorem stack_rename_stack (D₀ D D' E₀ : StrandDiagram n) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) :
    (stack (stack D₀ D') E₀).1 = ArrowWord.rename
      (fun k => if k < D₀.degree then k
        else if k < D₀.degree + D.degree then σ (k - D₀.degree) + D₀.degree else k)
      (stack (stack D₀ D) E₀).1 := by
  have hd : D'.degree = D.degree := by
    unfold degree
    rw [h, ArrowWord.degree_rename]
  rw [stack_stack_val, stack_stack_val, hd, h]
  funext i
  generalize hτ : (fun k => if k < D₀.degree then k
    else if k < D₀.degree + D.degree then σ (k - D₀.degree) + D₀.degree else k) = τ
  have τ1 : ∀ k, k < D₀.degree → τ k = k := by
    intro k hk
    rw [← hτ]
    exact if_pos hk
  have τ2 : ∀ a, a < D.degree → τ (a + D₀.degree) = σ a + D₀.degree := by
    intro a ha
    rw [← hτ]
    change (if a + D₀.degree < D₀.degree then _ else _) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
  have τ3 : ∀ a, τ (a + (D₀.degree + D.degree)) = a + (D₀.degree + D.degree) := by
    intro a
    rw [← hτ]
    change (if a + (D₀.degree + D.degree) < D₀.degree then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega)]
  change _ = (D₀.1 i ++ (D.1 i).map (Sum.map (· + D₀.degree) (· + D₀.degree)) ++
    (E₀.1 i).map (Sum.map (· + (D₀.degree + D.degree)) (· + (D₀.degree + D.degree)))).map
      (Sum.map τ τ)
  rw [List.map_append, List.map_append]
  have h1 : (D₀.1 i).map (Sum.map τ τ) = D₀.1 i := by
    conv_rhs => rw [← List.map_id (D₀.1 i)]
    refine List.map_congr_left fun e he => ?_
    have hlt0 : Sum.elim id id e < D₀.degree := ArrowWord.IsValid.lt D₀.2 he
    cases e with
    | inl a => exact congrArg Sum.inl (τ1 a hlt0)
    | inr a => exact congrArg Sum.inr (τ1 a hlt0)
  have h2 : ((D.1 i).map (Sum.map (· + D₀.degree) (· + D₀.degree))).map (Sum.map τ τ) =
      ((ArrowWord.rename σ D.1) i).map (Sum.map (· + D₀.degree) (· + D₀.degree)) := by
    unfold ArrowWord.rename
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun e he => ?_
    have hlt : Sum.elim id id e < D.degree := ArrowWord.IsValid.lt D.2 he
    cases e with
    | inl a => exact congrArg Sum.inl (τ2 a hlt)
    | inr a => exact congrArg Sum.inr (τ2 a hlt)
  have h3 : ((E₀.1 i).map (Sum.map (· + (D₀.degree + D.degree))
      (· + (D₀.degree + D.degree)))).map (Sum.map τ τ) =
      (E₀.1 i).map (Sum.map (· + (D₀.degree + D.degree)) (· + (D₀.degree + D.degree))) := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    cases e with
    | inl a => exact congrArg Sum.inl (τ3 a)
    | inr a => exact congrArg Sum.inr (τ3 a)
  rw [h1, h2, h3]

end StrandDiagram

end WFoamB
