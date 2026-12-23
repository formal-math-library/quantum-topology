import Canon.Lemmas.WFoam.VertexPushMap
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Short arrows are central in the algebra of arrow diagrams on strands

A short arrow is an arrow with both ends on one strand, next to each other. In the algebra
`𝒜ˢʷ(↑ₙ)` of arrow diagrams on `n` strands the short arrow on any strand commutes with every
element (`WFoamB.ArrowAlgebra.commute_of_arrow_self`): it passes an arrow head by one 4T
relation, and an arrow tail by a 4T relation, a TC relation and a renumbering of the arrows.
This is the remark of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*,
Section 4.4, that `u(a₂)` is central in `𝒜ˢʷ(↑₂)`.

In the completed algebra it follows that every combination `a` of short arrows and its
exponential commute with every element (`WFoamB.ArrowAlgebra.commute_sum_smul_arrow_self`,
`WFoamB.ArrowAlgebra.commute_exp_sum_smul_arrow_self`), that `e^{v + a} = e^a e^v`
(`WFoamB.ArrowAlgebra.exp_add_sum_smul_arrow_self`), and that `e^{v + a}` and `e^v` conjugate
in the same way (`WFoamB.ArrowAlgebra.exp_add_sum_smul_arrow_self_conj`): changing the value
`e^v` of an expansion on the vertex to `e^{v + a}` multiplies it by a central element.
-/

namespace WFoamB

namespace ArrowAlgebra

open ArrowWord StrandDiagram VertexPush

variable {n : ℕ}

/-! ### Families of words with one word replaced -/

/-- All the letters of a family of words with a single nonempty word. -/
private theorem ends_ite (k : Fin n) (l : List (ℕ ⊕ ℕ)) :
    ends (fun i : Fin n => if i = k then l else []) = l := by
  unfold ends
  have h : ∀ L : List (Fin n), L.Nodup →
      L.flatMap (fun i : Fin n => if i = k then l else []) = if k ∈ L then l else [] := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, ih hL.2]
      by_cases ha : a = k
      · subst ha
        simp [hL.1]
      · have ha' : ¬ k = a := fun h => ha h.symm
        simp [ha, ha']
  rw [h _ (List.nodup_finRange n), if_pos (List.mem_finRange k)]

/-- The letters of a family of words in which the word of strand `k` is replaced by a word
with the same letters and some more. -/
private theorem ends_update_perm (w : Fin n → List (ℕ ⊕ ℕ)) (k : Fin n) {L X : List (ℕ ⊕ ℕ)}
    (h : L.Perm (w k ++ X)) : (ends (Function.update w k L)).Perm (ends w ++ X) := by
  have h1 : (ends (Function.update w k L)).Perm
      (ends fun i => w i ++ if i = k then X else []) := by
    unfold ends
    refine List.Perm.flatMap_left _ fun i _ => ?_
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, if_pos rfl]
      exact h
    · rw [Function.update_of_ne hi, if_neg hi, List.append_nil]
  have h2 := ends_stack_perm w (fun i : Fin n => if i = k then X else []) id
  simp only [List.map_id] at h2
  refine h1.trans (h2.trans ?_)
  rw [ends_ite]

/-- A valid family of words of degree `d` stays valid, with one arrow more, when the two ends
of a new arrow number `d` are put on strand `k`. -/
private theorem isValid_update {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) (k : Fin n)
    {L : List (ℕ ⊕ ℕ)} (h : L.Perm (w k ++ [Sum.inl (degree w), Sum.inr (degree w)])) :
    degree (Function.update w k L) = degree w + 1 ∧ IsValid (Function.update w k L) := by
  refine isValid_of_perm ((ends_update_perm w k h).trans ?_)
  rw [List.range_succ, List.flatMap_append]
  exact List.Perm.append hw (by simp)

/-- A word with some letters put in its middle, one of them a letter of the word. -/
private theorem perm_insert {A B M X : List (ℕ ⊕ ℕ)} {e : ℕ ⊕ ℕ} (h : M.Perm (e :: X)) :
    (A ++ M ++ B).Perm ((A ++ e :: B) ++ X) := by
  rw [List.append_assoc, List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine (List.Perm.append_right _ h).trans ?_
  rw [List.cons_append, List.cons_append]
  exact List.Perm.cons _ List.perm_append_comm

/-- A map of words applied to a family with one word replaced. -/
private theorem update_apply_comp (w : Fin n → List (ℕ ⊕ ℕ)) (k : Fin n) (L : List (ℕ ⊕ ℕ))
    (F : List (ℕ ⊕ ℕ) → List (ℕ ⊕ ℕ)) :
    (fun i => F (Function.update w k L i)) = Function.update (fun i => F (w i)) k (F L) := by
  funext i
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- Replacing the word of strand `k` forgets the word of strand `k`. -/
private theorem update_congr {g g' : Fin n → List (ℕ ⊕ ℕ)} {k : Fin n}
    (h : ∀ i, i ≠ k → g i = g' i) (v : List (ℕ ⊕ ℕ)) :
    Function.update g k v = Function.update g' k v := by
  funext i
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, h i hi]

/-- Moving an end does nothing to a word that contains neither of the two ends. -/
private theorem flatMap_move_of_notMem {m m' : ℕ ⊕ ℕ} {l : List (ℕ ⊕ ℕ)} (h : m ∉ l)
    (h' : m' ∉ l) (c : Bool) : l.flatMap (move m m' c) = l := by
  have h1 : ∀ e ∈ l, move m m' c e = [e] := fun e he =>
    move_other (fun h1 : e = m => h (h1 ▸ he)) (fun h2 : e = m' => h' (h2 ▸ he)) c
  rw [List.flatMap_congr h1]
  simp

/-- The diagram of a valid family of words with an end moved next to another end. -/
private theorem reattach_ofWord {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) (m m' : ℕ ⊕ ℕ)
    (c : Bool) :
    (ofWord w).reattach m m' c = ofWord fun i => (w i).flatMap (move m m' c) := by
  unfold StrandDiagram.reattach
  rw [ofWord_val hw]
  rfl

/-- The degree of the diagram of a valid family of words. -/
private theorem degree_ofWord {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) :
    (ofWord w).degree = degree w := by
  unfold StrandDiagram.degree
  rw [ofWord_val hw]

/-- The words of a valid family have no repeated letter. -/
private theorem nodup_apply {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) (i : Fin n) :
    (w i).Nodup :=
  (List.nodup_flatMap.1 hw.nodup).1 i (List.mem_finRange i)

/-- Two words of a valid family have no common letter. -/
private theorem disjoint_apply {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) {i j : Fin n}
    (hij : i ≠ j) : List.Disjoint (w i) (w j) := by
  have : Std.Symm (Function.onFun List.Disjoint w) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact List.Pairwise.forall (List.nodup_flatMap.1 hw.nodup).2 (List.mem_finRange i)
    (List.mem_finRange j) hij

/-- Moving an end in a family of words with one word replaced, when the two ends are among
the letters put in the middle of the new word. -/
private theorem update_flatMap_move (w : Fin n → List (ℕ ⊕ ℕ)) (k : Fin n)
    {A B : List (ℕ ⊕ ℕ)} (M : List (ℕ ⊕ ℕ)) {m m' : ℕ ⊕ ℕ} (c : Bool) (hA : m ∉ A)
    (hA' : m' ∉ A) (hB : m ∉ B) (hB' : m' ∉ B) (hO : ∀ i, i ≠ k → m ∉ w i ∧ m' ∉ w i) :
    (fun i => (Function.update w k (A ++ M ++ B) i).flatMap (move m m' c)) =
      Function.update w k (A ++ M.flatMap (move m m' c) ++ B) := by
  rw [update_apply_comp w k _ fun l => l.flatMap (move m m' c),
    update_congr (g' := w) fun i hi => flatMap_move_of_notMem (hO i hi).1 (hO i hi).2 c,
    List.flatMap_append, List.flatMap_append, flatMap_move_of_notMem hA hA',
    flatMap_move_of_notMem hB hB']

/-- A word without the tails of the arrows `b` and `d` and without the head of `d` keeps this
property when the head of `d` is put next to the head of `b`. -/
private theorem notMem_flatMap_move_head {G : List (ℕ ⊕ ℕ)} {b d : ℕ} (hbd : b ≠ d)
    (hG : ∀ x ∈ G, x ≠ Sum.inl b ∧ Sum.elim id id x < d) (c : Bool) :
    Sum.inl b ∉ G.flatMap (move (Sum.inr d) (Sum.inr b) c) ∧
      Sum.inl d ∉ G.flatMap (move (Sum.inr d) (Sum.inr b) c) := by
  have hne : (Sum.inr d : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hbd (Sum.inr.inj h).symm
  constructor
  · rw [mem_flatMap_move hne]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by simp)
    · exact (hG _ h).1 rfl
  · rw [mem_flatMap_move hne]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by simp)
    · exact lt_irrefl _ (hG _ h).2

/-- Exchanging the numbers of the arrows `b` and `d` exchanges their heads where they stand
next to each other. -/
private theorem map_swap_flatMap_move {G : List (ℕ ⊕ ℕ)} {b d : ℕ} (hbd : b ≠ d)
    (hG : ∀ x ∈ G, x ≠ Sum.inl b ∧ Sum.elim id id x < d) :
    (G.flatMap (move (Sum.inr d) (Sum.inr b) true)).map
        (Sum.map (Equiv.swap b d) (Equiv.swap b d)) =
      G.flatMap (move (Sum.inr d) (Sum.inr b) false) := by
  have hne : (Sum.inr d : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hbd (Sum.inr.inj h).symm
  rw [List.map_flatMap]
  refine List.flatMap_congr fun y hy => ?_
  obtain ⟨h1, h2⟩ := hG y hy
  have hyd : y ≠ Sum.inr d := fun h => by
    rw [h] at h2
    exact lt_irrefl _ h2
  by_cases hyb : y = Sum.inr b
  · subst hyb
    rw [move_target hne, move_target hne]
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rw [move_other hyd hyb, move_other hyd hyb]
    rcases y with a | a
    · have ha : a ≠ b := fun h => h1 (by rw [h])
      have ha' : a ≠ d := h2.ne
      simp [Equiv.swap_apply_of_ne_of_ne ha ha']
    · have ha : a ≠ b := fun h => hyb (by rw [h])
      have ha' : a ≠ d := h2.ne
      simp [Equiv.swap_apply_of_ne_of_ne ha ha']

/-! ### A short arrow passes an arrow end -/

variable (K : Type*) [Field K]

/-- The short arrow passes the head of an arrow: one 4T relation, for the head next to the
tail and next to the head of the short arrow. -/
private theorem of_short_step_head {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) (k : Fin n)
    {A B : List (ℕ ⊕ ℕ)} {b : ℕ} (hk : w k = A ++ Sum.inr b :: B) :
    of K (ofWord (Function.update w k
        (A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b] ++ B))) =
      of K (ofWord (Function.update w k
        (A ++ [Sum.inr b, Sum.inl (degree w), Sum.inr (degree w)] ++ B))) := by
  have hb : b < degree w := hw.lt (show Sum.inr b ∈ w k by rw [hk]; simp)
  have hbd : b ≠ degree w := hb.ne
  have hdb : degree w ≠ b := hb.ne'
  have hnd := nodup_apply hw k
  rw [hk] at hnd
  have hbA : Sum.inr b ∉ A := fun h =>
    (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hbB : Sum.inr b ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hAk : ∀ x ∈ A, x ∈ w k := fun x hx => by rw [hk]; exact List.mem_append_left _ hx
  have hBk : ∀ x ∈ B, x ∈ w k := fun x hx => by
    rw [hk]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hlA : Sum.inl (degree w) ∉ A := fun h => lt_irrefl _ (hw.lt (hAk _ h))
  have hrA : Sum.inr (degree w) ∉ A := fun h => lt_irrefl _ (hw.lt (hAk _ h))
  have hlB : Sum.inl (degree w) ∉ B := fun h => lt_irrefl _ (hw.lt (hBk _ h))
  have hrB : Sum.inr (degree w) ∉ B := fun h => lt_irrefl _ (hw.lt (hBk _ h))
  have hO : ∀ i, i ≠ k → Sum.inr b ∉ w i ∧ Sum.inl (degree w) ∉ w i ∧
      Sum.inr (degree w) ∉ w i := fun i hi =>
    ⟨fun h => disjoint_apply hw hi h (show Sum.inr b ∈ w k by rw [hk]; simp),
      fun h => lt_irrefl _ (hw.lt h), fun h => lt_irrefl _ (hw.lt h)⟩
  have hW := isValid_update hw k
    (L := A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b] ++ B) (by
      rw [hk]
      exact perm_insert (List.perm_append_comm (l₁ := [Sum.inl (degree w), Sum.inr (degree w)])
        (l₂ := [Sum.inr b])))
  have key := of_reattach_fourT (K := K)
    (ofWord (Function.update w k
      (A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b] ++ B)))
    (i := b) (j := degree w) (by rw [degree_ofWord hW.2, hW.1]; omega)
    (by rw [degree_ofWord hW.2, hW.1]; omega) hbd
  rw [reattach_ofWord hW.2, reattach_ofWord hW.2, reattach_ofWord hW.2,
    reattach_ofWord hW.2] at key
  rw [update_flatMap_move w k _ true hbA hlA hbB hlB fun i hi => ⟨(hO i hi).1, (hO i hi).2.1⟩,
    update_flatMap_move w k _ false hbA hlA hbB hlB fun i hi => ⟨(hO i hi).1, (hO i hi).2.1⟩,
    update_flatMap_move w k _ true hbA hrA hbB hrB fun i hi => ⟨(hO i hi).1, (hO i hi).2.2⟩,
    update_flatMap_move w k _ false hbA hrA hbB hrB fun i hi => ⟨(hO i hi).1, (hO i hi).2.2⟩]
    at key
  have c1 : [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b].flatMap
      (move (Sum.inr b) (Sum.inl (degree w)) true) =
      [Sum.inr b, Sum.inl (degree w), Sum.inr (degree w)] := by
    simp [move, hdb]
  have c2 : [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b].flatMap
      (move (Sum.inr b) (Sum.inl (degree w)) false) =
      [Sum.inl (degree w), Sum.inr b, Sum.inr (degree w)] := by
    simp [move, hdb]
  have c3 : [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b].flatMap
      (move (Sum.inr b) (Sum.inr (degree w)) true) =
      [Sum.inl (degree w), Sum.inr b, Sum.inr (degree w)] := by
    simp [move, hdb]
  have c4 : [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b].flatMap
      (move (Sum.inr b) (Sum.inr (degree w)) false) =
      [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b] := by
    simp [move, hdb]
  rw [c1, c2, c3, c4, sub_add_sub_cancel, sub_eq_zero] at key
  exact key.symm

/-- The short arrow passes the tail of an arrow: by a 4T relation the difference is that of
two diagrams in which the heads of the two arrows are neighbours, in the two orders, and
their tails are neighbours; these two diagrams are exchanged by a TC relation and a
renumbering of the arrows. -/
private theorem of_short_step_tail {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) (k : Fin n)
    {A B : List (ℕ ⊕ ℕ)} {b : ℕ} (hk : w k = A ++ Sum.inl b :: B) :
    of K (ofWord (Function.update w k
        (A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b] ++ B))) =
      of K (ofWord (Function.update w k
        (A ++ [Sum.inl b, Sum.inl (degree w), Sum.inr (degree w)] ++ B))) := by
  have hb : b < degree w := hw.lt (show Sum.inl b ∈ w k by rw [hk]; simp)
  have hbd : b ≠ degree w := hb.ne
  have hdb : degree w ≠ b := hb.ne'
  have hnd := nodup_apply hw k
  rw [hk] at hnd
  have hAk : ∀ x ∈ A, x ∈ w k := fun x hx => by rw [hk]; exact List.mem_append_left _ hx
  have hBk : ∀ x ∈ B, x ∈ w k := fun x hx => by
    rw [hk]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hA : ∀ x ∈ A, x ≠ Sum.inl b ∧ Sum.elim id id x < degree w := fun x hx =>
    ⟨fun h => (List.nodup_append.1 hnd).2.2 _ hx _ List.mem_cons_self h, hw.lt (hAk x hx)⟩
  have hB : ∀ x ∈ B, x ≠ Sum.inl b ∧ Sum.elim id id x < degree w := fun x hx =>
    ⟨fun h => (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (h ▸ hx), hw.lt (hBk x hx)⟩
  have hO : ∀ i, i ≠ k → ∀ x ∈ w i, x ≠ Sum.inl b ∧ Sum.elim id id x < degree w :=
    fun i hi x hx =>
      ⟨fun h => disjoint_apply hw hi hx (show x ∈ w k by rw [hk, h]; simp), hw.lt hx⟩
  have hbA : Sum.inl b ∉ A := fun h => (hA _ h).1 rfl
  have hbB : Sum.inl b ∉ B := fun h => (hB _ h).1 rfl
  have hlA : Sum.inl (degree w) ∉ A := fun h => lt_irrefl _ (hA _ h).2
  have hrA : Sum.inr (degree w) ∉ A := fun h => lt_irrefl _ (hA _ h).2
  have hlB : Sum.inl (degree w) ∉ B := fun h => lt_irrefl _ (hB _ h).2
  have hrB : Sum.inr (degree w) ∉ B := fun h => lt_irrefl _ (hB _ h).2
  have hbO : ∀ i, i ≠ k → Sum.inl b ∉ w i := fun i hi h => (hO i hi _ h).1 rfl
  have hlO : ∀ i, i ≠ k → Sum.inl (degree w) ∉ w i := fun i hi h => lt_irrefl _ (hO i hi _ h).2
  have hrO : ∀ i, i ≠ k → Sum.inr (degree w) ∉ w i := fun i hi h => lt_irrefl _ (hO i hi _ h).2
  have hne : (Sum.inr (degree w) : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hdb (Sum.inr.inj h)
  -- the family of the statement, and the one with the tail between the ends of the short arrow
  have hW := isValid_update hw k
    (L := A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b] ++ B) (by
      rw [hk]
      exact perm_insert (List.perm_append_comm (l₁ := [Sum.inl (degree w), Sum.inr (degree w)])
        (l₂ := [Sum.inl b])))
  have hY := isValid_update hw k
    (L := A ++ [Sum.inl (degree w), Sum.inl b, Sum.inr (degree w)] ++ B) (by
      rw [hk]
      exact perm_insert (List.Perm.swap _ _ _))
  -- 4T: the head of the short arrow next to the two ends of the arrow `b`
  have h4 := of_reattach_fourT (K := K)
    (ofWord (Function.update w k
      (A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b] ++ B)))
    (i := degree w) (j := b) (by rw [degree_ofWord hW.2, hW.1]; omega)
    (by rw [degree_ofWord hW.2, hW.1]; omega) hdb
  rw [reattach_ofWord hW.2, reattach_ofWord hW.2, reattach_ofWord hW.2,
    reattach_ofWord hW.2,
    update_flatMap_move w k _ true hrA hbA hrB hbB fun i hi => ⟨hrO i hi, hbO i hi⟩,
    update_flatMap_move w k _ false hrA hbA hrB hbB fun i hi => ⟨hrO i hi, hbO i hi⟩] at h4
  have c1 : [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b].flatMap
      (move (Sum.inr (degree w)) (Sum.inl b) true) =
      [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b] := by
    simp [move, hdb]
  have c2 : [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b].flatMap
      (move (Sum.inr (degree w)) (Sum.inl b) false) =
      [Sum.inl (degree w), Sum.inl b, Sum.inr (degree w)] := by
    simp [move, hdb]
  rw [c1, c2] at h4
  -- TC: the tail of the arrow `b` passes the tail of the short arrow
  have hT := of_reattach_tc (K := K)
    (ofWord (Function.update w k
      (A ++ [Sum.inl (degree w), Sum.inl b, Sum.inr (degree w)] ++ B)))
    (i := b) (j := degree w) (by rw [degree_ofWord hY.2, hY.1]; omega)
    (by rw [degree_ofWord hY.2, hY.1]; omega) hbd
  rw [reattach_ofWord hY.2, reattach_ofWord hY.2,
    update_flatMap_move w k _ true hbA hlA hbB hlB fun i hi => ⟨hbO i hi, hlO i hi⟩,
    update_flatMap_move w k _ false hbA hlA hbB hlB fun i hi => ⟨hbO i hi, hlO i hi⟩] at hT
  have c3 : [Sum.inl (degree w), Sum.inl b, Sum.inr (degree w)].flatMap
      (move (Sum.inl b) (Sum.inl (degree w)) true) =
      [Sum.inl b, Sum.inl (degree w), Sum.inr (degree w)] := by
    simp [move, hdb]
  have c4 : [Sum.inl (degree w), Sum.inl b, Sum.inr (degree w)].flatMap
      (move (Sum.inl b) (Sum.inl (degree w)) false) =
      [Sum.inl (degree w), Sum.inl b, Sum.inr (degree w)] := by
    simp [move, hdb]
  rw [c3, c4] at hT
  -- the two diagrams with neighbouring heads
  have eP : ∀ c : Bool, (fun i => (Function.update w k
      (A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b] ++ B) i).flatMap
        (move (Sum.inr (degree w)) (Sum.inr b) c)) =
      Function.update (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) c)) k
        (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c) ++
          [Sum.inl (degree w), Sum.inl b] ++
            B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c)) := by
    intro c
    rw [update_apply_comp w k _ fun l => l.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c),
      List.flatMap_append, List.flatMap_append]
    congr 3
    simp [move]
  have hU : ∀ c : Bool,
      degree (Function.update
        (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) c)) k
        (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c) ++
          [Sum.inl (degree w), Sum.inl b] ++
            B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c))) = degree w + 1 ∧
      IsValid (Function.update
        (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) c)) k
        (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c) ++
          [Sum.inl (degree w), Sum.inl b] ++
            B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) c))) := by
    intro c
    have h := isValid_move hW.2 (m := Sum.inr (degree w)) (m' := Sum.inr b)
      ((hW.2.mem_ends _).2 (by rw [hW.1]; exact Nat.lt_succ_self _))
      ((hW.2.mem_ends _).2 (by rw [hW.1]; exact Nat.lt_succ_of_lt hb)) hne c
    rw [eP c, hW.1] at h
    exact h
  rw [eP true, eP false] at h4
  -- TC: the two neighbouring tails are exchanged
  have hA' := fun c => notMem_flatMap_move_head hbd hA c
  have hB' := fun c => notMem_flatMap_move_head hbd hB c
  have hO' := fun c i hi => notMem_flatMap_move_head hbd (hO i hi) c
  have comp : ∀ c : Bool, (fun i => (Function.update
      (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) true)) k
      (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true) ++
        [Sum.inl (degree w), Sum.inl b] ++
          B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true)) i).flatMap
            (move (Sum.inl b) (Sum.inl (degree w)) c)) =
      Function.update (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) true)) k
        (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true) ++
          [Sum.inl (degree w), Sum.inl b].flatMap (move (Sum.inl b) (Sum.inl (degree w)) c) ++
            B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true)) := fun c =>
    update_flatMap_move _ k _ c (hA' true).1 (hA' true).2 (hB' true).1 (hB' true).2
      fun i hi => hO' true i hi
  have c5 : [Sum.inl (degree w), Sum.inl b].flatMap
      (move (Sum.inl b) (Sum.inl (degree w)) true) = [Sum.inl b, Sum.inl (degree w)] := by
    simp [move, hdb]
  have c6 : [Sum.inl (degree w), Sum.inl b].flatMap
      (move (Sum.inl b) (Sum.inl (degree w)) false) = [Sum.inl (degree w), Sum.inl b] := by
    simp [move, hdb]
  have hTC := of_reattach_tc (K := K)
    (ofWord (Function.update
      (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) true)) k
      (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true) ++
        [Sum.inl (degree w), Sum.inl b] ++
          B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true))))
    (i := b) (j := degree w) (by rw [degree_ofWord (hU true).2, (hU true).1]; omega)
    (by rw [degree_ofWord (hU true).2, (hU true).1]; omega) hbd
  rw [reattach_ofWord (hU true).2, reattach_ofWord (hU true).2, comp true, comp false, c5, c6]
    at hTC
  have hU' := isValid_move (hU true).2 (m := Sum.inl b) (m' := Sum.inl (degree w))
    (((hU true).2.mem_ends _).2 (by rw [(hU true).1]; exact Nat.lt_succ_of_lt hb))
    (((hU true).2.mem_ends _).2 (by rw [(hU true).1]; exact Nat.lt_succ_self _))
    (fun h => hbd (Sum.inl.inj h)) true
  rw [comp true, c5] at hU'
  -- renumbering: the arrow `b` and the short arrow exchange their numbers
  have hR := of_eq_of_rename (K := K)
    (ofWord (Function.update
      (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) true)) k
      (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true) ++
        [Sum.inl b, Sum.inl (degree w)] ++
          B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) true))))
    (ofWord (Function.update
      (fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) false)) k
      (A.flatMap (move (Sum.inr (degree w)) (Sum.inr b) false) ++
        [Sum.inl (degree w), Sum.inl b] ++
          B.flatMap (move (Sum.inr (degree w)) (Sum.inr b) false))))
    (Equiv.swap b (degree w)) (by
      rw [ofWord_val (hU false).2, ofWord_val hU'.2]
      unfold rename
      rw [update_apply_comp _ k _
          fun l => l.map (Sum.map (Equiv.swap b (degree w)) (Equiv.swap b (degree w))),
        update_congr (g' := fun i => (w i).flatMap (move (Sum.inr (degree w)) (Sum.inr b) false))
          fun i hi => map_swap_flatMap_move hbd (hO i hi),
        List.map_append, List.map_append, map_swap_flatMap_move hbd hA,
        map_swap_flatMap_move hbd hB]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
  rw [← hR, sub_eq_zero.1 hTC, sub_self, add_zero, sub_eq_zero] at h4
  exact h4.trans (sub_eq_zero.1 hT).symm

/-- The short arrow may stand anywhere on its strand: all its places give the same class. -/
private theorem of_short_move {w : Fin n → List (ℕ ⊕ ℕ)} (hw : IsValid w) (k : Fin n) :
    ∀ B A : List (ℕ ⊕ ℕ), w k = A ++ B →
      of K (ofWord (Function.update w k
          (A ++ [Sum.inl (degree w), Sum.inr (degree w)] ++ B))) =
        of K (ofWord (Function.update w k
          (w k ++ [Sum.inl (degree w), Sum.inr (degree w)]))) := by
  intro B
  induction B with
  | nil =>
    intro A hA
    rw [List.append_nil] at hA
    rw [List.append_nil, hA]
  | cons e B ih =>
    intro A hA
    have h1 := ih (A ++ [e]) (by rw [hA, List.append_assoc, List.singleton_append])
    rw [← h1]
    rcases e with b | b
    · have h2 := of_short_step_tail K hw k hA
      have e1 : A ++ [Sum.inl (degree w), Sum.inr (degree w)] ++ Sum.inl b :: B =
          A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inl b] ++ B := by simp
      have e2 : A ++ [Sum.inl b] ++ [Sum.inl (degree w), Sum.inr (degree w)] ++ B =
          A ++ [Sum.inl b, Sum.inl (degree w), Sum.inr (degree w)] ++ B := by simp
      rw [e1, e2]
      exact h2
    · have h2 := of_short_step_head K hw k hA
      have e1 : A ++ [Sum.inl (degree w), Sum.inr (degree w)] ++ Sum.inr b :: B =
          A ++ [Sum.inl (degree w), Sum.inr (degree w), Sum.inr b] ++ B := by simp
      have e2 : A ++ [Sum.inr b] ++ [Sum.inl (degree w), Sum.inr (degree w)] ++ B =
          A ++ [Sum.inr b, Sum.inl (degree w), Sum.inr (degree w)] ++ B := by simp
      rw [e1, e2]
      exact h2

/-! ### The short arrow is central -/

/-- The words of a short arrow on strand `k` form a diagram with one arrow. -/
private theorem isValid_short (k : Fin n) :
    ArrowWord.degree
        (fun i : Fin n => if i = k then [(Sum.inl 0 : ℕ ⊕ ℕ), Sum.inr 0] else []) = 1 ∧
      IsValid (fun i : Fin n => if i = k then [(Sum.inl 0 : ℕ ⊕ ℕ), Sum.inr 0] else []) := by
  unfold IsValid ArrowWord.degree
  rw [ends_ite]
  exact ⟨by decide, by decide⟩

/-- The short arrow on strand `k`, by its words. -/
private theorem arrow_self_eq (k : Fin n) :
    arrow k k =
      ofWord (fun i : Fin n => if i = k then [(Sum.inl 0 : ℕ ⊕ ℕ), Sum.inr 0] else []) := by
  unfold arrow
  congr 1
  funext i
  by_cases hi : i = k
  · simp [hi]
  · simp [hi]

/-- The short arrow on strand `k` is a diagram with one arrow. -/
theorem degree_arrow_self (k : Fin n) : (arrow k k).degree = 1 := by
  rw [arrow_self_eq, degree_ofWord (isValid_short k).2]
  exact (isValid_short k).1

/-- A diagram with the short arrow on strand `k` stacked on top of it. -/
private theorem mul_arrow_self (D : StrandDiagram n) (k : Fin n) :
    D * arrow k k = ofWord (Function.update D.1 k
      (D.1 k ++ [Sum.inl (degree D.1), Sum.inr (degree D.1)])) := by
  change stack D (arrow k k) = _
  unfold stack
  congr 1
  funext i
  rw [arrow_self_eq, ofWord_val (isValid_short k).2]
  beta_reduce
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, if_pos rfl]
    simp [StrandDiagram.degree]
  · rw [Function.update_of_ne hi, if_neg hi, List.map_nil, List.append_nil]

/-- Renumbering undoes the shift of the numbers of the arrows of the upper diagram of a stack
on one arrow. -/
private theorem map_unshift (d : ℕ) (l : List (ℕ ⊕ ℕ)) :
    (l.map (Sum.map (· + 1) (· + 1))).map
        (Sum.map (fun j => if j = 0 then d else j - 1) fun j => if j = 0 then d else j - 1) =
      l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x _ => ?_
  rcases x with a | a <;> simp

/-- The class of a diagram stacked on top of the short arrow on strand `k`: the short arrow
stands at the bottom of strand `k`. -/
private theorem of_arrow_self_mul (D : StrandDiagram n) (k : Fin n) :
    of K (arrow k k * D) = of K (ofWord (Function.update D.1 k
      ([] ++ [Sum.inl (degree D.1), Sum.inr (degree D.1)] ++ D.1 k))) := by
  have hv := isValid_update D.2 k
    (L := [] ++ [Sum.inl (degree D.1), Sum.inr (degree D.1)] ++ D.1 k)
    (by rw [List.nil_append]; exact List.perm_append_comm)
  refine of_eq_of_rename (K := K) _ _ (fun j => if j = 0 then degree D.1 else j - 1) ?_
  rw [ofWord_val hv.2]
  change _ = rename _ (stack (arrow k k) D).1
  rw [stack_val, degree_arrow_self, arrow_self_eq, ofWord_val (isValid_short k).2]
  unfold rename
  funext i
  beta_reduce
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, if_pos rfl, List.map_append, map_unshift]
    simp
  · rw [Function.update_of_ne hi, if_neg hi, List.nil_append, map_unshift]

/-- The class of the short arrow on strand `k` commutes with the class of every diagram. -/
theorem of_arrow_self_mul_of (k : Fin n) (D : StrandDiagram n) :
    of K (arrow k k) * of K D = of K D * of K (arrow k k) := by
  rw [← of_mul, ← of_mul, of_arrow_self_mul, mul_arrow_self]
  exact of_short_move K D.2 k (D.1 k) [] (List.nil_append _).symm

/-- **Short arrows are central**: in the algebra of arrow diagrams on `n` strands, the short
arrow on any strand commutes with every element. The source states this for two strands:
`u(a₂)` is central in `𝒜ˢʷ(↑₂)`. -/
theorem commute_of_arrow_self (k : Fin n) (x : ArrowAlgebra K n) :
    Commute (of K (arrow k k)) x := by
  obtain ⟨y, rfl⟩ : ∃ y, mk K n y = x := Ideal.Quotient.mkₐ_surjective K _ x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact of_arrow_self_mul_of K k D
  | add f g hf hg =>
    rw [map_add]
    exact hf.add_right hg
  | smul r f hf =>
    rw [map_smul]
    exact hf.smul_right r

/-! ### Short arrows in the completed algebra -/

/-- The short arrow on strand `k` as a homogeneous element of degree one. -/
theorem coe_homogeneous_arrow_self (k : Fin n) :
    (homogeneous K 1 (arrow k k) : ArrowAlgebra K n) = of K (arrow k k) := by
  unfold homogeneous
  rw [dif_pos (degree_arrow_self k)]

/-- In the completed algebra of arrow diagrams on `n` strands, the short arrow on any strand
commutes with every element. -/
theorem commute_ofHomogeneous_arrow_self (k : Fin n)
    (y : GradedCompletion (degreePart K n)) :
    Commute (GradedCompletion.ofHomogeneous (degreePart K n) 1 (homogeneous K 1 (arrow k k)))
      y := by
  have h : GradedCompletion.ofHomogeneous (degreePart K n) 1 (homogeneous K 1 (arrow k k)) * y =
      y * GradedCompletion.ofHomogeneous (degreePart K n) 1 (homogeneous K 1 (arrow k k)) := by
    refine GradedCompletion.ext fun d => ?_
    rw [GradedCompletion.component_mul, GradedCompletion.component_mul]
    conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Prod.fst_swap, Prod.snd_swap, GradedCompletion.component_ofHomogeneous]
    split_ifs with hp
    · rw [coe_homogeneous_arrow_self]
      exact commute_of_arrow_self K k _
    · rw [zero_mul, mul_zero]
  exact h

/-- In the completed algebra of arrow diagrams, every combination of the short arrows on the
strands commutes with every element: the image `u(a_n)` of the short arrows is central. -/
theorem commute_sum_smul_arrow_self (α : Fin n → K) (y : GradedCompletion (degreePart K n)) :
    Commute (∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
      (homogeneous K 1 (arrow k k))) y :=
  Commute.sum_left _ _ _ fun k _ => (commute_ofHomogeneous_arrow_self K k y).smul_left (α k)

/-- A combination of short arrows has no term of degree zero. -/
theorem component_zero_sum_smul_arrow_self (α : Fin n → K) :
    GradedCompletion.component (degreePart K n) 0
      (∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k))) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero]

variable [CharZero K]

/-- The exponential of an element that commutes with `y` commutes with `y`. -/
private theorem commute_exp_of_commute {x y : GradedCompletion (degreePart K n)}
    (hx : GradedCompletion.component (degreePart K n) 0 x = 0) (h : Commute x y) :
    Commute (GradedCompletion.exp x) y := by
  refine Subtype.ext ?_
  change (GradedCompletion.exp x : PowerSeries (ArrowAlgebra K n)) * (y : PowerSeries _) =
    (y : PowerSeries _) * (GradedCompletion.exp x : PowerSeries (ArrowAlgebra K n))
  rw [GradedCompletion.coe_exp]
  exact GradedCompletion.commute_evalSeries_left
    (GradedCompletion.constantCoeff_coe_of_component_zero hx) (congrArg Subtype.val h.eq)
    (PowerSeries.exp ℚ)

/-- The exponential of a combination of short arrows commutes with every element of the
completed algebra of arrow diagrams. -/
theorem commute_exp_sum_smul_arrow_self (α : Fin n → K)
    (y : GradedCompletion (degreePart K n)) :
    Commute (GradedCompletion.exp (∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
      (homogeneous K 1 (arrow k k)))) y :=
  commute_exp_of_commute K (component_zero_sum_smul_arrow_self K α)
    (commute_sum_smul_arrow_self K α y)

/-- **Short arrows split off an exponential**: for `v` without a term of degree zero and a
combination `a` of short arrows, `e^{v + a} = e^a e^v`, with `e^a` central. So a value
`e^{v + a}` differs from the value `e^v` by a central factor. -/
theorem exp_add_sum_smul_arrow_self (α : Fin n → K) {v : GradedCompletion (degreePart K n)}
    (hv : GradedCompletion.component (degreePart K n) 0 v = 0) :
    GradedCompletion.exp (v + ∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k))) =
      GradedCompletion.exp (∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k))) * GradedCompletion.exp v := by
  rw [add_comm]
  exact GradedCompletion.exp_add (component_zero_sum_smul_arrow_self K α) hv
    (commute_sum_smul_arrow_self K α v)

/-- **Conjugation does not see short arrows**: for `v` without a term of degree zero and a
combination `a` of short arrows, conjugation by `e^{v + a}` is conjugation by `e^v`. -/
theorem exp_add_sum_smul_arrow_self_conj (α : Fin n → K)
    {v : GradedCompletion (degreePart K n)}
    (hv : GradedCompletion.component (degreePart K n) 0 v = 0)
    (x : GradedCompletion (degreePart K n)) :
    GradedCompletion.exp (v + ∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k))) * x *
      GradedCompletion.exp (-(v + ∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k)))) =
      GradedCompletion.exp v * x * GradedCompletion.exp (-v) := by
  have ha := component_zero_sum_smul_arrow_self K α
  have hc := commute_sum_smul_arrow_self K α
  have hv' : GradedCompletion.component (degreePart K n) 0 (-v) = 0 := by
    rw [map_neg, hv, neg_zero]
  have ha' : GradedCompletion.component (degreePart K n) 0
      (-∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k))) = 0 := by
    rw [map_neg, ha, neg_zero]
  have e2 : GradedCompletion.exp
      (-(v + ∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k)))) =
      GradedCompletion.exp (-∑ k, α k • GradedCompletion.ofHomogeneous (degreePart K n) 1
        (homogeneous K 1 (arrow k k))) * GradedCompletion.exp (-v) := by
    rw [neg_add, add_comm]
    exact GradedCompletion.exp_add ha' hv' (hc (-v)).neg_left
  rw [exp_add_sum_smul_arrow_self K α hv, e2, mul_assoc (GradedCompletion.exp (∑ k, _)),
    (commute_exp_sum_smul_arrow_self K α (GradedCompletion.exp v * x)).eq, mul_assoc,
    ← mul_assoc (GradedCompletion.exp (∑ k, _)), GradedCompletion.exp_mul_exp_neg ha, one_mul]

end ArrowAlgebra

end WFoamB
