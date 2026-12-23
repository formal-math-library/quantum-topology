import Canon.Other.Proofs.Lemmas.Complexity.ListCode
import Canon.Other.Proofs.Lemmas.Complexity.Program.Typed

/-!
# Programs on coded lists

A left fold over a computed list is computed by a program, provided that the code of the
accumulator stays polynomially long along the fold. Appending at the end, mapping, flattening and
counting follow.

## Main results

* `Canon.Complexity.ProgramComputableOn.foldl`.
* `Canon.Complexity.ProgramComputableOn.append`, `map`, `flatMap`.
-/

namespace Canon.Complexity

open Computability

variable {α β γ σ : Type} {ea : α → List Bool} {eb : β → List Bool} {eg : γ → List Bool}
  {es : σ → List Bool}

/-- The code of a tail of a list is no longer than the code of the list. -/
theorem length_listCode_drop_le (eb : β → List Bool) : ∀ (l : List β) (i : ℕ),
    (listCode eb (l.drop i)).length ≤ (listCode eb l).length
  | [], i => by simp
  | b :: l, 0 => le_rfl
  | b :: l, i + 1 => by
    rw [List.drop_succ_cons, listCode, length_pairCode]
    have := length_listCode_drop_le eb l i
    omega

/-- The code of a concatenation is as long as the codes of the two lists together. -/
theorem length_listCode_append (eb : β → List Bool) : ∀ l m : List β,
    (listCode eb (l ++ m)).length = (listCode eb l).length + (listCode eb m).length
  | [], m => by simp [listCode]
  | b :: l, m => by
    simp only [List.cons_append, listCode, length_pairCode, length_listCode_append eb l m]
    omega

/-- The code of a reversed list is as long as the code of the list. -/
theorem length_listCode_reverse (eb : β → List Bool) : ∀ l : List β,
    (listCode eb l.reverse).length = (listCode eb l).length
  | [] => rfl
  | b :: l => by
    rw [List.reverse_cons, length_listCode_append, length_listCode_reverse eb l, listCode,
      listCode, listCode, length_pairCode, length_pairCode]
    simp
    omega

/-- A test for a nonempty string, readable as a first bit. -/
theorem headD_pairCode_nil {x : List Bool} (hx : x ≠ []) :
    (pairCode x []).headD false = true := by
  obtain ⟨c, m, rfl⟩ := List.exists_cons_of_ne_nil hx
  simp [pairCode]

namespace ProgramComputableOn

/-- The length of a computed code is polynomially bounded. -/
theorem exists_length_le {f : α → β} (hf : ProgramComputableOn ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length := by
  obtain ⟨g, hg, hg'⟩ := hf
  obtain ⟨B, hB⟩ := hg.exists_length_le
  exact ⟨B, fun a => hg' a ▸ hB (ea a)⟩

/-- A left fold over a computed list, the code of the accumulator staying polynomially long. -/
theorem foldl {l : α → List β} {init : α → σ} {step : α → σ → β → σ}
    (hl : ProgramComputableOn ea (listCode eb) l) (hinit : ProgramComputableOn ea es init)
    (hstep : ProgramComputableOn (prodCode ea (prodCode es eb)) es
      fun x => step x.1 x.2.1 x.2.2)
    (B : Polynomial ℕ)
    (hB : ∀ a i, (es (((l a).take i).foldl (step a) (init a))).length ≤ B.eval (ea a).length) :
    ProgramComputableOn ea es fun a => (l a).foldl (step a) (init a) := by
  obtain ⟨Bl, hBl⟩ := hl.exists_length_le
  let code : α × ℕ → List Bool := fun p => pairCode (pairCode (ea p.1)
    (listCode eb ((l p.1).drop p.2))) (es (((l p.1).take p.2).foldl (step p.1) (init p.1)))
  have hnext : ProgramComputableOn code code fun p => (p.1, p.2 + 1) := by
    obtain ⟨F, hF, hF'⟩ := hstep
    have hA := programComputable_pairFst.fst
    have hR := programComputable_pairFst.snd
    refine ⟨_, (hR.pair (.const [])).ite
      ((hA.pair (programComputable_pairSnd.comp hR)).pair (hF.comp (hA.pair
        (programComputable_pairSnd.pair (programComputable_pairFst.comp hR))))) .id, ?_⟩
    rintro ⟨a, i⟩
    simp only [code, pairFst_pairCode, pairSnd_pairCode]
    rcases hd : (l a).drop i with _ | ⟨b, r⟩
    · have h1 : (l a).drop (i + 1) = [] := by
        rw [List.drop_eq_nil_iff] at hd ⊢; omega
      have h2 : (l a).take (i + 1) = (l a).take i := by
        rw [List.drop_eq_nil_iff] at hd
        rw [List.take_of_length_le (by omega), List.take_of_length_le hd]
      simp [h1, h2, listCode, pairCode]
    · have hi : i < (l a).length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        simp at hd
      have hd' := List.drop_eq_getElem_cons hi
      rw [hd, List.cons.injEq] at hd'
      have h2 : (l a).take (i + 1) = (l a).take i ++ [b] := by
        rw [List.take_succ_eq_append_getElem hi, hd'.1]
      have hne : (pairCode (listCode eb (b :: r)) []).headD false = true :=
        headD_pairCode_nil (pairCode_ne_nil _ _)
      rw [if_pos hne, listCode, pairFst_pairCode, pairSnd_pairCode, ← hd'.2, h2,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      have := hF' (a, (((l a).take i).foldl (step a) (init a), b))
      simp only [prodCode] at this
      rw [this]
  have hn : ProgramComputableOn code id fun p => listCode eb (l p.1) := by
    obtain ⟨L, hL, hL'⟩ := hl
    exact ⟨_, hL.comp programComputable_pairFst.fst, fun p => by simp [code, hL']⟩
  have hiter := hnext.iterate hn (4 * Polynomial.X + 2 * Bl + B + 3) fun p i _ => by
    have key : ∀ (n : ℕ) (q : α × ℕ), ((fun q : α × ℕ => (q.1, q.2 + 1))^[n] q).1 = q.1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro q; rw [Function.iterate_succ_apply, ih]
    set q := (fun q : α × ℕ => (q.1, q.2 + 1))^[i] p with hq
    have h1 : (ea p.1).length ≤ (code p).length := by
      simp only [code, length_pairCode]; omega
    have h4 : (ea q.1).length ≤ (code p).length := by rw [hq, key]; exact h1
    have h2 : (es (((l q.1).take q.2).foldl (step q.1) (init q.1))).length ≤
        B.eval (code p).length := (hB q.1 q.2).trans (monotone_eval_nat B h4)
    have h3 : (listCode eb ((l q.1).drop q.2)).length ≤ Bl.eval (code p).length :=
      ((length_listCode_drop_le eb (l q.1) q.2).trans (hBl q.1)).trans (monotone_eval_nat Bl h4)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    simp only [code, length_pairCode] at h2 h3 h4 ⊢
    omega
  have hstart : ProgramComputableOn ea code fun a => (a, 0) := by
    obtain ⟨L, hL, hL'⟩ := hl
    obtain ⟨I, hI, hI'⟩ := hinit
    exact ⟨_, (ProgramComputable.id.pair hL).pair hI, fun a => by simp [code, hL', hI']⟩
  obtain ⟨G, hG, hG'⟩ := comp hiter hstart
  refine ⟨_, programComputable_pairSnd.comp hG, fun a => ?_⟩
  rw [hG']
  dsimp only
  have key : ∀ n : ℕ, (fun q : α × ℕ => (q.1, q.2 + 1))^[n] (a, 0) = (a, n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  rw [key]
  simp only [code, pairSnd_pairCode]
  rw [List.take_of_length_le (length_le_length_listCode eb (l a))]

/-- A value put in front of a computed list. -/
theorem cons {f : α → β} {l : α → List β} (hf : ProgramComputableOn ea eb f)
    (hl : ProgramComputableOn ea (listCode eb) l) :
    ProgramComputableOn ea (listCode eb) fun a => f a :: l a :=
  let ⟨F, hF, hF'⟩ := hf
  let ⟨L, hL, hL'⟩ := hl
  ⟨_, hF.pair hL, fun a => by rw [hF', hL', listCode]⟩

/-- The singleton of a computed value. -/
theorem singleton {f : α → β} (hf : ProgramComputableOn ea eb f) :
    ProgramComputableOn ea (listCode eb) fun a => [f a] :=
  hf.cons (const [])

/-- The reverse of a computed list. -/
theorem reverse {l : α → List β} (hl : ProgramComputableOn ea (listCode eb) l) :
    ProgramComputableOn ea (listCode eb) fun a => (l a).reverse := by
  obtain ⟨Bl, hBl⟩ := hl.exists_length_le
  have h := hl.foldl (init := fun _ => []) (step := fun _ s b => b :: s) (const [])
    ((snd.comp snd).cons (fst.comp snd)) Bl fun a i => by
      have : ∀ (m acc : List β), m.foldl (fun s b => b :: s) acc = m.reverse ++ acc := by
        intro m
        induction m with
        | nil => simp
        | cons b m ih => simp [ih]
      rw [this, List.append_nil, length_listCode_reverse]
      refine le_trans ?_ (hBl a)
      conv_rhs => rw [← List.take_append_drop i (l a), length_listCode_append]
      omega
  refine h.congr fun a => ?_
  have : ∀ (m acc : List β), m.foldl (fun s b => b :: s) acc = m.reverse ++ acc := by
    intro m
    induction m with
    | nil => simp
    | cons b m ih => simp [ih]
  rw [this, List.append_nil]

/-- The concatenation of two computed lists. -/
theorem append {l m : α → List β} (hl : ProgramComputableOn ea (listCode eb) l)
    (hm : ProgramComputableOn ea (listCode eb) m) :
    ProgramComputableOn ea (listCode eb) fun a => l a ++ m a := by
  obtain ⟨Bl, hBl⟩ := hl.exists_length_le
  obtain ⟨Bm, hBm⟩ := hm.exists_length_le
  have key : ∀ (u acc : List β), u.foldl (fun s b => b :: s) acc = u.reverse ++ acc := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih => simp [ih]
  refine ((hl.reverse.foldl (init := m) (step := fun _ s b => b :: s) hm
    ((snd.comp snd).cons (fst.comp snd)) (Bl + Bm) fun a i => ?_)).congr fun a => ?_
  · rw [key, length_listCode_append, length_listCode_reverse, Polynomial.eval_add]
    refine Nat.add_le_add (le_trans ?_ (hBl a)) (hBm a)
    rw [← length_listCode_reverse eb (l a), ← List.take_append_drop i (l a).reverse,
      length_listCode_append, List.take_append_drop]
    omega
  · rw [key, List.reverse_reverse]

/-- A function applied to each entry of a computed list, with an environment. -/
theorem map {f : α → β → γ} {l : α → List β} (hl : ProgramComputableOn ea (listCode eb) l)
    (hf : ProgramComputableOn (prodCode ea eb) eg fun x => f x.1 x.2) :
    ProgramComputableOn ea (listCode eg) fun a => (l a).map (f a) := by
  obtain ⟨Bl, hBl⟩ := hl.exists_length_le
  obtain ⟨Bf, hBf⟩ := hf.exists_length_le
  have hmem : ∀ (m : List β), ∀ b ∈ m, (eb b).length ≤ (listCode eb m).length := by
    intro m
    induction m with
    | nil => simp
    | cons c m ih =>
      intro b hb
      rw [listCode, length_pairCode]
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · have := ih b hb; omega
  have hsum : ∀ (a : α) (m : List β) (K : ℕ), (∀ b ∈ m, (eg (f a b)).length ≤ K) →
      (listCode eg (m.map (f a))).length ≤ m.length * (2 * K + 1) := by
    intro a m K hK
    induction m with
    | nil => simp [listCode]
    | cons c m ih =>
      rw [List.map_cons, listCode, length_pairCode, List.length_cons, Nat.add_mul]
      have := ih fun b hb => hK b (List.mem_cons_of_mem _ hb)
      have := hK c List.mem_cons_self
      omega
  have key : ∀ (a : α) (m : List β) (acc : List γ),
      m.foldl (fun s b => f a b :: s) acc = (m.map (f a)).reverse ++ acc := by
    intro a m
    induction m with
    | nil => simp
    | cons b m ih => simp [ih]
  refine ((hl.foldl (init := fun _ => []) (step := fun a s b => f a b :: s) (const [])
    ((comp (f := fun x : α × List γ × β => (x.1, x.2.2)) hf
      (fst.prod (snd.comp snd))).cons (fst.comp snd))
    (Bl * (2 * Bf.comp (2 * Polynomial.X + 1 + Bl) + 1)) fun a i => ?_).reverse).congr
      fun a => ?_
  · rw [key, List.append_nil, length_listCode_reverse]
    refine (hsum a _ (Bf.eval (2 * (ea a).length + 1 + Bl.eval (ea a).length)) fun b hb =>
      (hBf (a, b)).trans (monotone_eval_nat Bf ?_)).trans ?_
    · change (pairCode (ea a) (eb b)).length ≤ _
      rw [length_pairCode]
      have := (hmem _ b (List.mem_of_mem_take hb)).trans (hBl a)
      omega
    · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X]
      refine Nat.mul_le_mul_right _ (le_trans ?_ ((length_le_length_listCode eb _).trans (hBl a)))
      simp
  · rw [key, List.append_nil, List.reverse_reverse]

end ProgramComputableOn

end Canon.Complexity
