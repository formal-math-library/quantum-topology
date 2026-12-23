import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Good
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Join

/-!
# The value of a good state is unique

All ways of contracting a good state to the end give isotopic diagrams, by induction on the number
of slots. Two first steps either commute or contract parallel edges between the same two vertices;
parallel edges are joined by a chain of edges in which each is next to the one before.
-/

namespace Canon.CodeValue

open SlicedTangle (PlainIsotopic)

variable {κ X : Type} {e : X → End κ}

/-- Two states whose values are isotopic. -/
def Agree (G : Edges e) (S T : State e) : Prop :=
  ∀ w w', Value G S w → Value G T w' → PlainIsotopic [] [] w w'

variable {G : Edges e}

theorem Agree.symm {S T : State e} (h : Agree G S T) : Agree G T S :=
  fun w w' hw hw' => (h w' w hw' hw).symm

/-- A state with a value that agrees with two others makes them agree. -/
theorem Agree.trans {S T U : State e} (h : Agree G S T) (h' : Agree G T U) (hT : IsGood G T) :
    Agree G S U := by
  intro w w' hw hw'
  obtain ⟨v, hv⟩ := hT.exists_value
  exact (h w v hw hv).trans (h' v w' hv hw')

theorem stateSlots_done {l : List (Vertex e)} (h : ∀ v ∈ l, v.slots = []) :
    stateSlots (↑(l.map Vertex.cls) : State e) = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  obtain ⟨v, hv, hxv⟩ := mem_stateSlots.1 hx
  obtain ⟨u, hu, hu'⟩ := List.mem_map.1 (Multiset.mem_coe.1 hv)
  have := (Vertex.Rot.isRotated (Quotient.exact hu')).perm
  rw [h u hu] at this
  simp [← this.nil_eq] at hxv

theorem Value.exists_of_slots {S : State e} {w : Word κ} (h : Value G S w)
    (hS : stateSlots S ≠ 0) : ∃ x T, Contract G x S T ∧ Value G T w := by
  cases h with
  | done l hl => exact absurd (stateSlots_done hl) hS
  | step x hx h' => exact ⟨x, _, hx, h'⟩

theorem agree_of_slots_eq_zero {S : State e} (hS : stateSlots S = 0) : Agree G S S := by
  intro w w' hw hw'
  cases hw with
  | step x hx _ => simp [hx.stateSlots_eq] at hS
  | done l hl =>
    generalize hq : (↑(l.map fun v => (⟦v⟧ : Quotient (rotSetoid e))) : State e) = S' at hw' hS
    cases hw' with
    | step x hx _ => simp [hx.stateSlots_eq] at hS
    | done l' hl' => exact plainIsotopic_flatMap_word hl hl' hq

/-- States of fewer than `n` slots agree with themselves. -/
def AgreeBelow (G : Edges e) (n : ℕ) : Prop :=
  ∀ S : State e, IsGood G S → (stateSlots S).card < n → Agree G S S

variable {x z : X} {S T T' W : State e} {n : ℕ}

theorem Contract.card_lt (h : Contract G x S T) : (stateSlots T).card < (stateSlots S).card := by
  rw [h.stateSlots_eq]
  simp
  omega

/-- Two first steps that can both be followed by steps to one state agree. -/
theorem agree_of_meet (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    (h : Contract G x S T) (h' : Contract G z S T') {x' z' : X} (k : Contract G x' T W)
    (k' : Contract G z' T' W) : Agree G T T' := by
  intro w w' hw hw'
  obtain ⟨v, hv⟩ := ((hS.of_contract h).of_contract k).exists_value
  exact (ih T (hS.of_contract h) (lt_of_lt_of_le h.card_lt hn) w v hw (.step x' k hv)).trans
    (ih T' (hS.of_contract h') (lt_of_lt_of_le h'.card_lt hn) v w' (.step z' k' hv) hw')

theorem Contract.add (h : Contract G x S T) (R : State e) : Contract G x (S + R) (T + R) := by
  cases h with
  | join u v A B C hu hv S =>
    simpa only [Multiset.cons_add] using Contract.join u v A B C hu hv (S + R)
  | close v A B hv S => simpa only [Multiset.cons_add] using Contract.close v A B hv (S + R)

/-- Steps in different places agree. -/
theorem agree_of_disjoint (ih : AgreeBelow G n) (hn : (stateSlots S).card ≤ n)
    {M M' N N' R : State e} (hS : IsGood G S) (hdec : S = M + N + R) (h : Contract G x S T)
    (h' : Contract G z S T') (hM : Contract G x M M') (hN : Contract G z N N') :
    Agree G T T' := by
  have e₁ : T = M' + N + R := h.unique (hdec ▸ (hM.add N).add R) hS.nodup
  have e₂ : T' = M + N' + R := by
    refine h'.unique ?_ hS.nodup
    have h₁ : N + M + R = S := by rw [hdec, add_comm N M]
    have := (hN.add M).add R
    rwa [h₁, add_comm N' M] at this
  refine agree_of_meet ih hS hn h h' (x' := z) (z' := x) (W := M' + N' + R) ?_
    (e₂ ▸ (hM.add N').add R)
  rw [e₁, add_comm M' N, add_comm M' N']
  exact (hN.add M').add R

/-- Some representative begins with a given slot. -/
theorem exists_head_of_mem {v : Vertex e} (h : x ∈ v.slots) :
    ∃ (v' : Vertex e) (B : List X), v'.cls = v.cls ∧ v'.slots = x :: B := by
  obtain ⟨A, B, hA⟩ := List.append_of_mem h
  exact ⟨v.turn A _ hA, B ++ A, (Quotient.sound (Vertex.rot_turn v A _ hA)).symm,
    by simp [Vertex.turn]⟩

theorem exists_cons_cons {α : Type*} {s : Multiset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) : ∃ r, s = a ::ₘ b ::ₘ r := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 hb).resolve_left hne.symm)
  exact ⟨r', rfl⟩

/-- Two joins in a row of three vertices agree. -/
theorem agree_chain (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {u v w : Vertex e} {B C₁ C₂ D : List X} (hu : u.slots = ([] ++ [x]) ++ B)
    (hv : v.slots = G.partner x :: (C₁ ++ z :: C₂)) (hw : w.slots = G.partner z :: D)
    {R : State e} (hdec : S = u.cls ::ₘ v.cls ::ₘ w.cls ::ₘ R) (h : Contract G x S T)
    (h' : Contract G z S T') : Agree G T T' := by
  let g := u.graft v [] x (G.partner x) B (C₁ ++ z :: C₂) hu hv (G.flip x)
  have hv' : v.slots = ((G.partner x :: C₁) ++ [z]) ++ C₂ := by simp [hv]
  let m := v.graft w (G.partner x :: C₁) z (G.partner z) C₂ D hv' hw (G.flip z)
  have hm : m.slots = G.partner x :: (C₁ ++ (D ++ C₂)) := by
    simp [m, Vertex.graft, Vertex.close]
  have hg : g.slots = (C₁ ++ [z]) ++ (C₂ ++ B) := by simp [g, Vertex.graft, Vertex.close]
  have e₁ : T = g.cls ::ₘ w.cls ::ₘ R :=
    h.unique (hdec ▸ Contract.join u v [] B _ hu hv (w.cls ::ₘ R)) hS.nodup
  have e₂ : T' = m.cls ::ₘ u.cls ::ₘ R := by
    refine h'.unique ?_ hS.nodup
    have h₁ : v.cls ::ₘ w.cls ::ₘ u.cls ::ₘ R = S := by
      rw [hdec, Multiset.cons_swap w.cls u.cls, Multiset.cons_swap v.cls u.cls]
    exact h₁ ▸ Contract.join v w _ C₂ D hv' hw (u.cls ::ₘ R)
  refine agree_of_meet ih hS hn h h' (x' := z) (z' := x) (e₁ ▸ Contract.join g w C₁ _ D hg hw R) ?_
  rw [e₂, Multiset.cons_swap]
  have key : (u.graft m [] x (G.partner x) B _ hu hm (G.flip x)).cls =
      (g.graft w C₁ z (G.partner z) (C₂ ++ B) D hg hw (G.flip z)).cls := by
    refine Vertex.Iso.cls_eq (Vertex.Iso.symm ?_)
    have c₁ := (Vertex.close_insert_right (u.insert v [x] B (by simpa using hu)) w [] x
      (G.partner x) (C₁ ++ [z]) (C₂ ++ B) (G.flip x) (by simp [Vertex.insert, hv])
      (by simp [Vertex.close]) (by simp [Vertex.insert, hv])
      (by simp [Vertex.insert, hv])).close (A := C₁) (x := z) (y := G.partner z)
      (B := D ++ (C₂ ++ B)) (by simp [Vertex.close, Vertex.insert, hw])
      (by simp [Vertex.close, Vertex.insert, hw]) (G.flip z)
    have c₂ := Vertex.close_close ((u.insert v [x] B (by simpa using hu)).insert w
      ([x] ++ (G.partner x :: C₁ ++ [z])) (C₂ ++ B) (by simp [Vertex.insert, hv]))
      [] x (G.partner x) C₁ z (G.partner z) (D ++ (C₂ ++ B)) (G.flip x) (G.flip z)
      (by simp [Vertex.insert, hw]) (by simp [Vertex.close]) (by simp [Vertex.insert, hw])
      (by simp [Vertex.close])
    have c₃ := ((Vertex.insert_insert u v w [x] B (G.partner x :: C₁ ++ [z]) C₂
      (by simpa using hu) (by simp [hv]) (by simp [Vertex.insert, hv])).close
      (A := [x] ++ (G.partner x :: C₁)) (x := z) (y := G.partner z) (B := (D ++ C₂) ++ B)
      (by simp [Vertex.insert, hw]) (by simp [Vertex.insert, hw]) (G.flip z)).close
      (A := []) (x := x) (y := G.partner x) (B := C₁ ++ ((D ++ C₂) ++ B))
      (by simp [Vertex.close]) (by simp [Vertex.close]) (G.flip x)
    have c₄ := (Vertex.insert_close u (v.insert w (G.partner x :: C₁ ++ [z]) C₂ (by simp [hv]))
      [x] B (G.partner x :: C₁) z (G.partner z) (D ++ C₂) (by simpa using hu)
      (by simp [Vertex.insert, hw]) (G.flip z) (by simp [Vertex.insert, hw])).close
      (A := []) (x := x) (y := G.partner x) (B := C₁ ++ ((D ++ C₂) ++ B))
      (by simp [Vertex.close]) (by simp [Vertex.close, Vertex.insert]) (G.flip x)
    exact (Vertex.Iso.of_eq (by simp [g, Vertex.graft, Vertex.close])
        (by simp [g, Vertex.graft, Vertex.close, Vertex.insert])).trans (c₁.trans
      ((Vertex.Iso.of_eq (by simp [Vertex.close])
        (by simp [Vertex.close, Vertex.insert, hw])).trans (c₂.trans
      ((Vertex.Iso.of_eq (by simp [Vertex.close])
        (by simp [Vertex.close, Vertex.insert])).trans (c₃.trans
      ((Vertex.Iso.of_eq (by simp [Vertex.close])
        (by simp [Vertex.close, Vertex.insert])).trans (c₄.trans
      (Vertex.Iso.of_eq (by simp [Vertex.graft, Vertex.close, m])
        (by simp [Vertex.graft, Vertex.close, Vertex.insert, m, hw])))))))))
  show Contract G x _ (Vertex.cls _ ::ₘ R)
  rw [← key]
  exact Contract.join u m [] B _ hu hm R

/-- A join and a pair closed in the joined vertex agree. -/
theorem agree_join_loop (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {u v : Vertex e} {B C₁ C₂ : List X} (hu : u.slots = ([] ++ [x]) ++ B)
    (hv : v.slots = G.partner x :: (C₁ ++ z :: G.partner z :: C₂))
    {R : State e} (hdec : S = u.cls ::ₘ v.cls ::ₘ R) (h : Contract G x S T)
    (h' : Contract G z S T') : Agree G T T' := by
  let g := u.graft v [] x (G.partner x) B (C₁ ++ z :: G.partner z :: C₂) hu hv (G.flip x)
  have hv' : v.slots = (G.partner x :: C₁) ++ z :: G.partner z :: C₂ := by simp [hv]
  let m := v.close (G.partner x :: C₁) z (G.partner z) C₂ hv' (G.flip z)
  have hm : m.slots = G.partner x :: (C₁ ++ C₂) := by simp [m, Vertex.close]
  have hg : g.slots = C₁ ++ z :: G.partner z :: (C₂ ++ B) := by
    simp [g, Vertex.graft, Vertex.close]
  have e₁ : T = g.cls ::ₘ R := h.unique (hdec ▸ Contract.join u v [] B _ hu hv R) hS.nodup
  have e₂ : T' = u.cls ::ₘ m.cls ::ₘ R := by
    refine h'.unique ?_ hS.nodup
    rw [hdec, Multiset.cons_swap u.cls m.cls, Multiset.cons_swap u.cls v.cls]
    exact Contract.close v _ C₂ hv' (u.cls ::ₘ R)
  refine agree_of_meet ih hS hn h h' (x' := z) (z' := x) (e₁ ▸ Contract.close g C₁ _ hg R) ?_
  rw [e₂]
  have key : (u.graft m [] x (G.partner x) B _ hu hm (G.flip x)).cls =
      (g.close C₁ z (G.partner z) (C₂ ++ B) hg (G.flip z)).cls := by
    refine Vertex.Iso.cls_eq (Vertex.Iso.symm ?_)
    have c₂ := Vertex.close_close (u.insert v [x] B (by simpa using hu)) [] x (G.partner x) C₁ z
      (G.partner z) (C₂ ++ B) (G.flip x) (G.flip z) (by simp [Vertex.insert, hv])
      (by simp [Vertex.close]) (by simp [Vertex.insert, hv]) (by simp [Vertex.close])
    have c₄ := (Vertex.insert_close u v [x] B (G.partner x :: C₁) z (G.partner z) C₂
      (by simpa using hu) hv' (G.flip z) (by simp [Vertex.insert, hv])).close
      (A := []) (x := x) (y := G.partner x) (B := C₁ ++ (C₂ ++ B))
      (by simp [Vertex.close]) (by simp [Vertex.close, Vertex.insert]) (G.flip x)
    exact (Vertex.Iso.of_eq (by simp [g, Vertex.graft, Vertex.close])
        (by simp [g, Vertex.graft, Vertex.close, Vertex.insert])).trans (c₂.trans
      ((Vertex.Iso.of_eq (by simp [Vertex.close])
        (by simp [Vertex.close, Vertex.insert])).trans (c₄.trans
      (Vertex.Iso.of_eq (by simp [Vertex.graft, Vertex.close, m])
        (by simp [Vertex.graft, Vertex.close, Vertex.insert, m])))))
  show Contract G x _ (Vertex.cls _ ::ₘ R)
  rw [← key]
  exact Contract.join u m [] B _ hu hm R

/-- Parallel edges next to each other agree. -/
theorem agree_adjacent (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {u v : Vertex e} {A C : List X} {a : X} (hu : u.slots = ((A ++ [a]) ++ [x]) ++ [])
    (hv : v.slots = G.partner x :: G.partner a :: C) {R : State e}
    (hdec : S = u.cls ::ₘ v.cls ::ₘ R) (h : Contract G x S T) (h' : Contract G a S T') :
    Agree G T T' := by
  let v' := v.turn [G.partner x] (G.partner a :: C) (by simpa using hv)
  have hv' : v'.slots = G.partner a :: (C ++ [G.partner x]) := by simp [v', Vertex.turn]
  have hu' : u.slots = (A ++ [a]) ++ [x] := by simpa using hu
  let g := u.graft v (A ++ [a]) x (G.partner x) [] (G.partner a :: C) hu hv (G.flip x)
  let k := u.graft v' A a (G.partner a) [x] (C ++ [G.partner x]) hu' hv' (G.flip a)
  have hg : g.slots = A ++ a :: G.partner a :: C := by simp [g, Vertex.graft, Vertex.close]
  have hk : k.slots = (A ++ C) ++ G.partner x :: G.partner (G.partner x) :: [] := by
    simp [k, Vertex.graft, Vertex.close, G.partner_partner]
  have e₁ : T = g.cls ::ₘ R := h.unique (hdec ▸ Contract.join u v _ [] _ hu hv R) hS.nodup
  have e₂ : T' = k.cls ::ₘ R := by
    refine h'.unique ?_ hS.nodup
    rw [hdec, show v.cls = v'.cls from Quotient.sound (Vertex.rot_turn v _ _ _)]
    exact Contract.join u v' A _ _ hu' hv' R
  refine agree_of_meet ih hS hn h h' (x' := a) (z' := G.partner x)
    (e₁ ▸ Contract.close g A C hg R) ?_
  rw [e₂]
  have key : (g.close A a (G.partner a) C hg (G.flip a)).cls =
      (k.close (A ++ C) (G.partner x) (G.partner (G.partner x)) [] hk (G.flip _)).cls := by
    refine Vertex.Iso.cls_eq ?_
    have hyx : e x = (e (G.partner x)).flip := by rw [G.flip, TangleEnd.flip_flip]
    have c₁ := (Vertex.close_insert_turn u v (A ++ [a]) [] x (G.partner x) (G.partner a :: C)
      (by simp [hu]) hv (G.flip x) hu (by simp [Vertex.insert, hv])
      (by simp [Vertex.insert, Vertex.turn]) hyx).close (A := A) (x := a) (y := G.partner a)
      (B := C) (by simp [Vertex.close]) (by simp [Vertex.close]) (G.flip a)
    have c₂ := (Vertex.close_close (u.insert v' (A ++ [a]) [x] hu') A a (G.partner a) C
      (G.partner x) x [] (G.flip a) hyx (by simp [Vertex.insert, hv'])
      (by simp [Vertex.close]) (by simp [Vertex.insert, hv']) (by simp [Vertex.close])).symm
    exact (Vertex.Iso.of_eq (by simp [g, Vertex.graft, Vertex.close])
        (by simp [g, Vertex.graft, Vertex.close, Vertex.insert])).trans (c₁.trans
      ((Vertex.Iso.of_eq (by simp [Vertex.close])
        (by simp [Vertex.close, Vertex.insert, Vertex.turn, v'])).trans (c₂.trans
      (Vertex.Iso.of_eq (by simp [Vertex.close, k, Vertex.graft])
        (by simp [Vertex.graft, Vertex.close, Vertex.insert, k])))))
  show Contract G _ _ (Vertex.cls _ ::ₘ R)
  rw [key]
  exact Contract.close k (A ++ C) [] hk R

/-- In a list without repetitions, what comes after a slot once round. -/
theorem eq_cons_of_isRotated {l P Q E : List X} {a b : X} (h : l ~r a :: b :: E)
    (hl : l = P ++ a :: Q) (hn : l.Nodup) : Q ++ P = b :: E := by
  have hr : l ~r a :: (Q ++ P) := hl ▸ List.isRotated_append
  exact eq_of_isRotated_cons (hr.symm.trans h) rfl (hr.perm.nodup_iff.1 hn)

/-- Two pairs closed in one vertex agree. -/
theorem agree_close_close (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {v : Vertex e} {B E : List X} (hv : v.slots = [] ++ x :: G.partner x :: B)
    (hz : v.slots ~r z :: G.partner z :: E) {R : State e} (hdec : S = v.cls ::ₘ R) (hzx : z ≠ x)
    (hzy : z ≠ G.partner x) (h : Contract G x S T) (h' : Contract G z S T') : Agree G T T' := by
  have hvn := nodup_of_mem hS.nodup (show v.cls ∈ S by simp [hdec])
  have hzv : z ∈ B := by
    have := hz.perm.mem_iff.2 List.mem_cons_self
    simp [hv, hzx, hzy] at this
    exact this
  obtain ⟨B₁, Q, rfl⟩ := List.append_of_mem hzv
  have hnext := eq_cons_of_isRotated hz (P := x :: G.partner x :: B₁) (Q := Q)
    (by simpa using hv) hvn
  rcases Q with _ | ⟨q, B₂⟩
  · simp only [List.nil_append, List.cons.injEq] at hnext
    exact absurd (by rw [hnext.1, G.partner_partner]) hzy
  obtain rfl : q = G.partner z := by simpa using congrArg List.head? hnext
  have hv₂ : v.slots = ([] ++ x :: G.partner x :: B₁) ++ z :: G.partner z :: B₂ := by simpa using hv
  let g := v.close [] x (G.partner x) (B₁ ++ z :: G.partner z :: B₂) hv (G.flip x)
  let m := v.close ([] ++ x :: G.partner x :: B₁) z (G.partner z) B₂ hv₂ (G.flip z)
  have hg : g.slots = ([] ++ B₁) ++ z :: G.partner z :: B₂ := by simp [g, Vertex.close]
  have hm : m.slots = [] ++ x :: G.partner x :: (B₁ ++ B₂) := by simp [m, Vertex.close]
  have e₁ : T = g.cls ::ₘ R := h.unique (hdec ▸ Contract.close v [] _ hv R) hS.nodup
  have e₂ : T' = m.cls ::ₘ R := h'.unique (hdec ▸ Contract.close v _ B₂ hv₂ R) hS.nodup
  refine agree_of_meet ih hS hn h h' (x' := z) (z' := x) (e₁ ▸ Contract.close g _ B₂ hg R) ?_
  rw [e₂]
  have key : (g.close ([] ++ B₁) z (G.partner z) B₂ hg (G.flip z)).cls =
      (m.close [] x (G.partner x) (B₁ ++ B₂) hm (G.flip x)).cls :=
    (Vertex.close_close v [] x (G.partner x) B₁ z (G.partner z) B₂ (G.flip x) (G.flip z) hv hg
      hv₂ hm).cls_eq
  show Contract G _ _ (Vertex.cls _ ::ₘ R)
  rw [key]
  exact Contract.close m [] _ hm R

/-- A step at an edge between two vertices may be made from the other end. -/
theorem Contract.swap (h : Contract G x S T) (hn : (stateSlots S).Nodup) {u : Vertex e}
    (hu : u.cls ∈ S) (hx : x ∈ u.slots) (hy : G.partner x ∉ u.slots) :
    Contract G (G.partner x) S T := by
  cases h with
  | join u' v A B C hu' hv R => exact Contract.symm_join hu' hv
  | close v A B hv R =>
    have he := cls_eq_of_mem hn hu (Multiset.mem_cons_self _ _) hx (by simp [hv])
    exact absurd ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 (by simp [hv])) hy

theorem agree_of_eq (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    (h : Contract G x S T) (he : T = T') : Agree G T T' :=
  he ▸ ih T (hS.of_contract h) (lt_of_lt_of_le h.card_lt hn)

/-- The steps from the two ends of one edge agree. -/
theorem agree_partner (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    (h : Contract G x S T) (h' : Contract G (G.partner x) S T') : Agree G T T' := by
  refine agree_of_eq ih hS hn h ?_
  rcases h.exists_head with ⟨u, v, B, C, R, hu, hv, rfl, rfl⟩ | ⟨v, B, R, hv, rfl, rfl⟩
  · exact (Contract.symm_join hu hv).unique h' hS.nodup
  rcases h'.exists_head with ⟨u', v', B', C', R', hu', hv', e', -⟩ | ⟨v', B', R', hv', e', -⟩
  · have hS' := e' ▸ hS.nodup
    have hmu : u'.cls ∈ v.cls ::ₘ R := e' ▸ Multiset.mem_cons_self _ _
    have hmv : v'.cls ∈ v.cls ::ₘ R :=
      e' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hne := cls_ne_of_pair hS' (x := G.partner x) (by simp [hu'])
    have hv₀ : v.cls = v'.cls := cls_eq_of_mem hS.nodup (Multiset.mem_cons_self _ _) hmv
      (x := x) (by simp [hv]) (by simp [hv', G.partner_partner])
    exact absurd ((Vertex.Rot.isRotated (Quotient.exact hv₀)).perm.mem_iff.1 (by simp [hv])) hne
  · have hvn := nodup_of_mem hS.nodup (Multiset.mem_cons_self v.cls R)
    have hv'' : v'.cls = v.cls := cls_eq_of_mem hS.nodup (e' ▸ Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_self _ _) (x := x) (by simp [hv', G.partner_partner]) (by simp [hv])
    have hz : v.slots ~r G.partner x :: x :: B' := by
      have := (Vertex.Rot.isRotated (Quotient.exact hv'')).symm
      simpa [hv', G.partner_partner] using this
    have hnext := eq_cons_of_isRotated hz (P := [x]) (Q := B) (by simpa using hv) hvn
    rcases B with _ | ⟨b, B⟩
    swap
    · obtain rfl : b = x := by simpa using congrArg List.head? hnext
      simp [hv] at hvn
    have h₁ : v.slots = [x] ++ [G.partner x] := by simpa using hv
    have h₂ : (v.turn [x] [G.partner x] h₁).slots =
        [] ++ G.partner x :: G.partner (G.partner x) :: [] := by
      simp [Vertex.turn, G.partner_partner]
    have k := Contract.close (G := G) (x := G.partner x) (v.turn [x] [G.partner x] h₁) [] [] h₂ R
    rw [show (⟦v.turn [x] [G.partner x] h₁⟧ : Quotient (rotSetoid e)) = v.cls from
      (Quotient.sound (Vertex.rot_turn v _ _ h₁)).symm] at k
    rw [h'.unique k hS.nodup]
    refine congrArg (· ::ₘ R) (Vertex.Iso.cls_eq ?_)
    have hyx : e x = (e (G.partner x)).flip := by rw [G.flip, TangleEnd.flip_flip]
    exact (Vertex.close_two v x (G.partner x) (G.flip x) hyx hv h₁
      (by simp [Vertex.turn])).symm.trans
      (Vertex.Iso.of_eq (by simp [Vertex.close]) (by simp [Vertex.close, Vertex.turn]))

/-- Edges from one vertex to two others agree. -/
theorem agree_chain' (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {u v w : Vertex e} (hu : u.cls ∈ S) (hv : v.cls ∈ S) (hw : w.cls ∈ S)
    (huv : u.cls ≠ v.cls) (hvw : v.cls ≠ w.cls) (huw : u.cls ≠ w.cls) (hx : x ∈ u.slots)
    (hy : G.partner x ∈ v.slots) (hz : z ∈ v.slots) (hz' : G.partner z ∈ w.slots)
    (h : Contract G x S T) (h' : Contract G z S T') : Agree G T T' := by
  obtain ⟨u', B, eu, su⟩ := exists_head_of_mem hx
  obtain ⟨v', C, ev, sv⟩ := exists_head_of_mem hy
  obtain ⟨w', D, ew, sw⟩ := exists_head_of_mem hz'
  have hz₀ : z ∈ C := by
    have := (Vertex.Rot.isRotated (Quotient.exact ev)).perm.mem_iff.2 hz
    rw [sv] at this
    refine (List.mem_cons.1 this).resolve_left fun he => huw (cls_eq_of_mem hS.nodup hu hw hx ?_)
    rwa [he, G.partner_partner] at hz'
  obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem hz₀
  obtain ⟨S₁, rfl⟩ := Multiset.exists_cons_of_mem hu
  obtain ⟨R, rfl⟩ := exists_cons_cons ((Multiset.mem_cons.1 hv).resolve_left huv.symm)
    ((Multiset.mem_cons.1 hw).resolve_left huw.symm) hvw
  exact agree_chain ih hS hn (u := u') (v := v') (w := w') (B := B) (C₁ := C₁) (C₂ := C₂) (D := D)
    (by simpa using su) sv sw (R := R) (by rw [eu, ev, ew]) h h'

/-- An edge between two vertices and an edge closed in one of them agree. -/
theorem agree_join_loop' (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {u v : Vertex e} {E : List X} (hu : u.cls ∈ S) (hv : v.cls ∈ S) (huv : u.cls ≠ v.cls)
    (hx : x ∈ u.slots) (hy : G.partner x ∈ v.slots) (hz : v.slots ~r z :: G.partner z :: E)
    (h : Contract G x S T) (h' : Contract G z S T') : Agree G T T' := by
  obtain ⟨u', B, eu, su⟩ := exists_head_of_mem hx
  obtain ⟨v', C, ev, sv⟩ := exists_head_of_mem hy
  have hz₁ : v'.slots ~r z :: G.partner z :: E :=
    (Vertex.Rot.isRotated (Quotient.exact ev)).trans hz
  have hxv : x ∉ v.slots := fun hxv => huv (cls_eq_of_mem hS.nodup hu hv hx hxv)
  have hz₀ : z ∈ C := by
    have := hz₁.perm.mem_iff.2 List.mem_cons_self
    rw [sv] at this
    refine (List.mem_cons.1 this).resolve_left fun he => hxv (hz.perm.mem_iff.2 ?_)
    simp [he, G.partner_partner]
  obtain ⟨C₁, Q, rfl⟩ := List.append_of_mem hz₀
  have hnext := eq_cons_of_isRotated hz₁ (P := G.partner x :: C₁) (Q := Q) (by simp [sv])
    (nodup_of_mem hS.nodup (ev ▸ hv))
  rcases Q with _ | ⟨q, C₂⟩
  · obtain ⟨he, -⟩ : G.partner x = G.partner z ∧ C₁ = E := by simpa using hnext
    exact absurd (hz.perm.mem_iff.2 (by simp [G.partner.injective he])) hxv
  obtain rfl : q = G.partner z := by simpa using congrArg List.head? hnext
  obtain ⟨R, rfl⟩ := exists_cons_cons hu hv huv
  exact agree_join_loop ih hS hn (u := u') (v := v') (B := B) (C₁ := C₁) (C₂ := C₂)
    (by simpa using su) sv (R := R) (by rw [eu, ev]) h h'

/-- Parallel edges agree. -/
theorem agree_parallel (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n) :
    ∀ {x a : X} {T T' : State e} {u v : Vertex e} {B₁ B₂ C₁ C₂ : List X},
      u.slots = x :: (B₁ ++ a :: B₂) → v.slots = G.partner x :: (C₁ ++ G.partner a :: C₂) →
      u.cls ∈ S → v.cls ∈ S → u.cls ≠ v.cls →
      Contract G x S T → Contract G a S T' → Agree G T T' := by
  intro x a T T' u v B₁ B₂ C₁ C₂
  induction hk : B₂.length + C₁.length using Nat.strong_induction_on
    generalizing x a T T' u v B₁ B₂ C₁ C₂ with
  | _ k rec =>
  intro su sv hu hv huv h h'
  have hd : ∀ {y}, y ∈ u.slots → y ∉ v.slots :=
    fun hy hy' => huv (cls_eq_of_mem hS.nodup hu hv hy hy')
  obtain ⟨R, hR⟩ := exists_cons_cons hu hv huv
  by_cases hI : B₂ ++ C₁ = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hI
    obtain ⟨u', eu, su'⟩ := exists_cls_eq (v := u) (l := ((B₁ ++ [a]) ++ [x]) ++ [])
      (by rw [su]; simpa using List.isRotated_append (l := [x]) (l' := B₁ ++ [a]))
    exact agree_adjacent ih hS hn (u := u') (v := v) (A := B₁) (C := C₂) su'
      (by simpa using sv) (R := R) (by rw [eu, hR]) h h'
  have hxu : x ∈ u.slots := by simp [su]
  have hau : a ∈ u.slots := by simp [su]
  have hyv : G.partner x ∈ v.slots := by simp [sv]
  have hav : G.partner a ∈ v.slots := by simp [sv]
  by_cases hout : ∃ d ∈ B₂ ++ C₁, G.partner d ∉ u.slots ∧ G.partner d ∉ v.slots
  · obtain ⟨d, hdI, hdu, hdv⟩ := hout
    have hdS : d ∈ stateSlots S := by
      rcases List.mem_append.1 hdI with hd' | hd'
      · exact mem_stateSlots.2 ⟨u, hu, by simp [su, hd']⟩
      · exact mem_stateSlots.2 ⟨v, hv, by simp [sv, hd']⟩
    obtain ⟨w, hw, hdw⟩ := mem_stateSlots.1 (hS.closed d hdS)
    have huw : u.cls ≠ w.cls := fun he =>
      hdu ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 hdw)
    have hvw : v.cls ≠ w.cls := fun he =>
      hdv ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 hdw)
    rcases List.mem_append.1 hdI with hd' | hd'
    · have hd'' : d ∈ u.slots := by simp [su, hd']
      obtain ⟨Td, kd⟩ := exists_contract_join hu hw hd'' hdw huw
      have hx' := h.swap hS.nodup hu hxu fun hh => hd hh hyv
      have ha' := h'.swap hS.nodup hu hau fun hh => hd hh hav
      exact (agree_chain' ih hS hn hv hu hw huv.symm huw hvw hyv (by rwa [G.partner_partner]) hd''
          hdw hx' kd).trans
        (agree_chain' ih hS hn hv hu hw huv.symm huw hvw hav (by rwa [G.partner_partner]) hd''
          hdw ha' kd).symm (hS.of_contract kd)
    · have hd'' : d ∈ v.slots := by simp [sv, hd']
      obtain ⟨Td, kd⟩ := exists_contract_join hv hw hd'' hdw hvw
      exact (agree_chain' ih hS hn hu hv hw huv hvw huw hxu hyv hd'' hdw h kd).trans
        (agree_chain' ih hS hn hu hv hw huv hvw huw hau hav hd'' hdw h' kd).symm
        (hS.of_contract kd)
  push Not at hout
  let g := u.graft v [] x (G.partner x) (B₁ ++ a :: B₂) (C₁ ++ G.partner a :: C₂)
    (by simpa using su) sv (G.flip x)
  have hT : T = g.cls ::ₘ R := h.unique (hR ▸ Contract.join u v [] _ _ _ sv R) hS.nodup
  have hgood := hS.of_contract h
  have hgs : g.slots = (C₁ ++ G.partner a :: C₂) ++ (B₁ ++ a :: B₂) := by
    simp [g, Vertex.graft, Vertex.close]
  have hgr : g.slots ~r a :: (B₂ ++ C₁) ++ G.partner a :: (C₂ ++ B₁) := by
    rw [hgs]
    simpa using List.isRotated_append (l := C₁ ++ G.partner a :: (C₂ ++ B₁)) (l' := a :: B₂)
  have hnu := nodup_of_mem hS.nodup hu
  have hnv := nodup_of_mem hS.nodup hv
  rw [su] at hnu
  rw [sv] at hnv
  have hall : ∀ d ∈ B₂ ++ C₁, G.partner d ∈ g.slots := by
    intro d hdI
    have hne : G.partner d ≠ x ∧ G.partner d ≠ G.partner x := by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have hdx : d = G.partner x := by rw [← he, G.partner_partner]
        rcases List.mem_append.1 hdI with hd' | hd'
        · exact hd (show G.partner x ∈ u.slots by simp [su, ← hdx, hd']) hyv
        · simp [← hdx, hd'] at hnv
      · have hdx : d = x := G.partner.injective he
        rcases List.mem_append.1 hdI with hd' | hd'
        · simp [← hdx, hd'] at hnu
        · exact hd hxu (by simp [sv, ← hdx, hd'])
    rcases em (G.partner d ∈ u.slots) with hp | hp
    · rw [su] at hp
      rw [hgs]
      exact List.mem_append_right _ ((List.mem_cons.1 hp).resolve_left hne.1)
    · have hp' := hout d hdI hp
      rw [sv] at hp'
      rw [hgs]
      exact List.mem_append_left _ ((List.mem_cons.1 hp').resolve_left hne.2)
  obtain ⟨I₁, I₂, d, hI'⟩ := hgood.planar.exists_adjacent hgood.nodup
    (show ⟦g⟧ ∈ T by rw [hT]; exact Multiset.mem_cons_self _ _) hgr hI hall
  have loop : ∀ {E : List X}, u.slots ~r d :: G.partner d :: E ∨ v.slots ~r d :: G.partner d :: E →
      Agree G T T' := by
    intro E hE
    rcases hE with hE | hE
    · obtain ⟨u', eu, su'⟩ := exists_cls_eq hE
      obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem (eu ▸ hu : u'.cls ∈ S)
      have kd := hS' ▸ Contract.close (G := G) u' [] E (by simpa using su') S'
      have hx' := h.swap hS.nodup hu hxu fun hh => hd hh hyv
      have ha' := h'.swap hS.nodup hu hau fun hh => hd hh hav
      exact (agree_join_loop' ih hS hn hv hu huv.symm hyv (by rwa [G.partner_partner]) hE hx'
          kd).trans
        (agree_join_loop' ih hS hn hv hu huv.symm hav (by rwa [G.partner_partner]) hE ha'
          kd).symm (hS.of_contract kd)
    · obtain ⟨v', ev, sv'⟩ := exists_cls_eq hE
      obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem (ev ▸ hv : v'.cls ∈ S)
      have kd := hS' ▸ Contract.close (G := G) v' [] E (by simpa using sv') S'
      exact (agree_join_loop' ih hS hn hu hv huv hxu hyv hE h kd).trans
        (agree_join_loop' ih hS hn hu hv huv hau hav hE h' kd).symm (hS.of_contract kd)
  rcases List.append_eq_append_iff.1 hI' with ⟨as, rfl, rfl⟩ | ⟨bs, rfl, hbs⟩
  · exact loop (Or.inr (show v.slots ~r d :: G.partner d ::
        (I₂ ++ G.partner a :: C₂ ++ G.partner x :: as) by
      rw [sv]
      simpa using List.isRotated_append (l := G.partner x :: as)
        (l' := d :: G.partner d :: (I₂ ++ G.partner a :: C₂))))
  rcases bs with _ | ⟨b, _ | ⟨b', bs⟩⟩
  · obtain rfl : d :: G.partner d :: I₂ = C₁ := by simpa using hbs
    exact loop (Or.inr (show v.slots ~r d :: G.partner d ::
        (I₂ ++ G.partner a :: C₂ ++ [G.partner x]) by
      rw [sv]
      simpa using List.isRotated_append (l := [G.partner x])
        (l' := d :: G.partner d :: (I₂ ++ G.partner a :: C₂))))
  · obtain ⟨rfl, rfl⟩ : d = b ∧ G.partner d :: I₂ = C₁ := by simpa using hbs
    obtain ⟨u', eu, su'⟩ := exists_cls_eq (v := u) (l := (((B₁ ++ a :: I₁) ++ [d]) ++ [x]) ++ [])
      (by rw [su]; simpa using List.isRotated_append (l := [x]) (l' := B₁ ++ a :: (I₁ ++ [d])))
    obtain ⟨Td, kd⟩ := exists_contract_join (G := G) hu hv (x := d) (by simp [su]) (by simp [sv]) huv
    obtain ⟨u'', eu', su''⟩ := exists_cls_eq (v := u) (l := d :: ((x :: B₁) ++ a :: I₁))
      (by rw [su]; simpa using List.isRotated_append (l := x :: (B₁ ++ a :: I₁)) (l' := [d]))
    obtain ⟨v'', ev', sv''⟩ := exists_cls_eq (v := v)
      (l := G.partner d :: (I₂ ++ G.partner a :: (C₂ ++ [G.partner x])))
      (by
        rw [sv]
        simpa using List.isRotated_append (l := [G.partner x])
          (l' := G.partner d :: (I₂ ++ G.partner a :: C₂)))
    refine (agree_adjacent ih hS hn (u := u') (v := v) (A := B₁ ++ a :: I₁) su'
      (by simpa using sv) (R := R) (by rw [eu, hR]) h kd).trans ?_ (hS.of_contract kd)
    exact rec (I₁.length + I₂.length) (by simp [← hk]; omega) rfl su'' sv'' (eu' ▸ hu) (ev' ▸ hv)
      (by rw [eu', ev']; exact huv) kd h'
  · obtain ⟨rfl, rfl, rfl⟩ : d = b ∧ G.partner d = b' ∧ I₂ = bs ++ C₁ := by simpa using hbs
    exact loop (Or.inl (show u.slots ~r d :: G.partner d :: (bs ++ x :: (B₁ ++ a :: I₁)) by
      rw [su]
      simpa using List.isRotated_append (l := x :: (B₁ ++ a :: I₁))
        (l' := d :: G.partner d :: bs)))

/-- An edge between two vertices and any closed pair agree. -/
theorem agree_join_close (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    {u v w : Vertex e} {B C D : List X} (hu : u.slots = ([] ++ [x]) ++ B)
    (hv : v.slots = G.partner x :: C) (hw : w.slots = [] ++ z :: G.partner z :: D)
    (mu : u.cls ∈ S) (mv : v.cls ∈ S) (mw : w.cls ∈ S) (huv : u.cls ≠ v.cls)
    (h : Contract G x S T) (h' : Contract G z S T') : Agree G T T' := by
  have hxu : x ∈ u.slots := by simp [hu]
  have hyv : G.partner x ∈ v.slots := by simp [hv]
  have hxv : G.partner x ∉ u.slots := fun hh => huv (cls_eq_of_mem hS.nodup mu mv hh hyv)
  have hwz : w.slots ~r z :: G.partner z :: D := by rw [hw]; exact .refl _
  rcases eq_or_ne w.cls v.cls with he | hwv
  · exact agree_join_loop' ih hS hn mu mv huv hxu hyv
      ((Vertex.Rot.isRotated (Quotient.exact he)).symm.trans hwz) h h'
  rcases eq_or_ne w.cls u.cls with he | hwu
  · exact agree_join_loop' ih hS hn mv mu huv.symm hyv (by rwa [G.partner_partner])
      ((Vertex.Rot.isRotated (Quotient.exact he)).symm.trans hwz)
      (h.swap hS.nodup mu hxu hxv) h'
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem mw
  obtain ⟨R, rfl⟩ := exists_cons_cons ((Multiset.mem_cons.1 mu).resolve_left hwu.symm)
    ((Multiset.mem_cons.1 mv).resolve_left hwv.symm) huv
  refine agree_of_disjoint ih hn (R := R) hS ?_ h h'
    (Contract.join u v [] B C hu hv 0) (Contract.close w [] D hw 0)
  show _ = (u.cls ::ₘ v.cls ::ₘ 0) + (w.cls ::ₘ 0) + R
  simp [Multiset.cons_add, Multiset.cons_swap]

/-- Any two first steps agree. -/
theorem agree_steps (ih : AgreeBelow G n) (hS : IsGood G S) (hn : (stateSlots S).card ≤ n)
    (h : Contract G x S T) (h' : Contract G z S T') : Agree G T T' := by
  rcases eq_or_ne z x with rfl | hzx
  · exact agree_of_eq ih hS hn h (h.unique h' hS.nodup)
  rcases eq_or_ne z (G.partner x) with rfl | hzy
  · exact agree_partner ih hS hn h h'
  rcases h.exists_head with ⟨u, v, B, C, R, hu, hv, eS, -⟩ | ⟨v, B, R, hv, eS, -⟩ <;>
    rcases h'.exists_head with ⟨u', v', B', C', R', hu', hv', eS', -⟩ | ⟨v', B', R', hv', eS', -⟩
  · have hxu : x ∈ u.slots := by simp [hu]
    have hyv : G.partner x ∈ v.slots := by simp [hv]
    have hzu : z ∈ u'.slots := by simp [hu']
    have hzv : G.partner z ∈ v'.slots := by simp [hv']
    have mu : u.cls ∈ S := by simp [eS]
    have mv : v.cls ∈ S := by simp [eS]
    have mu' : u'.cls ∈ S := by simp [eS']
    have mv' : v'.cls ∈ S := by simp [eS']
    have hxv : G.partner x ∉ u.slots := fun hh => cls_ne_of_pair (eS ▸ hS.nodup) hh hyv
    have hzv' : G.partner z ∉ u'.slots := fun hh => cls_ne_of_pair (eS' ▸ hS.nodup) hh hzv
    have huv : u.cls ≠ v.cls := fun he =>
      hxv ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 hyv)
    have huv' : u'.cls ≠ v'.cls := fun he =>
      hzv' ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 hzv)
    have hx' := h.swap hS.nodup mu hxu hxv
    have hz' := h'.swap hS.nodup mu' hzu hzv'
    have par : ∀ {a : X} {T'' : State e}, a ∈ u.slots → G.partner a ∈ v.slots → a ≠ x →
        Contract G a S T'' → Agree G T T'' := by
      intro a T'' ha hpa hne ka
      have hpne : G.partner a ≠ G.partner x := fun he => hne (G.partner.injective he)
      simp [hu, hne] at ha
      simp [hv, hpne] at hpa
      obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem ha
      obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem hpa
      exact agree_parallel ih hS hn (by simpa using hu) hv mu mv huv h ka
    have mem : ∀ {p q : Vertex e} {y : X}, p.cls = q.cls → y ∈ p.slots → y ∈ q.slots :=
      fun he hy => (Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.1 hy
    rcases eq_or_ne u'.cls v.cls with he₁ | h₁
    · rcases eq_or_ne v'.cls u.cls with he₂ | h₂
      · refine par (mem he₂ hzv) (by rw [G.partner_partner]; exact mem he₁ hzu)
          (fun he => hzy ?_) hz'
        rw [← he, G.partner_partner]
      · exact agree_chain' ih hS hn mu mv mv' huv (he₁ ▸ huv') h₂.symm hxu hyv (mem he₁ hzu) hzv
          h h'
    rcases eq_or_ne u'.cls u.cls with he₂ | h₂
    · rcases eq_or_ne v'.cls v.cls with he₃ | h₃
      · exact par (mem he₂ hzu) (mem he₃ hzv) hzx h'
      · exact agree_chain' ih hS hn mv mu mv' huv.symm (he₂ ▸ huv') h₃.symm hyv
          (by rwa [G.partner_partner]) (mem he₂ hzu) hzv hx' h'
    rcases eq_or_ne v'.cls v.cls with he₃ | h₃
    · exact agree_chain' ih hS hn mu mv mu' huv h₁.symm h₂.symm hxu hyv (mem he₃ hzv)
        (by rwa [G.partner_partner]) h hz'
    rcases eq_or_ne v'.cls u.cls with he₄ | h₄
    · exact agree_chain' ih hS hn mv mu mu' huv.symm h₂.symm h₁.symm hyv
        (by rwa [G.partner_partner]) (mem he₄ hzv) (by rwa [G.partner_partner]) hx' hz'
    obtain ⟨S₁, rfl⟩ := Multiset.exists_cons_of_mem mu
    obtain ⟨S₂, rfl⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.1 mv).resolve_left huv.symm)
    obtain ⟨R'', rfl⟩ := exists_cons_cons
      ((Multiset.mem_cons.1 ((Multiset.mem_cons.1 mu').resolve_left h₂)).resolve_left h₁)
      ((Multiset.mem_cons.1 ((Multiset.mem_cons.1 mv').resolve_left h₄)).resolve_left h₃) huv'
    refine agree_of_disjoint ih hn (R := R'') hS ?_ h h'
      (Contract.join u v [] B C hu hv 0) (Contract.join u' v' [] B' C' hu' hv' 0)
    show _ = (u.cls ::ₘ v.cls ::ₘ 0) + (u'.cls ::ₘ v'.cls ::ₘ 0) + R''
    simp only [Multiset.cons_add, zero_add]
  · refine agree_join_close ih hS hn hu hv hv' (by simp [eS]) (by simp [eS]) (by simp [eS']) ?_
      h h'
    intro he
    exact cls_ne_of_pair (eS ▸ hS.nodup) (x := x) (by simp [hu])
      ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.1 (by simp [hu]))
  · refine (agree_join_close ih hS hn hu' hv' hv (by simp [eS']) (by simp [eS']) (by simp [eS]) ?_
      h' h).symm
    intro he
    exact cls_ne_of_pair (eS' ▸ hS.nodup) (x := z) (by simp [hu'])
      ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.1 (by simp [hu']))
  · have mv' : v'.cls ∈ S := by simp [eS']
    have hz : v'.slots ~r z :: G.partner z :: B' := by rw [hv']; exact .refl _
    rcases eq_or_ne v'.cls v.cls with he | hne
    · exact agree_close_close ih hS hn hv
        ((Vertex.Rot.isRotated (Quotient.exact he)).symm.trans hz) eS hzx hzy h h'
    rw [eS] at mv'
    obtain ⟨R'', rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 mv').resolve_left hne)
    refine agree_of_disjoint ih hn (R := R'') hS ?_ h h'
      (Contract.close v [] B hv 0) (Contract.close v' [] B' hv' 0)
    show _ = (v.cls ::ₘ 0) + (v'.cls ::ₘ 0) + R''
    simp [eS, Multiset.cons_add]

/-- The value of a good state is unique up to plane isotopy and Turaev moves. -/
theorem Value.unique {w w' : Word κ} (hS : IsGood G S) (h : Value G S w) (h' : Value G S w') :
    PlainIsotopic [] [] w w' := by
  suffices ∀ n, AgreeBelow G n from this _ S hS (Nat.lt_succ_self _) w w' h h'
  intro n
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro S hS hlt w w' hw hw'
    by_cases h0 : stateSlots S = 0
    · exact agree_of_slots_eq_zero h0 w w' hw hw'
    obtain ⟨x, T, hx, hwT⟩ := hw.exists_of_slots h0
    obtain ⟨z, T', hz, hwT'⟩ := hw'.exists_of_slots h0
    exact agree_steps ih hS (Nat.le_of_lt_succ hlt) hx hz w w' hwT hwT'

end Canon.CodeValue
