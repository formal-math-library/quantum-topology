import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Join
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# One contraction

In a state without repeated slots the contraction of an edge has only one result, and an edge
between two vertices may be contracted from either of its ends.
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ}

/-- A vertex as a class. -/
abbrev Vertex.cls (v : Vertex e) : Quotient (rotSetoid e) := ⟦v⟧

@[simp]
theorem mem_classSlots {v : Vertex e} {x : X} : x ∈ classSlots v.cls ↔ x ∈ v.slots := Iff.rfl

@[simp]
theorem stateSlots_cons (v : Vertex e) (S : State e) :
    stateSlots (v.cls ::ₘ S) = ↑v.slots + stateSlots S :=
  Multiset.cons_bind _ _ _

theorem Vertex.Iso.cls_eq {u v : Vertex e} (h : u.Iso v) : u.cls = v.cls :=
  Quotient.sound (Vertex.Rot.of_iso h)

theorem nodup_of_mem {S : State e} (hn : (stateSlots S).Nodup) {v : Vertex e} (hv : v.cls ∈ S) :
    v.slots.Nodup :=
  Multiset.coe_nodup.1 ((Multiset.nodup_bind.1 hn).1 _ hv)

theorem mem_stateSlots {S : State e} {x : X} :
    x ∈ stateSlots S ↔ ∃ v : Vertex e, v.cls ∈ S ∧ x ∈ v.slots := by
  simp only [stateSlots, Multiset.mem_bind]
  exact ⟨fun ⟨q, hq, hx⟩ => by
      induction q using Quotient.inductionOn with
      | h v => exact ⟨v, hq, hx⟩,
    fun ⟨v, hv, hx⟩ => ⟨v.cls, hv, hx⟩⟩

/-- In a state without repeated slots a slot lies on one vertex only. -/
theorem cls_eq_of_mem {S : State e} (hn : (stateSlots S).Nodup) {u v : Vertex e} (hu : u.cls ∈ S)
    (hv : v.cls ∈ S) {x : X} (hxu : x ∈ u.slots) (hxv : x ∈ v.slots) : u.cls = v.cls := by
  by_contra hne
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hu
  have hmem : v.cls ∈ S' := (Multiset.mem_cons.1 hv).resolve_left (Ne.symm hne)
  rw [stateSlots_cons, Multiset.nodup_add] at hn
  exact Multiset.disjoint_left.1 hn.2.2 (Multiset.mem_coe.2 hxu) (mem_stateSlots.2 ⟨v, hmem, hxv⟩)

theorem cls_ne_of_pair {S : State e} {u v : Vertex e}
    (hn : (stateSlots (u.cls ::ₘ v.cls ::ₘ S)).Nodup) {x : X} (hx : x ∈ u.slots) :
    x ∉ v.slots := by
  intro hv
  rw [stateSlots_cons, stateSlots_cons, Multiset.nodup_add] at hn
  exact Multiset.disjoint_left.1 hn.2.2 (Multiset.mem_coe.2 hx)
    (Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 hv)))

/-- Some representative has the slots of the class in any turned order. -/
theorem exists_cls_eq {v : Vertex e} {l : List X} (h : v.slots ~r l) :
    ∃ v' : Vertex e, v'.cls = v.cls ∧ v'.slots = l := by
  obtain ⟨k, hk⟩ := h
  rw [List.rotate_eq_drop_append_take_mod] at hk
  exact ⟨v.turn _ _ (List.take_append_drop (k % v.slots.length) v.slots).symm,
    (Quotient.sound (Vertex.rot_turn v _ _ _)).symm, by simpa [Vertex.turn] using hk⟩

/-- A list without repetitions has only one turn with a given first member. -/
theorem eq_of_isRotated_cons {l : List X} {x : X} {B B' : List X} (h : l ~r (x :: B'))
    (hl : l = x :: B) (hn : l.Nodup) : B = B' := by
  obtain ⟨k, hk⟩ := h
  rw [List.rotate_eq_drop_append_take_mod] at hk
  have hl' := (List.take_append_drop (k % l.length) l).symm
  generalize l.take (k % l.length) = P, l.drop (k % l.length) = Q at hk hl'
  subst hl'
  rcases P with _ | ⟨p, P⟩
  · simp_all
  rcases Q with _ | ⟨q, Q⟩
  · simp_all
  · exfalso
    simp only [List.cons_append, List.cons.injEq] at hk hl
    obtain ⟨rfl, -⟩ := hk
    obtain ⟨rfl, -⟩ := hl
    simp at hn

/-- Two representatives of a class that begin with the same slot are isotopic. -/
theorem iso_of_head {u v : Vertex e} (h : u.cls = v.cls) {x : X} {B B' : List X}
    (hu : u.slots = x :: B) (hv : v.slots = x :: B') (hn : u.slots.Nodup) : u.Iso v :=
  ((Quotient.exact h : u.Rot v).iso_cons hn hu hv).2

/-- The slots before `x` in a graft may be turned round to the end. -/
theorem cls_graft_eq (u v : Vertex e) (A : List X) (x y : X) (B C : List X)
    (hu : u.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C) (hxy : e y = (e x).flip)
    (hu₀ : u.slots = A ++ x :: B) :
    (u.graft v A x y B C hu hv hxy).cls =
      ((u.turn A (x :: B) hu₀).graft v [] x y (B ++ A) C (by simp [Vertex.turn]) hv hxy).cls :=
  Quotient.sound (Vertex.graft_rot_first hu hv hxy)

/-- The slots before a closed pair may be turned round to the end. -/
theorem cls_close_eq (v : Vertex e) (A : List X) (x y : X) (B : List X)
    (hv : v.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip) :
    (v.close A x y B hv hxy).cls =
      ((v.turn A (x :: y :: B) hv).close [] x y (B ++ A) rfl hxy).cls := by
  refine (Quotient.sound (Vertex.rot_turn _ A B (by simp [Vertex.close]))).trans
    (Vertex.Iso.cls_eq ?_)
  have h₁ := Vertex.turn_close_list v A [] x y B hxy (by simpa using hv) (by simp [Vertex.close])
    (by simpa using hv) (by simp [Vertex.turn])
  exact (Vertex.Iso.of_eq (by simp [Vertex.turn, Vertex.close])
      (by simp [Vertex.turn, Vertex.close])).trans
    (h₁.trans (Vertex.Iso.of_eq (by simp [Vertex.turn, Vertex.close])
      (by simp [Vertex.turn, Vertex.close])))

theorem Vertex.Iso.graft {u u' v v' : Vertex e} (i : u.Iso u') (j : v.Iso v') {A : List X}
    {x y : X} {B C : List X} (hu : u.slots = (A ++ [x]) ++ B) (hu' : u'.slots = (A ++ [x]) ++ B)
    (hv : v.slots = y :: C) (hv' : v'.slots = y :: C) (hxy : e y = (e x).flip) :
    (u.graft v A x y B C hu hv hxy).Iso (u'.graft v' A x y B C hu' hv' hxy) :=
  (i.insert j hu hu').close _ _ hxy

variable {G : Edges e} {x : X} {S T T' : State e}

/-- The contraction of an edge has only one result. -/
theorem Contract.unique (h : Contract G x S T) (h' : Contract G x S T')
    (hn : (stateSlots S).Nodup) : T = T' := by
  cases h with
  | join u v A B C hu hv R =>
    generalize hS : u.cls ::ₘ v.cls ::ₘ R = S₀ at h' hn
    have hxu : x ∈ u.slots := by simp [hu]
    have hyv : G.partner x ∈ v.slots := by simp [hv]
    cases h' with
    | join u' v' A' B' C' hu' hv' R' =>
      have hn₁ : (stateSlots (u.cls ::ₘ v.cls ::ₘ R)).Nodup := hS.symm ▸ hn
      have hueq : u.cls = u'.cls := cls_eq_of_mem hn
        (hS ▸ Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hxu (by simp [hu'])
      have hveq : v.cls = v'.cls := cls_eq_of_mem hn
        (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hyv (by simp [hv'])
      rw [hueq, hveq, Multiset.cons_inj_right, Multiset.cons_inj_right] at hS
      subst hS
      congr 1
      have hu₀ : u.slots = A ++ x :: B := by simpa using hu
      have hu₀' : u'.slots = A' ++ x :: B' := by simpa using hu'
      refine (cls_graft_eq u v A x _ B C hu hv _ hu₀).trans
        (Eq.trans ?_ (cls_graft_eq u' v' A' x _ B' C' hu' hv' _ hu₀').symm)
      have hnu : u.slots.Nodup := nodup_of_mem hn₁ (Multiset.mem_cons_self _ _)
      have i : (u.turn A (x :: B) hu₀).Iso (u'.turn A' (x :: B') hu₀') := by
        refine iso_of_head (x := x) ?_ (B := B ++ A) (B' := B' ++ A') (by simp [Vertex.turn])
          (by simp [Vertex.turn]) ((Vertex.rot_turn u A _ hu₀).isRotated.perm.nodup_iff.1 hnu)
        exact ((Quotient.sound (Vertex.rot_turn u A _ hu₀)).symm.trans hueq).trans
          (Quotient.sound (Vertex.rot_turn u' A' _ hu₀'))
      have j : v.Iso v' := iso_of_head hveq hv hv'
        (nodup_of_mem hn₁ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      obtain rfl : C = C' := by simpa [hv, hv'] using j.1
      have hBA : B ++ A = B' ++ A' := by simpa [Vertex.turn] using i.1
      exact ((i.graft j (B := B ++ A) (by simp [Vertex.turn]) (by simp [Vertex.turn, hBA]) hv hv'
        _).trans (Vertex.Iso.of_eq (by simp [Vertex.graft, Vertex.close, hBA])
          (by simp [Vertex.graft, Vertex.close, Vertex.insert, hBA]))).cls_eq
    | close w A' B' hw R' =>
      exfalso
      have h₁ := cls_eq_of_mem hn (hS ▸ Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
        hxu (show x ∈ w.slots by simp [hw])
      refine cls_ne_of_pair (hS.symm ▸ hn) ?_ hyv
      exact ((Quotient.exact h₁ : u.Rot w).isRotated.perm.mem_iff).2 (by simp [hw])
  | close v A B hv R =>
    generalize hS : v.cls ::ₘ R = S₀ at h' hn
    cases h' with
    | join u' v' A' B' C' hu' hv' R' =>
      exfalso
      have h₁ := cls_eq_of_mem hn (Multiset.mem_cons_self _ _) (hS ▸ Multiset.mem_cons_self _ _)
        (show x ∈ u'.slots by simp [hu']) (show x ∈ v.slots by simp [hv])
      exact cls_ne_of_pair hn (((Quotient.exact h₁ : u'.Rot v).isRotated.perm.mem_iff
        (a := G.partner x)).2 (by simp [hv])) (by simp [hv'])
    | close v' A' B' hv' R' =>
      have heq : v.cls = v'.cls := cls_eq_of_mem hn (hS ▸ Multiset.mem_cons_self _ _)
        (Multiset.mem_cons_self _ _) (show x ∈ v.slots by simp [hv])
        (show x ∈ v'.slots by simp [hv'])
      rw [heq, Multiset.cons_inj_right] at hS
      subst hS
      congr 1
      refine (cls_close_eq v A x _ B hv _).trans (Eq.trans ?_ (cls_close_eq v' A' x _ B' hv' _).symm)
      have hnv : v.slots.Nodup := nodup_of_mem hn (by simp [heq])
      have i : (v.turn A _ hv).Iso (v'.turn A' _ hv') := by
        refine iso_of_head ?_ rfl rfl ((Vertex.rot_turn v A _ hv).isRotated.perm.nodup_iff.1 hnv)
        exact ((Quotient.sound (Vertex.rot_turn v A _ hv)).symm.trans heq).trans
          (Quotient.sound (Vertex.rot_turn v' A' _ hv'))
      have hBA : B ++ A = B' ++ A' := by simpa [Vertex.turn] using i.1
      exact ((i.close (A := []) (B := B ++ A) rfl (by simp [Vertex.turn, hBA]) _).trans
        (Vertex.Iso.of_eq (by simp [Vertex.close, hBA]) (by simp [Vertex.close, hBA]))).cls_eq

/-- A join may be made from the other end of its edge. -/
theorem Contract.symm_join {u v : Vertex e} {A B C : List X} {R : State e}
    (hu : u.slots = (A ++ [x]) ++ B) (hv : v.slots = G.partner x :: C) :
    Contract G (G.partner x) (u.cls ::ₘ v.cls ::ₘ R)
      ((u.graft v A x (G.partner x) B C hu hv (G.flip x)).cls ::ₘ R) := by
  have hu₀ : u.slots = A ++ x :: B := by simpa using hu
  have hv₀ : v.slots = [G.partner x] ++ C := hv
  let u₁ := u.turn A (x :: B) hu₀
  let v₁ := v.turn [G.partner x] C hv₀
  have hu₁ : u₁.slots = G.partner (G.partner x) :: (B ++ A) := by
    simp [u₁, Vertex.turn, G.partner_partner]
  have hv₁ : v₁.slots = (C ++ [G.partner x]) ++ [] := by simp [v₁, Vertex.turn]
  have h := Contract.join (G := G) (x := G.partner x) v₁ u₁ C [] (B ++ A) hv₁ hu₁ R
  have e₁ : u₁.cls = u.cls := (Quotient.sound (Vertex.rot_turn u A _ hu₀)).symm
  have e₂ : v₁.cls = v.cls := (Quotient.sound (Vertex.rot_turn v _ _ hv₀)).symm
  have e₃ : (u.graft v A x (G.partner x) B C hu hv (G.flip x)).cls =
      (v₁.graft u₁ C (G.partner x) (G.partner (G.partner x)) [] (B ++ A) hv₁ hu₁ (G.flip _)).cls :=
    (Quotient.sound (Vertex.graft_comm hu hv (G.flip x) (by rw [G.flip, TangleEnd.flip_flip]))).trans
      (by congr 2; simp [G.partner_partner])
  rw [e₃, ← e₁, ← e₂, Multiset.cons_swap]
  exact h

end Canon.CodeValue
