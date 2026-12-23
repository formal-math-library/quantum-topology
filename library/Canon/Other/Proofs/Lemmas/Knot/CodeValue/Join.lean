import Canon.Other.Proofs.Lemmas.Knot.CodeValue.State

/-!
# Joins of classes of vertices

A class has one representative with a given first slot, a join may be turned to begin at the joined
slot, joining at a slot is joining at its partner with the roles exchanged, and vertices without
slots may be put side by side in any order.
-/

namespace Canon.CodeValue

open SlicedTangle

variable {κ X : Type} {e : X → End κ}

namespace Vertex

/-- A representative is fixed, up to isotopy, by its first slot. -/
theorem Rot.iso_cons {u v : Vertex e} (h : u.Rot v) (hn : u.slots.Nodup) {x : X} {l l' : List X}
    (hu : u.slots = x :: l) (hv : v.slots = x :: l') : l = l' ∧ u.Iso v := by
  have e₀ : l = l' := by
    obtain ⟨A, B, hs, i⟩ := h
    have hv' : B ++ A = x :: l' := i.1.trans hv
    rw [hu] at hs hn
    rcases A with _ | ⟨a, A⟩
    · simpa using hs.trans ((List.append_nil B).symm.trans hv')
    rcases B with _ | ⟨b, B⟩
    · simpa using hs.trans ((List.append_nil (a :: A)).trans hv')
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hs
    obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hv'
    exact absurd (List.mem_append_right A List.mem_cons_self) (List.nodup_cons.1 hn).1
  exact ⟨e₀, h.iso hn (by rw [hu, hv, e₀])⟩

variable {u v u' v' : Vertex e} {A B A' B' C C' : List X} {x y : X}

/-- A join turned so that its first factor begins with the joined slot. -/
theorem graft_rot_first (hu : u.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C)
    (hxy : e y = (e x).flip) :
    (u.graft v A x y B C hu hv hxy).Rot
      ((u.turn A (x :: B) (by simp [hu])).graft v [] x y (B ++ A) C (by simp [turn]) hv hxy) := by
  refine ⟨A, C ++ B, by simp [graft, close], ?_⟩
  have h₁ := turn_close_list (u.insert v (A ++ [x]) B hu) A [] x y (C ++ B) hxy
    (by simp [insert, hv]) (by simp [close]) (by simp [insert, hv]) (by simp [turn])
  have h₂ := turn_insert_list u v A [x] B (by simp [hu]) hu (by simp [insert])
    (by simp [turn])
  refine ((Iso.of_eq (by simp [graft, turn, close]) (by simp [graft, turn, close])).trans h₁).trans
    (Iso.trans ?_ ((h₂.close (A := []) (x := x) (y := y) (B := C ++ (B ++ A))
      (by simp [turn, hv]) (by simp [insert, hv]) hxy).trans
      (Iso.of_eq (by simp [graft, close, turn]) (by simp [graft, close, turn, insert]))))
  exact Iso.of_eq (by simp [close]) (by simp [close, turn, insert, hv])

/-- Joining at the partner, with the roles exchanged, gives the same class. -/
theorem graft_comm (hu : u.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C)
    (hxy : e y = (e x).flip) (hyx : e x = (e y).flip) :
    (u.graft v A x y B C hu hv hxy).Rot
      ((v.turn [y] C hv).graft (u.turn A (x :: B) (by simp [hu])) C y x [] (B ++ A)
        (by simp [turn]) (by simp [turn]) hyx) := by
  have hu₁ : u.slots = A ++ x :: B := by simpa using hu
  have h₁ := close_insert_turn u v A B x y C hu₁ hv hxy hu (by simp [insert, hv])
    (by simp [insert, turn]) hyx
  refine (Rot.of_iso ((Iso.of_eq (by simp [graft]) (by simp [graft])).trans h₁)).trans
    ⟨A, C ++ B, by simp [close], ?_⟩
  have h₂ := turn_close_list (u.insert (v.turn [y] C hv) A (x :: B) hu₁) A C y x B hyx
    (by simp [insert, turn]) (by simp [close]) (by simp [insert, turn]) (by simp [turn])
  have h₃ := turn_insert_list u (v.turn [y] C hv) A [] (x :: B) (by simp [hu]) (by simpa using hu₁)
    (by simp [insert]) (by simp [turn])
  have h₄ := insert_front (u.turn A (x :: B) hu₁) (v.turn [y] C hv) (by simp) (by simp)
  refine ((Iso.of_eq (by simp [turn, close]) (by simp [turn, close])).trans h₂).trans ?_
  refine Iso.trans ?_ ((((h₃.trans (Iso.trans (Iso.of_eq (by simp [insert, turn])
    (by simp [insert, turn])) h₄))).close (A := C) (x := y) (y := x) (B := B ++ A)
    (by simp [insert, turn]) (by simp [insert, turn]) hyx).trans
    (Iso.of_eq (by simp [graft, close]) (by simp [graft, close, insert, turn])))
  exact Iso.of_eq (by simp [close]) (by simp [close, turn, insert])

end Vertex

theorem plainIsotopic_append_comm {w w' : Word κ} (h : IsPath [] w []) (h' : IsPath [] w' []) :
    PlainIsotopic [] [] (w ++ w') (w' ++ w) := by
  have := (wordIsotopic_comm h h' []).plain
  simpa [Slice.whisker, Function.comp_def] using this

theorem isPath_flatMap_word {l : List (Vertex e)} (h : ∀ v ∈ l, v.slots = []) :
    IsPath [] (l.flatMap Vertex.word) [] := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simpa using IsPath.append (t := []) (by simpa [h v List.mem_cons_self] using v.isPath)
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- Lists of vertices without slots and with the same classes have isotopic words. -/
theorem plainIsotopic_flatMap_word {l l' : List (Vertex e)} (h : ∀ v ∈ l, v.slots = [])
    (h' : ∀ v ∈ l', v.slots = [])
    (he : (↑(l.map fun v => (⟦v⟧ : Quotient (rotSetoid e))) : State e) =
      ↑(l'.map fun v => (⟦v⟧ : Quotient (rotSetoid e)))) :
    PlainIsotopic [] [] (l.flatMap Vertex.word) (l'.flatMap Vertex.word) := by
  induction l generalizing l' with
  | nil =>
    obtain rfl : l' = [] := by simpa using (Multiset.coe_eq_coe.1 he).symm
    exact .refl rfl
  | cons v l ih =>
    have hv : (⟦v⟧ : Quotient (rotSetoid e)) ∈ l'.map fun v => (⟦v⟧ : Quotient (rotSetoid e)) :=
      (Multiset.coe_eq_coe.1 he).subset List.mem_cons_self
    obtain ⟨v', hm, hvv⟩ := List.mem_map.1 hv
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
    simp only [List.mem_append, List.mem_cons] at h'
    have n₁ : ∀ w ∈ l₁, w.slots = [] := fun w hw => h' w (Or.inl hw)
    have n₂ : ∀ w ∈ l₂, w.slots = [] := fun w hw => h' w (Or.inr (Or.inr hw))
    have nv : v.slots = [] := h v List.mem_cons_self
    have nv' : v'.slots = [] := h' v' (Or.inr (Or.inl rfl))
    have hi : PlainIsotopic [] [] v.word v'.word :=
      ((Quotient.exact hvv.symm : v.Rot v').iso (by simp [nv]) (nv.trans nv'.symm)).2.cast rfl
        (by simp [nv])
    have ht := ih (l' := l₁ ++ l₂) (fun w hw => h w (List.mem_cons_of_mem _ hw))
      (fun w hw => (List.mem_append.1 hw).elim (n₁ w) (n₂ w)) <| by
      refine (Multiset.cons_inj_right (⟦v⟧ : Quotient (rotSetoid e))).1 ?_
      simp only [Multiset.cons_coe, List.map_append, List.map_cons] at he ⊢
      rw [he, ← hvv]
      exact Multiset.coe_eq_coe.2 List.perm_middle
    have p' : IsPath [] v'.word [] := by simpa [nv'] using v'.isPath
    have := (hi.append ht).trans (by
      simpa using (plainIsotopic_append_comm p' (isPath_flatMap_word n₁)).append
        (PlainIsotopic.refl (isPath_flatMap_word n₂)))
    simpa using this

end Canon.CodeValue
