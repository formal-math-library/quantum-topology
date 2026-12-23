import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Confluence
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Step
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding

/-!
# Splitting a vertex

A vertex that is two diagrams side by side may be taken as two vertices: every value of the state
that has it is a value of the split state, up to isotopy.
-/

namespace Canon.CodeValue

open SlicedTangle

variable {κ X : Type} {e : X → End κ}

namespace Vertex

/-- Two vertices side by side. -/
def beside (P Q : Vertex e) : Vertex e := P.insert Q P.slots [] (List.append_nil _).symm

theorem slots_beside (P Q : Vertex e) : (P.beside Q).slots = P.slots ++ Q.slots := by
  simp [beside, insert]

theorem cls_beside_comm (P Q : Vertex e) : (P.beside Q).cls = (Q.beside P).cls := by
  have h₁ := turn_insert_list P Q P.slots [] [] (by simp) (by simp) (by simp [insert])
    (by simp [turn])
  have h₂ := ((turn_all P (List.append_nil _).symm).insert (Iso.refl Q) (A := [])
    (B := [] ++ P.slots) rfl rfl).trans
      (insert_front P Q rfl (List.append_nil _).symm)
  refine (Quotient.sound (rot_turn (P.beside Q) P.slots Q.slots (slots_beside P Q))).trans
    (Iso.cls_eq ?_)
  exact (Iso.of_eq (by simp [beside, insert, turn]) (by simp [beside, insert, turn])).trans
    (h₁.trans ((Iso.of_eq (by simp [insert, turn]) (by simp [insert, turn])).trans
      (h₂.trans (Iso.of_eq rfl rfl))))

/-- A vertex without slots may be moved to the last gap. -/
theorem insert_slide (u P : Vertex e) (A B : List X) (hu : u.slots = A ++ B) (hP : P.slots = []) :
    (u.insert P A B hu).Iso (u.insert P (A ++ B) [] (by simp [hu])) := by
  refine ⟨by simp [insert, hP], ?_⟩
  have hp : IsPath [] P.word [] := by simpa [hP] using P.isPath
  have h := ((wordIsotopic_braidWord_natural_right true (B.map e) hp).symm.whisker
    (A.map e) []).plain
  have := (PlainIsotopic.refl u.isPath).append (h.cast (s' := u.slots.map e)
    (t' := (A ++ (P.slots ++ B)).map e) (by simp [hu]) (by simp [hP]))
  simpa [insert, Function.comp_def, Slice.whisker] using this

/-- Beside a vertex without slots the other one may be turned. -/
theorem cls_beside_turn (P Q : Vertex e) (A B : List X) (hQ : Q.slots = A ++ B)
    (hP : P.slots = []) : (P.beside (Q.turn A B hQ)).cls = (P.beside Q).cls := by
  rw [cls_beside_comm P, cls_beside_comm P Q]
  have h₁ := turn_insert_list Q P A B [] (by simp [hQ]) (by simp [hQ])
    (by simp [insert]) (by simp [turn])
  have h₂ := insert_slide (Q.turn A B hQ) P B A rfl hP
  refine ((Quotient.sound (rot_turn (Q.beside P) A B (by simp [slots_beside, hP, hQ]))).trans
    (Iso.cls_eq ?_)).symm
  exact (Iso.of_eq (by simp [beside, insert, turn, hQ, hP])
    (by simp [beside, insert, turn, hQ, hP])).trans (h₁.trans
      ((Iso.of_eq (by simp [insert, turn]) (by simp [insert, turn])).trans (h₂.trans
        (Iso.of_eq (by simp [beside, insert, turn]) (by simp [beside, insert, turn])))))

end Vertex

variable {G : Edges e}

theorem Value.isPath {S : State e} {w : Word κ} (h : Value G S w) : IsPath [] w [] := by
  induction h with
  | done l hl => exact isPath_flatMap_word hl
  | step _ _ _ ih => exact ih

theorem exists_list_of_slots_eq_zero {R : State e} (h : stateSlots R = 0) :
    ∃ L : List (Vertex e), (∀ v ∈ L, v.slots = []) ∧ ↑(L.map Vertex.cls) = R := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | cons c R ih =>
    induction c using Quotient.inductionOn with | _ v => ?_
    obtain ⟨h₁, h₂⟩ : (↑v.slots : Multiset X) = 0 ∧ stateSlots R = 0 := by
      simpa [← Multiset.card_eq_zero] using (stateSlots_cons v R).symm.trans h
    obtain ⟨L, hL, rfl⟩ := ih h₂
    exact ⟨v :: L, List.forall_mem_cons.2 ⟨(Multiset.coe_eq_zero _).1 h₁, hL⟩, rfl⟩

/-- A value of a state is a value of the state with a vertex split, up to isotopy. -/
theorem Value.split {P Q : Vertex e} {R : State e} {w : Word κ}
    (hn : (stateSlots ((P.beside Q).cls ::ₘ R)).Nodup)
    (hw : Value G ((P.beside Q).cls ::ₘ R) w) :
    ∃ w', Value G (P.cls ::ₘ Q.cls ::ₘ R) w' ∧ PlainIsotopic [] [] w w' := by
  generalize hS : (P.beside Q).cls ::ₘ R = S at hw hn
  induction hw generalizing P Q R with
  | done l hl =>
    have h₀ := stateSlots_done hl
    rw [← hS, stateSlots_cons, Vertex.slots_beside] at h₀
    obtain ⟨⟨hP, hQ⟩, hR⟩ : (P.slots = [] ∧ Q.slots = []) ∧ stateSlots R = 0 := by
      simpa [← Multiset.card_eq_zero, ← List.length_eq_zero_iff, and_assoc, add_assoc] using h₀
    obtain ⟨L, hL, rfl⟩ := exists_list_of_slots_eq_zero hR
    refine ⟨_, .done (P :: Q :: L) (by simp [hP, hQ]; exact hL), ?_⟩
    have hv : Value G ((P.beside Q).cls ::ₘ ↑(L.map Vertex.cls))
        ((P.beside Q :: L).flatMap Vertex.word) :=
      .done (P.beside Q :: L) (List.forall_mem_cons.2 ⟨by simp [Vertex.slots_beside, hP, hQ], hL⟩)
    rw [hS] at hv
    have h₁ := agree_of_slots_eq_zero (G := G) (stateSlots_done hl) _ _ (.done l hl) hv
    simpa [Vertex.beside, Vertex.insert, hP, Slice.whisker] using h₁
  | @step x S T w hc hT ih =>
    subst hS
    rcases hc.of_cons with ⟨R', hR', rfl⟩ | ⟨y, v, S', rfl, hy, hyv, hc'⟩ | ⟨A, B, hAB⟩
    · obtain ⟨w', h₁, h₂⟩ := ih rfl (hc.nodup hn)
      exact ⟨w', .step x ((hR'.cons _).cons _) h₁, h₂⟩
    · obtain ⟨v', C, hvv, hv'⟩ := exists_head_of_mem hyv
      rw [← hvv] at hc' hn ⊢
      suffices H : ∀ P' Q' : Vertex e, (P'.beside Q').cls = (P.beside Q).cls → y ∈ Q'.slots →
          ∃ w', Value G (P'.cls ::ₘ Q'.cls ::ₘ v'.cls ::ₘ S') w' ∧
            PlainIsotopic [] [] w w' by
        rw [Vertex.slots_beside, List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨w', h₁, h₂⟩ := H Q P (Vertex.cls_beside_comm Q P) hy
          exact ⟨w', Multiset.cons_swap Q.cls P.cls _ ▸ h₁, h₂⟩
        · exact H P Q rfl hy
      intro P' Q' hcls hy'
      obtain ⟨Q₁, Q₂, hQ⟩ := List.append_of_mem hy'
      have hu : (P'.beside Q').slots = ((P'.slots ++ Q₁) ++ [y]) ++ Q₂ := by
        simp [Vertex.slots_beside, hQ]
      have hQ' : Q'.slots = (Q₁ ++ [y]) ++ Q₂ := by simp [hQ]
      let g := Q'.graft v' Q₁ y (G.partner y) Q₂ C hQ' hv' (G.flip y)
      have i : ((P'.beside Q').graft v' (P'.slots ++ Q₁) y (G.partner y) Q₂ C hu hv'
          (G.flip y)).cls = (P'.beside g).cls := by
        refine Vertex.Iso.cls_eq ?_
        have h₁ := (Vertex.insert_insert P' Q' v' P'.slots [] (Q₁ ++ [y]) Q₂
          (List.append_nil _).symm hQ' (by simp [Vertex.insert, hQ])).close
          (A := P'.slots ++ Q₁) (x := y) (y := G.partner y) (B := C ++ (Q₂ ++ []))
          (by simp [Vertex.insert, hv']) (by simp [Vertex.insert, hv']) (G.flip y)
        have h₂ := Vertex.insert_close P' (Q'.insert v' (Q₁ ++ [y]) Q₂ hQ') P'.slots []
          Q₁ y (G.partner y) (C ++ Q₂) (List.append_nil _).symm (by simp [Vertex.insert, hv'])
          (G.flip y) (by simp [Vertex.insert, hv'])
        exact (Vertex.Iso.of_eq (by simp [Vertex.graft, Vertex.close])
          (by simp [Vertex.graft, Vertex.close, Vertex.beside, Vertex.insert])).trans (h₁.trans
            ((Vertex.Iso.of_eq (by simp [Vertex.close]) (by simp [Vertex.close])).trans (h₂.trans
              (Vertex.Iso.of_eq (by simp [Vertex.beside, g, Vertex.graft])
                (by simp [Vertex.beside, g, Vertex.graft])))))
      rw [← hcls] at hc' hn
      have e₁ := hc'.unique (.join _ v' (P'.slots ++ Q₁) Q₂ C hu hv' S') hn
      rw [show (⟦(P'.beside Q').graft v' (P'.slots ++ Q₁) y (G.partner y) Q₂ C hu hv'
        (G.flip y)⟧ : Quotient (rotSetoid e)) = (P'.beside g).cls from i] at e₁
      obtain ⟨w', h₁, h₂⟩ := ih e₁.symm (hc'.nodup hn)
      refine ⟨w', .step y ?_ h₁, h₂⟩
      rw [Multiset.cons_swap P'.cls Q'.cls, Multiset.cons_swap P'.cls v'.cls,
        Multiset.cons_swap P'.cls g.cls]
      exact .join Q' v' Q₁ Q₂ C hQ' hv' _
    · suffices H : ∀ P' Q' : Vertex e, (P'.beside Q').cls = (P.beside Q).cls → x ∈ Q'.slots →
          ∃ w', Value G (P'.cls ::ₘ Q'.cls ::ₘ R) w' ∧ PlainIsotopic [] [] w w' by
        have hx : x ∈ (P.beside Q).slots := hAB.perm.mem_iff.2 (by simp)
        rw [Vertex.slots_beside, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨w', h₁, h₂⟩ := H Q P (Vertex.cls_beside_comm Q P) hx
          exact ⟨w', Multiset.cons_swap Q.cls P.cls _ ▸ h₁, h₂⟩
        · exact H P Q rfl hx
      intro P' Q' hcls hx'
      have inner : ∀ (Q'' : Vertex e) (L M : List X), (P'.beside Q'').cls = (P.beside Q).cls →
          (hQ : Q''.slots = L ++ x :: G.partner x :: M) →
          ∃ w', Value G (P'.cls ::ₘ Q''.cls ::ₘ R) w' ∧ PlainIsotopic [] [] w w' := by
        intro Q'' L M hcls' hQ
        have hu : (P'.beside Q'').slots = (P'.slots ++ L) ++ x :: G.partner x :: (M ++ []) := by
          simp [Vertex.slots_beside, hQ]
        have i : ((P'.beside Q'').close (P'.slots ++ L) x (G.partner x) (M ++ []) hu
            (G.flip x)).cls = (P'.beside (Q''.close L x (G.partner x) M hQ (G.flip x))).cls :=
          (Vertex.insert_close P' Q'' P'.slots [] L x (G.partner x) M (List.append_nil _).symm hQ
            (G.flip x) hu).cls_eq
        have hc₁ := hcls'.symm ▸ hc
        have hn₁ := hcls'.symm ▸ hn
        have e₁ := hc₁.unique (.close _ _ _ hu R) hn₁
        rw [show (⟦(P'.beside Q'').close (P'.slots ++ L) x (G.partner x) (M ++ []) hu
          (G.flip x)⟧ : Quotient (rotSetoid e)) = _ from i] at e₁
        obtain ⟨w', h₁, h₂⟩ := ih e₁.symm (hc₁.nodup hn₁)
        refine ⟨w', .step x ?_ h₁, h₂⟩
        rw [Multiset.cons_swap P'.cls, Multiset.cons_swap P'.cls]
        exact .close Q'' L M hQ _
      obtain ⟨Q₁, Q₂, hQ⟩ := List.append_of_mem hx'
      have hnd : (P'.beside Q').slots.Nodup := by
        have := Multiset.coe_nodup.1 (Multiset.nodup_add.1 (stateSlots_cons _ R ▸ hn)).1
        exact (Vertex.Rot.isRotated (Quotient.exact hcls)).perm.nodup_iff.2 this
      have hr : (P'.beside Q').slots ~r x :: G.partner x :: (B ++ A) :=
        (Vertex.Rot.isRotated (Quotient.exact hcls)).trans
          (hAB.trans List.isRotated_append)
      have hr' : (P'.beside Q').slots ~r x :: (Q₂ ++ (P'.slots ++ Q₁)) := by
        rw [Vertex.slots_beside, hQ, ← List.append_assoc]
        exact List.isRotated_append
      have hnext := eq_of_isRotated_cons (hr'.symm.trans hr) rfl (hr'.perm.nodup_iff.1 hnd)
      rcases Q₂ with _ | ⟨q, Q₂⟩
      · rcases hP : P'.slots with _ | ⟨p, P''⟩
        · rcases Q₁ with _ | ⟨q, Q₁⟩
          · simp [hP] at hnext
          obtain rfl : q = G.partner x := by simpa [hP] using (List.cons.inj
            (show q :: Q₁ = G.partner x :: (B ++ A) by simpa [hP] using hnext)).1
          have hQ' : Q'.slots = [G.partner x] ++ (Q₁ ++ [x]) := by simp [hQ]
          obtain ⟨w', h₁, h₂⟩ := inner (Q'.turn _ _ hQ') Q₁ []
            ((Vertex.cls_beside_turn P' Q' _ _ hQ' hP).trans hcls) (by simp [Vertex.turn])
          refine ⟨w', ?_, h₂⟩
          rwa [show Q'.cls = (Q'.turn _ _ hQ').cls from Quotient.sound (Vertex.rot_turn _ _ _ _)]
        · obtain rfl : p = G.partner x := by simpa [hP] using congrArg List.head? hnext
          have hQ' : Q'.slots = (Q₁ ++ [x]) ++ [] := by simp [hQ]
          have hu : (Q'.beside P').slots = Q₁ ++ x :: G.partner x :: (P'' ++ []) := by
            simp [Vertex.slots_beside, hQ, hP]
          have hc₁ := ((Vertex.cls_beside_comm Q' P').trans hcls).symm ▸ hc
          have hn₁ := ((Vertex.cls_beside_comm Q' P').trans hcls).symm ▸ hn
          have e₁ := hc₁.unique (.close _ _ _ hu R) hn₁
          have j : ((Q'.beside P').close Q₁ x (G.partner x) (P'' ++ []) hu (G.flip x)).cls =
              (Q'.graft P' Q₁ x (G.partner x) [] P'' hQ' hP (G.flip x)).cls :=
            (Vertex.Iso.of_eq (by simp [Vertex.graft, Vertex.close])
              (by simp [Vertex.graft, Vertex.close, Vertex.beside, Vertex.insert, hQ])).cls_eq
          rw [show (⟦(Q'.beside P').close Q₁ x (G.partner x) (P'' ++ []) hu (G.flip x)⟧ :
            Quotient (rotSetoid e)) = _ from j] at e₁
          refine ⟨w, .step x ?_ (e₁ ▸ hT), .refl hT.isPath⟩
          rw [Multiset.cons_swap P'.cls]
          exact .join Q' P' Q₁ [] P'' hQ' hP R
      · obtain rfl : q = G.partner x := by simpa using congrArg List.head? hnext
        exact inner Q' Q₁ Q₂ hcls hQ

end Canon.CodeValue
