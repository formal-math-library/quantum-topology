import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Contract
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Good

/-!
# The first step from a state with a chosen vertex

A step from a state leaves a chosen vertex alone, joins it to another one, or closes two
neighbouring slots of it. A step does not see the edges away from its two slots.
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ} {G G' : Edges e} {x : X} {S T R : State e}

theorem Contract.nodup (h : Contract G x S T) (hS : (stateSlots S).Nodup) :
    (stateSlots T).Nodup :=
  (Multiset.nodup_cons.1 (Multiset.nodup_cons.1 (h.stateSlots_eq ▸ hS)).2).2

theorem Contract.cons (h : Contract G x S T) (c : Quotient (rotSetoid e)) :
    Contract G x (c ::ₘ S) (c ::ₘ T) := by
  cases h with
  | join u v A B C hu hv S =>
    rw [Multiset.cons_swap c, Multiset.cons_swap c ⟦v⟧, Multiset.cons_swap c]
    exact .join u v A B C hu hv _
  | close v A B hv S =>
    rw [Multiset.cons_swap c, Multiset.cons_swap c]
    exact .close v A B hv _

/-- A step only sees the partner of its slot. -/
theorem Contract.congr (h : Contract G x S T) (hG : G'.partner x = G.partner x) :
    Contract G' x S T := by
  cases h with
  | join u v A B C hu hv S =>
    have : ∀ y, y = G'.partner x → ∀ (hv : v.slots = y :: C) (hxy : e y = (e x).flip),
        Contract G' x (⟦u⟧ ::ₘ ⟦v⟧ ::ₘ S) (⟦u.graft v A x y B C hu hv hxy⟧ ::ₘ S) := by
      rintro _ rfl hv _
      exact .join u v A B C hu hv S
    exact this _ hG.symm hv _
  | close v A B hv S =>
    have : ∀ y, y = G'.partner x → ∀ (hv : v.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip),
        Contract G' x (⟦v⟧ ::ₘ S) (⟦v.close A x y B hv hxy⟧ ::ₘ S) := by
      rintro _ rfl hv _
      exact .close v A B hv S
    exact this _ hG.symm hv _

/-- A step from a state with the vertex `W` leaves it alone, or it is the join of `W` along an edge
at one of its slots, or it closes two neighbours on it. -/
theorem Contract.of_cons {W : Vertex e} (h : Contract G x (W.cls ::ₘ R) T) :
    (∃ R', Contract G x R R' ∧ T = W.cls ::ₘ R') ∨
    (∃ (y : X) (v : Vertex e) (S : State e), R = v.cls ::ₘ S ∧ y ∈ W.slots ∧
      G.partner y ∈ v.slots ∧ Contract G y (W.cls ::ₘ R) T) ∨
    ∃ A B : List X, W.slots ~r A ++ x :: G.partner x :: B := by
  have h₀ := h
  generalize hS₀ : (W.cls ::ₘ R : State e) = S₀ at h
  cases h with
  | join u v A B C hu hv S =>
    have hx : x ∈ u.slots := by simp [hu]
    have hy : G.partner x ∈ v.slots := by simp [hv]
    rcases Multiset.cons_eq_cons.1 hS₀ with ⟨hW, rfl⟩ | ⟨-, cs, rfl, hcs⟩
    · exact Or.inr (Or.inl ⟨x, v, S, rfl,
        (Vertex.Rot.isRotated (Quotient.exact hW)).perm.mem_iff.2 hx, hy, hS₀ ▸ h₀⟩)
    rcases Multiset.cons_eq_cons.1 hcs with ⟨hW, rfl⟩ | ⟨-, cs', rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨G.partner x, u, S, rfl,
        (Vertex.Rot.isRotated (Quotient.exact hW.symm)).perm.mem_iff.2 hy,
        by rwa [G.partner_partner], ?_⟩)
      exact Contract.symm_join hu hv
    · refine Or.inl ⟨_, .join u v A B C hu hv cs', ?_⟩
      rw [Multiset.cons_swap]
  | close v A B hv S =>
    rcases Multiset.cons_eq_cons.1 hS₀ with ⟨hW, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨A, B, hv ▸ Vertex.Rot.isRotated (Quotient.exact hW)⟩)
    · refine Or.inl ⟨_, .close v A B hv cs, ?_⟩
      rw [Multiset.cons_swap]

end Canon.CodeValue
