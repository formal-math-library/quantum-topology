import Canon.Other.Proofs.Lemmas.Knot.CodeValue.State

/-!
# Renaming the slots of a state

When slots are renamed injectively, so that edges go to edges and ends are kept, a state whose
renaming has a value has the same value.
-/

namespace Canon.CodeValue

variable {κ X Y : Type} {e : X → End κ} {f : Y → End κ} (φ : Y → X) (hφ : ∀ y, e (φ y) = f y)

include hφ in
theorem map_map_eq (l : List Y) : (l.map φ).map e = l.map f := by
  simp [List.map_map, Function.comp_def, hφ]

/-- A vertex with its slots renamed. -/
def Vertex.rename (v : Vertex f) : Vertex e where
  slots := v.slots.map φ
  word := v.word
  isPath := by rw [map_map_eq φ hφ]; exact v.isPath

namespace Vertex

theorem rename_turn (v : Vertex f) (A B : List Y) (h : v.slots = A ++ B) :
    ((v.rename φ hφ).turn (A.map φ) (B.map φ) (by simp [rename, h])).Iso
      ((v.turn A B h).rename φ hφ) :=
  Iso.of_eq (by simp [rename, turn]) (by simp [rename, turn, map_map_eq φ hφ])

theorem Iso.rename {u v : Vertex f} (h : u.Iso v) : (u.rename φ hφ).Iso (v.rename φ hφ) :=
  ⟨congrArg (List.map φ) h.1, h.2.cast rfl (map_map_eq φ hφ _).symm⟩

theorem Rot.rename {u v : Vertex f} : u.Rot v → (u.rename φ hφ).Rot (v.rename φ hφ) := by
  rintro ⟨A, B, h, i⟩
  exact ⟨A.map φ, B.map φ, by simp [Vertex.rename, h],
    (rename_turn φ hφ u A B h).trans (i.rename φ hφ)⟩

theorem Iso.of_rename (hinj : Function.Injective φ) {u v : Vertex f}
    (h : (u.rename φ hφ).Iso (v.rename φ hφ)) : u.Iso v :=
  ⟨(List.map_injective_iff.2 hinj) h.1, h.2.cast rfl (map_map_eq φ hφ _)⟩

/-- Every representative of a renamed class is the renaming of a representative. -/
theorem exists_rename_iso {v : Vertex f} {u : Vertex e} (h : (v.rename φ hφ).Rot u) :
    ∃ v' : Vertex f, v.Rot v' ∧ v'.slots.map φ = u.slots ∧ (v'.rename φ hφ).Iso u := by
  obtain ⟨A, B, hs, i⟩ := h
  obtain ⟨A', B', hv, rfl, rfl⟩ := List.map_eq_append_iff.1 (show v.slots.map φ = A ++ B from hs)
  have j := (rename_turn φ hφ v A' B' hv).symm.trans i
  exact ⟨v.turn A' B' hv, rot_turn v A' B' hv, j.1, j⟩

end Vertex

/-- The renaming of a class of vertices. -/
def renameClass : Quotient (rotSetoid f) → Quotient (rotSetoid e) :=
  Quotient.map (Vertex.rename φ hφ) fun _ _ h => h.rename φ hφ

/-- The renaming of a state. -/
def renameState (S : State f) : State e := S.map (renameClass φ hφ)

theorem classSlots_renameClass (q : Quotient (rotSetoid f)) :
    classSlots (renameClass φ hφ q) = (classSlots q).map φ :=
  Quotient.inductionOn q fun _ => rfl

theorem stateSlots_renameState (S : State f) :
    stateSlots (renameState φ hφ S) = (stateSlots S).map φ := by
  simp [renameState, stateSlots, Multiset.bind_map, Multiset.map_bind, classSlots_renameClass]

theorem renameClass_injective (hinj : Function.Injective φ) :
    Function.Injective (renameClass φ hφ) := by
  intro p q hpq
  induction p using Quotient.inductionOn with | _ u => ?_
  induction q using Quotient.inductionOn with | _ v => ?_
  obtain ⟨u', hr, -, j⟩ := Vertex.exists_rename_iso φ hφ (Quotient.exact hpq)
  exact Quotient.sound (hr.trans (.of_iso (j.of_rename φ hφ hinj)))

theorem exists_mem_of_rename_eq_cons {S : State f} {u : Vertex e} {T : State e}
    (h : renameState φ hφ S = ⟦u⟧ ::ₘ T) :
    ∃ (u' : Vertex f) (S₀ : State f), S = ⟦u'⟧ ::ₘ S₀ ∧ renameState φ hφ S₀ = T ∧
      u'.slots.map φ = u.slots ∧ (u'.rename φ hφ).Iso u := by
  classical
  obtain ⟨q, hq, hqu, hT⟩ := (Multiset.map_eq_cons _ _ _ _).2 h
  induction q using Quotient.inductionOn with | _ v => ?_
  obtain ⟨u', hr, hs, i⟩ := Vertex.exists_rename_iso φ hφ (Quotient.exact hqu)
  refine ⟨u', S.erase ⟦v⟧, ?_, hT, hs, i⟩
  rw [show (⟦u'⟧ : Quotient (rotSetoid f)) = ⟦v⟧ from Quotient.sound hr.symm,
    Multiset.cons_erase hq]

/-- A state has every value of its renaming. -/
theorem Value.of_rename {G : Edges e} {G' : Edges f} (hinj : Function.Injective φ)
    (hG : ∀ y, G.partner (φ y) = φ (G'.partner y)) {S : State e} {w : Word κ}
    (hw : Value G S w) (S' : State f) (hS : renameState φ hφ S' = S) : Value G' S' w := by
  induction hw generalizing S' with
  | done l hl =>
    let l' : List (Vertex f) := l.attach.map fun v =>
      ⟨[], v.1.word, by have := v.1.isPath; rwa [hl v.1 v.2] at this⟩
    have hw : l'.flatMap Vertex.word = l.flatMap Vertex.word := by
      simp [l', List.flatMap_map, List.flatMap_subtype]
    have hS' : S' = ↑(l'.map fun v => (⟦v⟧ : Quotient (rotSetoid f))) := by
      refine Multiset.map_injective (renameClass_injective φ hφ hinj)
        (show renameState φ hφ S' = renameState φ hφ _ from ?_)
      rw [hS, renameState, Multiset.map_coe]
      refine congrArg _ ?_
      conv_lhs => rw [← List.attach_map_subtype_val l]
      simp only [l', List.map_map]
      refine List.map_congr_left fun v _ => Quotient.sound (.of_iso (.of_eq ?_ rfl))
      simp [Vertex.rename, hl v.1 v.2]
    rw [← hw, hS']
    exact .done l' fun v hv => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
      rfl
  | step x hc hT ih =>
    cases hc with
    | join u v A B C hu hv S₀ =>
      obtain ⟨u', S₁, rfl, hS₁, hus, hui⟩ := exists_mem_of_rename_eq_cons φ hφ hS
      obtain ⟨v', S₂, rfl, rfl, hvs, hvi⟩ := exists_mem_of_rename_eq_cons φ hφ hS₁
      obtain ⟨l₁, B', hl₁, hl₂, rfl⟩ := List.map_eq_append_iff.1 (hus.trans hu)
      obtain ⟨A', l₂, rfl, rfl, hl₃⟩ := List.map_eq_append_iff.1 hl₂
      obtain ⟨x', t, rfl, rfl, ht⟩ := List.map_eq_cons_iff.1 hl₃
      obtain rfl := List.map_eq_nil_iff.1 ht
      obtain ⟨y', C', hl₄, hy, rfl⟩ := List.map_eq_cons_iff.1 (hvs.trans hv)
      obtain rfl : y' = G'.partner x' := hinj (hy.trans (hG x'))
      refine .step x' (.join u' v' A' B' C' hl₁ hl₄ S₂) (ih _ ?_)
      rw [renameState, Multiset.map_cons]
      refine congrArg (· ::ₘ renameState φ hφ S₂) (Quotient.sound (.of_iso ?_))
      refine Vertex.Iso.trans ?_ ((hui.insert hvi (A := A'.map φ ++ [φ x']) (B := B'.map φ)
        (by simp [Vertex.rename, hl₁]) hu).close (A := A'.map φ) (x := φ x')
        (y := G.partner (φ x')) (B := C'.map φ ++ B'.map φ)
        (by simp [Vertex.insert, Vertex.rename, hl₄, hG]) (by simp [Vertex.insert, hv])
        (G.flip _))
      exact Vertex.Iso.of_eq (by simp [Vertex.graft, Vertex.close, Vertex.rename])
        (by simp [Vertex.graft, Vertex.close, Vertex.insert, Vertex.rename, map_map_eq φ hφ, hφ])
    | close v A B hv S₀ =>
      obtain ⟨v', S₁, rfl, rfl, hvs, hvi⟩ := exists_mem_of_rename_eq_cons φ hφ hS
      obtain ⟨A', l₂, hl₁, rfl, hl₂⟩ := List.map_eq_append_iff.1 (hvs.trans hv)
      obtain ⟨x', t, rfl, rfl, ht⟩ := List.map_eq_cons_iff.1 hl₂
      obtain ⟨y', B', rfl, hy, rfl⟩ := List.map_eq_cons_iff.1 ht
      obtain rfl : y' = G'.partner x' := hinj (hy.trans (hG x'))
      refine .step x' (.close v' A' B' hl₁ S₁) (ih _ ?_)
      rw [renameState, Multiset.map_cons]
      refine congrArg (· ::ₘ renameState φ hφ S₁) (Quotient.sound (.of_iso ?_))
      refine Vertex.Iso.trans ?_ (hvi.close (A := A'.map φ) (x := φ x')
        (y := G.partner (φ x')) (B := B'.map φ) (by simp [Vertex.rename, hl₁, hG]) hv (G.flip _))
      exact Vertex.Iso.of_eq (by simp [Vertex.close, Vertex.rename])
        (by simp [Vertex.close, Vertex.rename, map_map_eq φ hφ, hφ])

end Canon.CodeValue
