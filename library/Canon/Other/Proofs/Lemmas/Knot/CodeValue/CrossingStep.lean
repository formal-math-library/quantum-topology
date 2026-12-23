import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureWord

/-!
# Renamed values and a crossing joined to two neighbours

A value of a state is a value of the state with its slots renamed, when edges go to edges. A
crossing joined by two edges to two neighbouring slots of a vertex lays a crossing over them.

## Main results

* `Canon.CodeValue.Value.rename`
* `Canon.CodeValue.exists_contract_crossing`
-/

namespace Canon.CodeValue

open SlicedTangle

variable {κ X Y : Type} {e : X → End κ} {f : Y → End κ}

section Rename

variable {φ : Y → X} {hφ : ∀ y, e (φ y) = f y} {G : Edges e} {G' : Edges f}

/-- A contraction stays one when the slots are renamed and its edge goes to an edge. -/
theorem Contract.rename {x : Y} (hG : G.partner (φ x) = φ (G'.partner x)) {S T : State f}
    (h : Contract G' x S T) : Contract G (φ x) (renameState φ hφ S) (renameState φ hφ T) := by
  cases h with
  | join u v A B C hu hv R =>
    have hu' : (u.rename φ hφ).slots = (A.map φ ++ [φ x]) ++ B.map φ := by
      simp [Vertex.rename, hu]
    have hv' : (v.rename φ hφ).slots = G.partner (φ x) :: C.map φ := by
      simp [Vertex.rename, hv, hG]
    have h₁ : ((u.rename φ hφ).graft (v.rename φ hφ) (A.map φ) (φ x) (G.partner (φ x))
        (B.map φ) (C.map φ) hu' hv' (G.flip _)).cls =
          renameClass φ hφ (u.graft v A x (G'.partner x) B C hu hv (G'.flip x)).cls :=
      Quotient.sound (.of_iso (.of_eq (by simp [Vertex.graft, Vertex.close, Vertex.rename])
        (by simp [Vertex.graft, Vertex.close, Vertex.insert, Vertex.rename, map_map_eq φ hφ, hφ])))
    rw [renameState, renameState, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, ← h₁]
    exact .join (u.rename φ hφ) (v.rename φ hφ) (A.map φ) (B.map φ) (C.map φ) hu' hv' _
  | close v A B hv R =>
    have hv' : (v.rename φ hφ).slots = A.map φ ++ φ x :: G.partner (φ x) :: B.map φ := by
      simp [Vertex.rename, hv, hG]
    have h₁ : ((v.rename φ hφ).close (A.map φ) (φ x) (G.partner (φ x)) (B.map φ) hv'
        (G.flip _)).cls =
          renameClass φ hφ (v.close A x (G'.partner x) B hv (G'.flip x)).cls :=
      Quotient.sound (.of_iso (.of_eq (by simp [Vertex.close, Vertex.rename])
        (by simp [Vertex.close, Vertex.rename, map_map_eq φ hφ, hφ])))
    rw [renameState, renameState, Multiset.map_cons, Multiset.map_cons, ← h₁]
    exact .close (v.rename φ hφ) (A.map φ) (B.map φ) hv' _

/-- A value of a state is a value of its renaming, when edges go to edges. -/
theorem Value.rename (hG : ∀ y, G.partner (φ y) = φ (G'.partner y)) {S : State f} {w : Word κ}
    (h : Value G' S w) : Value G (renameState φ hφ S) w := by
  induction h with
  | done l hl =>
    have h₁ := Value.done (G := G) (l.map (Vertex.rename φ hφ)) fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      simp [Vertex.rename, hl u hu]
    rw [renameState, Multiset.map_coe, List.map_map]
    simpa [List.flatMap_map, List.map_map, Function.comp_def, renameClass, Vertex.rename] using h₁
  | step x hc _ ih => exact .step (φ x) (hc.rename (hG x)) ih

end Rename

variable {G : Edges e}

/-- A crossing joined to two neighbouring slots by two of its edges lays a crossing over them. -/
theorem exists_contract_crossing (V C : Vertex e) {A B : List X} {a b z w : X} {o : Bool}
    (hV : V.slots = A ++ a :: b :: B) (hC : C.slots = [G.partner a, z, w, G.partner b])
    (hw : C.word = crossingWord (e b) (e a).flip !o) (R : State e) :
    ∃ W : Vertex e, W.slots = A ++ z :: w :: B ∧
      PlainIsotopic [] (W.slots.map e) W.word
        (V.word ++ [⟨A.map e, .crossing (e a) (e b) o, B.map e⟩]) ∧
      ∀ {v : Word κ}, Value G (W.cls ::ₘ R) v → Value G (V.cls ::ₘ C.cls ::ₘ R) v := by
  have hp := C.isPath
  rw [hw, hC] at hp
  obtain ⟨-, hz, hw', -⟩ : (e a).flip = e (G.partner a) ∧ e b = e z ∧ e a = e w ∧
      (e b).flip = e (G.partner b) := by
    simpa using (isPath_crossingWord (e b) (e a).flip !o).tgt_unique hp
  have hu : V.slots = (A ++ [a]) ++ b :: B := by simp [hV]
  let U := V.graft C A a (G.partner a) (b :: B) [z, w, G.partner b] hu hC (G.flip a)
  have hU : U.slots = (A ++ [z, w]) ++ G.partner b :: G.partner (G.partner b) :: B := by
    simp [U, Vertex.graft, Vertex.close, G.partner_partner]
  let W := U.close (A ++ [z, w]) (G.partner b) (G.partner (G.partner b)) B hU (G.flip _)
  refine ⟨W, by simp [W, Vertex.close], ?_, fun {v} h => ?_⟩
  · have hg := (((wordIsotopic_crossingWord_graft (κ := κ) (e a) (e b) o).whisker
      (A.map e) (B.map e)).cast (s' := V.slots.map e) (t' := W.slots.map e)
      (by simp [hV]) (by simp [W, Vertex.close, ← hz, ← hw'])).plain
    simpa [W, U, Vertex.graft, Vertex.close, Vertex.insert, hw, hC, G.flip, G.partner_partner,
      ← hz, ← hw', Slice.whisker, Function.comp_def] using (PlainIsotopic.refl V.isPath).append hg
  · exact .step a (.join V C A (b :: B) [z, w, G.partner b] hu hC R)
      (.step (G.partner b) (.close U (A ++ [z, w]) B hU R) h)

end Canon.CodeValue
