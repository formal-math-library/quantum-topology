import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Confluence
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CrossingStep
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Good
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Step
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Split

/-!
# Contracting everything but one edge

In a good state some edge other than a given one can be contracted, as long as there is another
one. So the state contracts to one vertex whose two slots are those of the given edge, with
vertices without slots beside it. The same contractions may be made where the state sits inside a
larger one with renamed slots, as long as the edges other than the given one are kept.

## Main results

* `Canon.CodeValue.IsGood.exists_cut`
* `Canon.CodeValue.ContractsAway.rename`
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ} {G : Edges e} {x : X} {S T : State e}

/-- Contractions at edges other than the one at `x`. -/
def ContractsAway (G : Edges e) (x : X) : State e → State e → Prop :=
  Relation.ReflTransGen fun S T => ∃ d, d ≠ x ∧ d ≠ G.partner x ∧ Contract G d S T

/-- Contractions keep values. -/
theorem ContractsAway.value {w : Word κ} (h : ContractsAway G x S T) (hw : Value G T w) :
    Value G S w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head h _ ih =>
    obtain ⟨d, -, -, hd⟩ := h
    exact .step d hd ih

theorem exists_contract_adjacent {v : Vertex e} (hv : v.cls ∈ S) {d : X} {P Q : List X}
    (h : v.slots ~r P ++ d :: G.partner d :: Q) : ∃ T, Contract G d S T := by
  obtain ⟨v', hv', hs⟩ := exists_cls_eq h
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem (hv' ▸ hv)
  exact ⟨_, .close v' P Q hs S'⟩

/-- In a good state with a slot off an edge some other edge can be contracted. -/
theorem IsGood.exists_contract_away (hS : IsGood G S) {d : X} (hd : d ∈ stateSlots S)
    (hdx : d ≠ x) (hdy : d ≠ G.partner x) :
    ∃ d' T, d' ≠ x ∧ d' ≠ G.partner x ∧ Contract G d' S T := by
  obtain ⟨v, hv, hdv⟩ := mem_stateSlots.1 hd
  by_cases hall : ∀ a ∈ v.slots, a ≠ x → a ≠ G.partner x → G.partner a ∈ v.slots
  swap
  · push Not at hall
    obtain ⟨a, ha, h₁, h₂, ha'⟩ := hall
    obtain ⟨w, hw, haw⟩ := mem_stateSlots.1 (hS.closed a (mem_stateSlots.2 ⟨v, hv, ha⟩))
    obtain ⟨T, hT⟩ := exists_contract_join hv hw ha haw fun he =>
      ha' ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 haw)
    exact ⟨a, T, h₁, h₂, hT⟩
  -- every other edge at the vertex is a loop, and the one at `d` separates it
  have aux : ∀ (b : X) (I R : List X), b ≠ x → b ≠ G.partner x →
      v.slots ~r b :: I ++ G.partner b :: R → x ∉ I → G.partner x ∉ I →
      ∃ d' T, d' ≠ x ∧ d' ≠ G.partner x ∧ Contract G d' S T := by
    intro b I R hb hb' hs hxI hyI
    rcases eq_or_ne I [] with rfl | hne
    · obtain ⟨T, hT⟩ := exists_contract_adjacent (P := []) hv hs
      exact ⟨b, T, hb, hb', hT⟩
    obtain ⟨I₁, I₂, a, rfl⟩ := hS.planar.exists_adjacent hS.nodup hv hs hne fun a ha =>
      hall a (hs.perm.mem_iff.2 (by simp; tauto)) (fun h => hxI (h ▸ ha)) (fun h => hyI (h ▸ ha))
    obtain ⟨T, hT⟩ := exists_contract_adjacent (d := a) (P := b :: I₁)
      (Q := I₂ ++ G.partner b :: R) hv (by simpa using hs)
    exact ⟨a, T, fun h => hxI (by simp [h]), fun h => hyI (by simp [h]), hT⟩
  obtain ⟨A, B, hA⟩ := List.append_of_mem hdv
  have hy : G.partner d ∈ B ++ A := by
    have := hall d hdv hdx hdy
    simp [hA, G.partner_ne d] at this ⊢
    tauto
  obtain ⟨I, R, hI⟩ := List.append_of_mem hy
  have hrot : v.slots ~r d :: I ++ G.partner d :: R :=
    hA ▸ (List.isRotated_append.trans
      ((show (d :: B) ++ A = d :: I ++ G.partner d :: R by simp [← hI]) ▸ .refl _))
  by_cases h : x ∉ I ∧ G.partner x ∉ I
  · exact aux d I R hdx hdy hrot h.1 h.2
  rw [← or_iff_not_and_not] at h
  -- one end of the edge at `x` is inside, so none is outside
  have hdx' : G.partner d ≠ G.partner x := fun h' => hdx (G.partner.injective h')
  have hdy' : G.partner d ≠ x := fun h' => hdy (by rw [← h', G.partner_partner])
  have hvn : (d :: I ++ G.partner d :: R).Nodup :=
    hrot.perm.nodup_iff.1 (nodup_of_mem hS.nodup hv)
  have hdisj : ∀ a, a ∈ I → a ∉ R := fun a h₁ h₂ => by
    rw [List.cons_append, List.nodup_cons, List.nodup_append] at hvn
    exact hvn.2.2.2 a h₁ a (List.mem_cons_of_mem _ h₂) rfl
  have hout : ∀ a, a ∈ I → G.partner a ∉ R := fun a ha =>
    hS.planar.partner_not_mem hS.nodup hv hrot ha
  refine aux (G.partner d) R I hdy' hdx' ?_ ?_ ?_
  · rw [G.partner_partner]
    exact hrot.trans List.isRotated_append
  · rcases h with h | h
    · exact hdisj x h
    · simpa [G.partner_partner] using hout _ h
  · rcases h with h | h
    · exact hout x h
    · exact hdisj _ h

theorem IsGood.exists_contractsAway (hS : IsGood G S) (hx : x ∈ stateSlots S) :
    ∃ T, ContractsAway G x S T ∧ IsGood G T ∧ x ∈ stateSlots T ∧
      ∀ d ∈ stateSlots T, d = x ∨ d = G.partner x := by
  induction hk : (stateSlots S).card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hall : ∀ d ∈ stateSlots S, d = x ∨ d = G.partner x
    · exact ⟨S, .refl, hS, hx, hall⟩
    push Not at hall
    obtain ⟨d, hd, hdx, hdy⟩ := hall
    obtain ⟨d', T, h₁, h₂, hT⟩ := hS.exists_contract_away hd hdx hdy
    have hs := hT.stateSlots_eq
    have hxT : x ∈ stateSlots T := by
      rw [hs] at hx
      simp only [Multiset.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact absurd hx.symm h₁
      · exact absurd (show d' = G.partner x by rw [hx, G.partner_partner]) h₂
      · exact hx
    obtain ⟨U, hU, h⟩ := ih _ (by rw [← hk, hs]; simp) (hS.of_contract hT) hxT rfl
    exact ⟨U, hU.head ⟨d', h₁, h₂, hT⟩, h⟩

/-- The ends of a word from the empty line are even in number. -/
theorem even_length_tgt : ∀ {w : Word κ} {s t : List (End κ)}, SlicedTangle.IsPath s w t →
    Even s.length → Even t.length
  | [], _, _, h, hs => h ▸ hs
  | ⟨l, g, r⟩ :: w, s, t, ⟨hsrc, h⟩, hs => by
    refine even_length_tgt h ?_
    subst hsrc
    cases g with
    | coupon box => exact nomatch box
    | _ =>
      simp [SlicedTangle.Slice.src, SlicedTangle.Slice.tgt, SlicedTangle.Generator.src,
        SlicedTangle.Generator.tgt, parity_simps] at hs ⊢
      exact hs

/-- A good state contracts, away from the edge at `x`, to one vertex with this edge and vertices
without slots. -/
theorem IsGood.exists_cut (hS : IsGood G S) (hx : x ∈ stateSlots S) :
    ∃ (v : Vertex e) (R : State e), stateSlots R = 0 ∧ v.slots = [x, G.partner x] ∧
      ContractsAway G x S (v.cls ::ₘ R) := by
  obtain ⟨T, hT, hG, hxT, hall⟩ := hS.exists_contractsAway hx
  obtain ⟨v, hv, hxv⟩ := mem_stateSlots.1 hxT
  obtain ⟨A, B, hA⟩ := List.append_of_mem hxv
  obtain ⟨v', hv', hs⟩ := exists_cls_eq (v := v) (l := x :: (B ++ A)) (hA ▸ List.isRotated_append)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hv
  have hn := hG.nodup
  rw [← hv', stateSlots_cons, hs, Multiset.nodup_add] at hn
  obtain ⟨hnv, -, hdisj⟩ := hn
  rw [Multiset.coe_nodup, List.nodup_cons] at hnv
  have hrest : ∀ a ∈ B ++ A, a = G.partner x := fun a ha =>
    (hall a (mem_stateSlots.2 ⟨v', hv' ▸ Multiset.mem_cons_self _ _, by simp [hs, ha]⟩)).resolve_left
      fun h => hnv.1 (h ▸ ha)
  have hBA : B ++ A = [G.partner x] := by
    have hev := even_length_tgt v'.isPath (by simp)
    rw [hs] at hev
    rcases hl : B ++ A with _ | ⟨a, l⟩
    · simp [hl] at hev
    obtain rfl : a = G.partner x := hrest a (by simp [hl])
    rcases l with _ | ⟨b, l⟩
    · rfl
    exfalso
    have := hrest b (by simp [hl])
    simp [hl, this] at hnv
  rw [hBA] at hs
  refine ⟨v', R, ?_, hs, hv' ▸ hT⟩
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  refine Multiset.disjoint_left.1 hdisj ?_ ha
  rcases hall a (by rw [← hv', stateSlots_cons]; exact Multiset.mem_add.2 (.inr ha)) with h | h <;>
    simp [h, hBA]

section Rename

variable {Y : Type} {f : Y → End κ} {φ : Y → X} {hφ : ∀ y, e (φ y) = f y} {G' : Edges f}

/-- Contractions away from `z` may be made inside a larger state that keeps the other edges. -/
theorem ContractsAway.rename {z : Y} {S' T' : State f} (h : ContractsAway G' z S' T')
    (hG : ∀ y, y ≠ z → y ≠ G'.partner z → G.partner (φ y) = φ (G'.partner y)) (R : State e)
    {w : Word κ} (hw : Value G (renameState φ hφ T' + R) w) :
    Value G (renameState φ hφ S' + R) w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head h _ ih =>
    obtain ⟨d, h₁, h₂, hd⟩ := h
    exact .step (φ d) ((hd.rename (hG d h₁ h₂)).add R) ih

end Rename

end Canon.CodeValue
