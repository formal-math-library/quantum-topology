import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Confluence
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Rename
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Step

/-!
# Deleting a strand

A vertex with two slots that holds one strand may be deleted when its two edges are joined up;
when one edge joins its two slots a circle is left.
-/

namespace Canon.CodeValue

open SlicedTangle
open Equiv (swap)

variable {κ X : Type} {e : X → End κ}

theorem renameClass_eq_self {φ : X → X} (hφ : ∀ x, e (φ x) = e x) {c : Quotient (rotSetoid e)}
    (h : ∀ x ∈ classSlots c, φ x = x) : renameClass φ hφ c = c := by
  induction c using Quotient.inductionOn with | _ v => ?_
  refine Quotient.sound (.of_iso (.of_eq ?_ rfl))
  exact (List.map_congr_left fun x hx => h x hx).trans (List.map_id _)

namespace Vertex

/-- One strand between the slots `p` and `q`. -/
def strand (p q : X) (h : e q = (e p).flip) : Vertex e where
  slots := [p, q]
  word := [⟨[], .cup (e p), []⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, h]

theorem turn_strand (p q : X) (h : e q = (e p).flip) (h' : e p = (e q).flip) :
    ((strand p q h).turn [p] [q] rfl).Iso (strand q p h') := by
  refine ⟨rfl, PlainIsotopic.symm ?_⟩
  have hz := ((wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) (e p).flip [] [e p]).symm
    |>.appendLeft (u := []) (v := [⟨[], .cup (e p).flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).plain
  simpa [turn, strand, h, dualEnds, cupsWord, capsWord, Slice.whisker] using hz

theorem cls_strand_swap (p q : X) (h : e q = (e p).flip) (h' : e p = (e q).flip) :
    (strand q p h').cls = (strand p q h).cls :=
  ((turn_strand p q h h').cls_eq).symm.trans (Quotient.sound (rot_turn _ _ _ _).symm)

/-- The circle that one strand becomes when its ends are joined. -/
def loop (p q : X) (h : e q = (e p).flip) : Vertex e := (strand p q h).close [] p q [] rfl h

theorem cls_loop_swap (p q : X) (h : e q = (e p).flip) (h' : e p = (e q).flip) :
    (loop q p h').cls = (loop p q h).cls :=
  (((turn_strand p q h h').close (A := []) (B := []) rfl rfl h').symm.trans
    (close_two (strand p q h) p q h h' rfl rfl rfl)).cls_eq

/-- A closed strand is a circle of its colour, whatever its direction. -/
theorem cls_loop_eq {p q : X} (h : e q = (e p).flip) (v : Vertex e) (hv : v.slots = [])
    (hw : v.word = [⟨[], .cup ((e p).1, true), []⟩, ⟨[], .cap ((e p).1, true), []⟩]) :
    (loop p q h).cls = v.cls := by
  have key : ∀ {a b} (h : e b = (e a).flip), e a = ((e p).1, true) → (loop a b h).cls = v.cls :=
    fun {a b} h ha => by
      refine Iso.cls_eq (Iso.of_eq ?_ ?_) <;> simp [loop, close, strand, hv, hw, ha]
  have h' : e p = (e q).flip := by rw [h, TangleEnd.flip_flip]
  cases hp : (e p).2
  · rw [← cls_loop_swap p q h h', key h' (by rw [h]; simp [hp, TangleEnd.flip])]
  · exact key h (Prod.ext rfl hp)

end Vertex

namespace Edges

/-- The edges after the deletion of a strand between `p` and `q`: their edges are joined up. -/
def bypass [DecidableEq X] (G : Edges e) (p q : X) (h : e q = (e p).flip) : Edges e where
  partner := ((swap q (G.partner p)).trans G.partner).trans (swap q (G.partner p))
  partner_partner x := by simp [G.partner_partner]
  partner_ne x hx := G.partner_ne (swap q (G.partner p) x)
    ((swap q (G.partner p)).injective (by simpa using hx))
  flip x := by
    have he : ∀ z, e (swap q (G.partner p) z) = e z := fun z => by
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      · rw [h₁, h, G.flip]
      · rw [h₂, h, G.flip]
      · rfl
    simp only [Equiv.trans_apply, he, G.flip]

variable [DecidableEq X] (G : Edges e) {p q : X} (h : e q = (e p).flip)

omit [DecidableEq X] in
include h in
theorem ne_of_flip : p ≠ q := by
  rintro rfl
  simp [TangleEnd.flip, Prod.ext_iff] at h

theorem bypass_apply {z : X} (hp : z ≠ p) (hq : z ≠ q) :
    (G.bypass p q h).partner z = if G.partner z = p then G.partner q
      else if G.partner z = q then G.partner p else G.partner z := by
  have hne := ne_of_flip h
  simp only [bypass, Equiv.trans_apply]
  by_cases h₁ : G.partner z = p
  · rw [if_pos h₁, show z = G.partner p by rw [← h₁, G.partner_partner], Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (G.partner_ne q) fun e => hne (G.partner.injective e).symm]
  · have h₂ : z ≠ G.partner p := fun e => h₁ (by rw [e, G.partner_partner])
    rw [if_neg h₁, Equiv.swap_apply_of_ne_of_ne hq h₂]
    by_cases h₃ : G.partner z = q
    · rw [if_pos h₃, h₃, Equiv.swap_apply_left]
    · rw [if_neg h₃, Equiv.swap_apply_of_ne_of_ne h₃ fun e => hp (G.partner.injective e)]

theorem bypass_loop (hl : G.partner p = q) : G.bypass p q h = G := by
  cases G
  simp_all [bypass]

theorem bypass_left : (G.bypass p q h).partner p = q := by
  simp only [bypass, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (ne_of_flip h) (G.partner_ne p).symm, Equiv.swap_apply_right]

theorem bypass_comm (h' : e p = (e q).flip) : G.bypass q p h' = G.bypass p q h := by
  have hh : (G.bypass q p h').partner = (G.bypass p q h).partner := by
    ext z
    rcases eq_or_ne z p with rfl | hzp
    · rw [G.bypass_left h]
      exact (((G.bypass q z h').partner_partner q).symm.trans
        (congrArg (G.bypass q z h').partner (G.bypass_left h'))).symm
    rcases eq_or_ne z q with rfl | hzq
    · rw [G.bypass_left h']
      exact ((G.bypass p z h).partner_partner p).symm.trans
        (congrArg (G.bypass p z h).partner (G.bypass_left h))
    have hne := ne_of_flip h
    rw [G.bypass_apply h hzp hzq, G.bypass_apply h' hzq hzp]
    split_ifs with h₁ h₂ <;> simp_all
  generalize G.bypass q p h' = a, G.bypass p q h = b at hh
  cases a
  cases b
  simp_all

end Edges

variable [DecidableEq X] {G : Edges e}

/-- A strand joined to a neighbour renames one of its slots. -/
theorem Value.delete_strand_join {x y : X} (h : e y = (e x).flip) {v : Vertex e} {C : List X}
    (hv : v.slots = G.partner x :: C) {S : State e} {w : Word κ}
    (hn : (stateSlots (v.cls ::ₘ S)).Nodup) (hy : y ∉ stateSlots (v.cls ::ₘ S))
    (hw : Value G (((Vertex.strand x y h).graft v [] x (G.partner x) [y] C rfl hv (G.flip x)).cls
      ::ₘ S) w) : Value (G.bypass x y h) (v.cls ::ₘ S) w := by
  let σ := swap y (G.partner x)
  have he : ∀ z, e (σ z) = e z := fun z => by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁, h, G.flip]
    · rw [h₂, h, G.flip]
    · rfl
  simp only [stateSlots_cons, hv, ← Multiset.cons_coe, Multiset.cons_add, Multiset.nodup_cons,
    Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, not_or] at hn hy
  refine Value.of_rename σ he σ.injective (fun z => ?_) hw _ ?_
  · simp [σ, Edges.bypass]
  rw [renameState, Multiset.map_cons, show v.cls = (v.turn [G.partner x] C hv).cls from
    Quotient.sound (Vertex.rot_turn v _ _ _)]
  congr 1
  · refine Quotient.sound (.of_iso (.of_eq ?_ ?_))
    · simp only [Vertex.rename, Vertex.turn, Vertex.graft, Vertex.close, List.map_append,
        List.map_cons, List.map_nil, List.nil_append]
      rw [List.map_congr_left (f := σ) (g := id) fun z hz => Equiv.swap_apply_of_ne_of_ne
        (fun hh => hy.2.1 (hh ▸ hz)) (fun hh => hn.1.1 (hh ▸ hz)), List.map_id]
      simp [σ]
    · simp [Vertex.rename, Vertex.turn, Vertex.graft, Vertex.close, Vertex.insert, Vertex.strand,
        dualEnds, cupsWord, capsWord, Slice.whisker, h, G.flip]
  · refine (Multiset.map_congr rfl fun c hc => ?_).trans (Multiset.map_id S)
    refine renameClass_eq_self he fun z hz => Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · exact fun hh => hy.2.2 (hh ▸ Multiset.mem_bind.2 ⟨c, hc, hz⟩)
    · exact fun hh => hn.1.2 (hh ▸ Multiset.mem_bind.2 ⟨c, hc, hz⟩)

omit [DecidableEq X] in
theorem nodup_cons_strand {p q : X} (h : e q = (e p).flip) (hpq : p ≠ q) {R : State e}
    (hR : (stateSlots R).Nodup) (hp : p ∉ stateSlots R) (hq : q ∉ stateSlots R) :
    (stateSlots ((Vertex.strand p q h).cls ::ₘ R)).Nodup := by
  simp [Vertex.strand, ← Multiset.cons_coe, hpq, hR, hp, hq]

/-- A strand may be deleted; it leaves a circle when one edge joins its two slots. -/
theorem Value.delete_strand {p q : X} (h : e q = (e p).flip) {R : State e}
    {w : Word κ} (hR : (stateSlots R).Nodup) (hp : p ∉ stateSlots R) (hq : q ∉ stateSlots R)
    (hw : Value G ((Vertex.strand p q h).cls ::ₘ R) w) :
    Value (G.bypass p q h)
      (if G.partner p = q then (Vertex.loop p q h).cls ::ₘ R else R) w := by
  generalize hS : (Vertex.strand p q h).cls ::ₘ R = S at hw
  induction hw generalizing R with
  | done l hl =>
    have : p ∈ stateSlots ((Vertex.strand p q h).cls ::ₘ R) := by simp [Vertex.strand]
    rw [hS, stateSlots_done hl] at this
    simp at this
  | @step x S T w hc hT ih =>
    subst hS
    have hn := nodup_cons_strand h (Edges.ne_of_flip h) hR hp hq
    have h' : e p = (e q).flip := by rw [h, TangleEnd.flip_flip]
    rcases hc.of_cons with ⟨R', hR', rfl⟩ | ⟨y, v, S', rfl, hy, hyv, hc'⟩ | ⟨A, B, hAB⟩
    · have hs := hR'.stateSlots_eq
      have sub : ∀ z, z ∈ stateSlots R' → z ∈ stateSlots R := fun z hz => by
        rw [hs]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)
      have m₁ : x ∈ stateSlots R := hs ▸ Multiset.mem_cons_self _ _
      have m₂ : G.partner x ∈ stateSlots R :=
        hs ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      have hG : (G.bypass p q h).partner x = G.partner x := by
        have n₁ : x ≠ p := fun h₀ => hp (h₀ ▸ m₁)
        have n₂ : x ≠ q := fun h₀ => hq (h₀ ▸ m₁)
        have n₃ : G.partner x ≠ p := fun h₀ => hp (h₀ ▸ m₂)
        have n₄ : G.partner x ≠ q := fun h₀ => hq (h₀ ▸ m₂)
        rw [G.bypass_apply h n₁ n₂, if_neg n₃, if_neg n₄]
      refine .step x ?_ (ih (hR'.nodup hR) (mt (sub p) hp) (mt (sub q) hq) rfl)
      split_ifs
      · exact (hR'.congr hG).cons _
      · exact hR'.congr hG
    · obtain ⟨v', C, hvv, hv'⟩ := exists_head_of_mem hyv
      rw [← hvv] at hR hp hq hn hc' ⊢
      have mv : G.partner y ∈ stateSlots (v'.cls ::ₘ S') := by simp [hv']
      have hne : G.partner p ≠ q := by
        rcases List.mem_pair.1 hy with rfl | rfl
        · exact fun e₀ => hq (e₀ ▸ mv)
        · intro e₀
          rw [← e₀, G.partner_partner] at mv
          exact hp mv
      rw [if_neg hne]
      rcases List.mem_pair.1 hy with rfl | rfl
      · refine Value.delete_strand_join h hv' hR hq ?_
        rw [hc'.unique (.join _ v' [] [q] C rfl hv' S') hn] at hT
        exact hT
      · rw [← G.bypass_comm h h']
        refine Value.delete_strand_join h' hv' hR hp ?_
        rw [← Vertex.cls_strand_swap p y h h'] at hc' hn
        rw [hc'.unique (.join (Vertex.strand y p h') v' [] [p] C rfl hv' S') hn] at hT
        exact hT
    · have hl := hAB.perm.length_eq
      simp only [Vertex.strand, List.length_cons, List.length_nil, List.length_append] at hl
      obtain rfl : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hm := hAB.perm
      rcases List.mem_pair.1 (hm.mem_iff.2 List.mem_cons_self) with rfl | rfl
      · have hl : G.partner x = q := (List.mem_pair.1
          (hm.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))).resolve_left (G.partner_ne x)
        rw [if_pos hl, G.bypass_loop h hl]
        subst hl
        rw [hc.unique (.close (Vertex.strand x _ h) [] [] rfl R) hn] at hT
        exact hT
      · have hl : G.partner x = p := (List.mem_pair.1
          (hm.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))).resolve_right (G.partner_ne x)
        have hl' : G.partner p = x := by rw [← hl, G.partner_partner]
        rw [if_pos hl', G.bypass_loop h hl']
        subst hl
        rw [← Vertex.cls_strand_swap (G.partner x) x h h'] at hc hn
        rw [hc.unique (.close (Vertex.strand x _ h') [] [] rfl R) hn] at hT
        rw [← Vertex.cls_loop_swap (G.partner x) x h h']
        exact hT

end Canon.CodeValue
