import Canon.Other.Proofs.Lemmas.Knot.CodeValue.State
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulations and chords

A potential is a chain round each vertex. In a planar state an edge from a vertex to itself
separates the slots of this vertex: no other edge joins its two sides. So when all edges at the
slots on one side return to the vertex, one of them joins two neighbours.
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ} (G : Edges e)

/-- The slot `b` follows `a` under the potential `ψ` of the flow `z`. -/
def Follows (z ψ : X → ℝ) (a b : X) : Prop := z b = ψ a - ψ b ∧ ψ a = ψ (G.partner b)

variable {G} {z ψ : X → ℝ}

theorem HasPotentialOn.of_isRotated {l l' : List X} (h : HasPotentialOn G z ψ l) (hl : l ~r l') :
    HasPotentialOn G z ψ l' :=
  fun a b R hR hb => h a b R (hl.trans hR) hb

theorem HasPotentialOn.follows_next {l : List X} (h : HasPotentialOn G z ψ l) {A B : List X}
    {a b : X} (hl : l = A ++ a :: b :: B) : Follows G z ψ a b :=
  h a b (b :: B ++ A) (hl ▸ List.isRotated_append) rfl

theorem HasPotentialOn.follows_last {l : List X} (h : HasPotentialOn G z ψ l) {A : List X}
    {a b : X} (hl : l = b :: (A ++ [a])) : Follows G z ψ a b :=
  h a b (b :: A) (by rw [hl, ← List.cons_append]; exact List.isRotated_append) rfl

theorem HasPotentialOn.follows_self {l : List X} (h : HasPotentialOn G z ψ l) {a : X}
    (hl : l = [a]) : Follows G z ψ a a :=
  h a a [] (hl ▸ .refl _) rfl

theorem HasPotentialOn.isChain {l : List X} (h : HasPotentialOn G z ψ l) :
    List.IsChain (Follows G z ψ) (l ++ l.take 1) := by
  refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b A B hl => ?_
  obtain _ | ⟨c, l⟩ := l
  · simp at hl
  rcases List.eq_nil_or_concat B with rfl | ⟨B, d, rfl⟩
  · have h₁ : c :: l = A ++ [a] ∧ c = b := by
      have := List.append_inj' (s₁ := c :: l) (t₁ := [c]) (s₂ := A ++ [a]) (t₂ := [b])
        (by simpa using hl) rfl
      simpa using this
    obtain ⟨hA, rfl⟩ := h₁
    exact h a c A (hA ▸ List.isRotated_append)
      (by cases A <;> simp_all)
  · have := List.append_inj' (s₁ := c :: l) (t₁ := [c]) (s₂ := A ++ a :: b :: B) (t₂ := [d])
      (by simpa using hl) rfl
    exact h.follows_next this.1

theorem HasPotentialOn.of_isChain {l : List X}
    (h : List.IsChain (Follows G z ψ) (l ++ l.take 1)) : HasPotentialOn G z ψ l := by
  intro a b R hR hb
  obtain ⟨k, hk⟩ := hR
  rw [List.rotate_eq_drop_append_take_mod] at hk
  have hl : l = l.take (k % l.length) ++ l.drop (k % l.length) := (List.take_append_drop _ _).symm
  generalize l.take (k % l.length) = P, l.drop (k % l.length) = Q at hk hl
  subst hl
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h
  rcases Q with _ | ⟨q, Q⟩
  · obtain rfl : P = a :: R := by simpa using hk
    rcases R with _ | ⟨r, R⟩
    · obtain rfl : a = b := by simpa using hb
      exact h (show _ = [] ++ a :: a :: [] by simp)
    · obtain rfl : r = b := by simpa using hb
      exact h (show _ = [] ++ a :: r :: (R ++ [a]) by simp)
  · obtain ⟨rfl, rfl⟩ : q = a ∧ Q ++ P = R := by simpa using hk
    rcases Q with _ | ⟨r, Q⟩
    · rcases P with _ | ⟨p, P⟩
      · obtain rfl : q = b := by simpa using hb
        exact h (show _ = [] ++ q :: q :: [] by simp)
      · obtain rfl : p = b := by simpa using hb
        exact h (show _ = (p :: P) ++ q :: p :: [] by simp)
    · obtain rfl : r = b := by simpa using hb
      exact h (show _ = P ++ q :: r :: (Q ++ (P ++ q :: r :: Q).take 1) by simp)

/-- The slots on one side of an edge from a vertex to itself have no edge to the other side. -/
theorem IsPlanarState.partner_not_mem {S : State e} (hp : IsPlanarState G S)
    (hn : (stateSlots S).Nodup) {v : Vertex e} (hv : ⟦v⟧ ∈ S) {b : X} {I R : List X}
    (hs : v.slots ~r b :: I ++ G.partner b :: R) {d : X} (hd : d ∈ I) : G.partner d ∉ R := by
  classical
  intro hdR
  have hvn : (b :: I ++ G.partner b :: R).Nodup := by
    refine hs.perm.nodup_iff.1 ?_
    exact Multiset.coe_nodup.1 ((Multiset.nodup_bind.1 hn).1 _ hv)
  set c := G.partner b with hc
  have hcb : c ≠ b := G.partner_ne b
  let z : X → ℝ := fun x => (if x = b then 1 else 0) - (if x = c then 1 else 0)
  have hz : ∀ x, z (G.partner x) = -z x := fun x => by
    have h₁ : G.partner x = b ↔ x = c := by
      constructor <;> rintro rfl
      · rw [hc, G.partner_partner]
      · exact G.partner_partner b
    have h₂ : G.partner x = c ↔ x = b := G.partner.injective.eq_iff
    simp only [z, h₁, h₂]
    exact (neg_sub _ _).symm
  have hsum : ∀ v' : Vertex e, ⟦v'⟧ ∈ S → (v'.slots.map z).sum = 0 := fun v' hv' => by
    have hone : ∀ l : List X, l.Nodup →
        (l.map z).sum = (if b ∈ l then 1 else 0) - (if c ∈ l then 1 else 0) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.sum_cons, ih hl.2]
        by_cases hab : a = b
        · subst hab; simp [z, hl.1, Ne.symm hcb, hcb]; ring
        · by_cases hac : a = c
          · subst hac; simp [z, hl.1, hab, Ne.symm hab]; ring
          · simp [z, hab, hac, Ne.symm hab, Ne.symm hac]
    have hn' : v'.slots.Nodup := Multiset.coe_nodup.1 ((Multiset.nodup_bind.1 hn).1 _ hv')
    rw [hone _ hn']
    have key : ∀ x : X, x ∈ b :: I ++ c :: R → x ∈ v'.slots → (⟦v'⟧ : Quotient (rotSetoid e)) =
        ⟦v⟧ := fun x hx hx' => by
      by_contra hne
      obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hv
      have hmem : ⟦v'⟧ ∈ S' := (Multiset.mem_cons.1 hv').resolve_left hne
      simp only [stateSlots, Multiset.cons_bind, Multiset.nodup_add] at hn
      exact Multiset.disjoint_left.1 hn.2.2 (show x ∈ classSlots ⟦v⟧ from hs.perm.mem_iff.2 hx)
        (Multiset.mem_bind.2 ⟨_, hmem, hx'⟩)
    have hiff : b ∈ v'.slots ↔ c ∈ v'.slots := by
      constructor <;> intro hx <;>
        exact (((Vertex.Rot.isRotated (Quotient.exact
          (key _ (by simp) hx))).trans hs).perm.mem_iff).2 (by simp)
    by_cases hb : b ∈ v'.slots
    · simp [hb, hiff.1 hb]
    · simp [hb, mt hiff.2 hb]
  obtain ⟨ψ, hψ⟩ := hp z hz hsum
  have hch := ((hψ v hv).of_isRotated hs).isChain
  simp only [List.cons_append, List.take_succ_cons, List.take_zero] at hch
  rw [List.cons_append, List.nodup_cons, List.nodup_append, List.nodup_cons] at hvn
  obtain ⟨hbn, -, ⟨hcR, -⟩, hdisj⟩ := hvn
  simp only [List.mem_append, List.mem_cons, not_or] at hbn
  have hzero : ∀ x, x ≠ b → x ≠ c → z x = 0 := fun x h₁ h₂ => by simp [z, h₁, h₂]
  -- the potential is constant along a chain that avoids the edge
  have hconst : ∀ (a : X) (l : List X), List.IsChain (Follows G z ψ) (a :: l) →
      (∀ x ∈ l, x ≠ b ∧ x ≠ c) →
      ∀ x ∈ l, ψ x = ψ a ∧ ψ (G.partner x) = ψ a := by
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons y l ih =>
      intro hl hne x hx
      rw [List.isChain_cons_cons] at hl
      obtain ⟨⟨h₁, h₂⟩, hl⟩ := hl
      have hy := hne y List.mem_cons_self
      rw [hzero y hy.1 hy.2] at h₁
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by linarith, h₂.symm⟩
      · obtain ⟨e₁, e₂⟩ := ih y hl (fun x hx => hne x (List.mem_cons_of_mem _ hx)) x hx
        exact ⟨by linarith, by linarith⟩
  have hI : List.IsChain (Follows G z ψ) (b :: I) :=
    hch.prefix ⟨c :: R ++ [b], by simp⟩
  have hR : List.IsChain (Follows G z ψ) (c :: R) :=
    hch.infix ⟨b :: I, [b], by simp⟩
  have hIne : ∀ x ∈ I, x ≠ b ∧ x ≠ c := fun x hx =>
    ⟨fun h => hbn.1 (h ▸ hx), fun h => hdisj x hx c List.mem_cons_self h⟩
  have hRne : ∀ x ∈ R, x ≠ b ∧ x ≠ c := fun x hx =>
    ⟨fun h => hbn.2.2 (h ▸ hx), fun h => hcR (h ▸ hx)⟩
  have hd₁ := (hconst b I hI hIne d hd).2
  have hd₂ := (hconst c R hR hRne _ hdR).1
  -- the last slot before the partner
  obtain ⟨a, hab, ha⟩ : ∃ a, Follows G z ψ a c ∧ ψ a = ψ b := by
    rcases List.eq_nil_or_concat I with rfl | ⟨I', a, rfl⟩
    · simp at hd
    · refine ⟨a, ?_, (hconst b _ hI hIne a (by simp)).1⟩
      exact List.isChain_iff_forall_rel_of_append_cons_cons.1 hch
        (show _ = (b :: I') ++ a :: c :: (R ++ [b]) by simp)
  have hzc : z c = -1 := by simp [z, hcb]
  have := hab.1
  linarith

/-- When all edges at the slots on one side of an edge from a vertex to itself return to the
vertex, one of them joins two neighbours. -/
theorem IsPlanarState.exists_adjacent {S : State e} (hp : IsPlanarState G S)
    (hn : (stateSlots S).Nodup) {v : Vertex e} (hv : ⟦v⟧ ∈ S) :
    ∀ {b : X} {I R : List X}, v.slots ~r b :: I ++ G.partner b :: R → I ≠ [] →
      (∀ d ∈ I, G.partner d ∈ v.slots) →
      ∃ (I₁ I₂ : List X) (d : X), I = I₁ ++ d :: G.partner d :: I₂ := by
  intro b I
  induction hk : I.length using Nat.strong_induction_on generalizing b I with
  | _ k ih =>
    intro R hs hne hall
    obtain ⟨d, J, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hvn : (b :: d :: J ++ G.partner b :: R).Nodup :=
      hs.perm.nodup_iff.1 (Multiset.coe_nodup.1 ((Multiset.nodup_bind.1 hn).1 _ hv))
    have hmem : G.partner d ∈ J := by
      have h₀ := hs.perm.mem_iff.1 (hall d List.mem_cons_self)
      have hd : d ∈ d :: J := List.mem_cons_self
      simp only [List.cons_append, List.mem_cons, List.mem_append] at h₀
      rcases h₀ with h | h | h | h | h
      · exfalso
        have : d = G.partner b := by rw [← h, G.partner_partner]
        simp [this] at hvn
      · exact absurd h (G.partner_ne d)
      · exact h
      · exfalso
        simp [G.partner.injective h] at hvn
      · exact absurd h (hp.partner_not_mem hn hv hs hd)
    obtain ⟨K, L, rfl⟩ := List.append_of_mem hmem
    rcases K with _ | ⟨k₀, K⟩
    · exact ⟨[], L, d, rfl⟩
    have hs' : v.slots ~r d :: (k₀ :: K) ++ G.partner d :: (L ++ G.partner b :: R ++ [b]) := by
      refine hs.trans ?_
      have := List.isRotated_append
        (l := [b]) (l' := d :: (k₀ :: K ++ G.partner d :: L) ++ G.partner b :: R)
      simpa using this
    obtain ⟨I₁, I₂, d', h⟩ := ih (k₀ :: K).length
      (by simp only [← hk, List.length_cons, List.length_append]; omega) rfl hs' (by simp)
      (fun x hx => hall x (by simp at hx ⊢; tauto))
    exact ⟨d :: I₁, I₂ ++ G.partner d :: L, d', by simp [h]⟩

end Canon.CodeValue
