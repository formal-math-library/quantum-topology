import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Contract
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Planar

/-!
# Good states stay good, and can be contracted to the end

A contraction removes the two slots of its edge and keeps planarity: a circulation extends over
the edge and its potential restricts. In a good state with slots some edge can be contracted.
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ} {G : Edges e}

/-- The canonical forms of a contraction at `x`. -/
theorem Contract.exists_head {x : X} {S T : State e} (h : Contract G x S T) :
    (∃ (u v : Vertex e) (B C : List X) (R : State e) (hu : u.slots = ([] ++ [x]) ++ B)
      (hv : v.slots = G.partner x :: C), S = u.cls ::ₘ v.cls ::ₘ R ∧
        T = (u.graft v [] x (G.partner x) B C hu hv (G.flip x)).cls ::ₘ R) ∨
    ∃ (v : Vertex e) (B : List X) (R : State e) (hv : v.slots = [] ++ x :: G.partner x :: B),
      S = v.cls ::ₘ R ∧ T = (v.close [] x (G.partner x) B hv (G.flip x)).cls ::ₘ R := by
  cases h with
  | join u v A B C hu hv R =>
    have hu₀ : u.slots = A ++ x :: B := by simpa using hu
    refine Or.inl ⟨u.turn A (x :: B) hu₀, v, B ++ A, C, R, by simp [Vertex.turn], hv, ?_, ?_⟩
    · exact congrArg (· ::ₘ v.cls ::ₘ R) (Quotient.sound (Vertex.rot_turn u A _ hu₀))
    · exact congrArg (· ::ₘ R) (cls_graft_eq u v A x _ B C hu hv _ hu₀)
  | close v A B hv R =>
    refine Or.inr ⟨v.turn A _ hv, B ++ A, R, rfl, ?_, ?_⟩
    · exact congrArg (· ::ₘ R) (Quotient.sound (Vertex.rot_turn v A _ hv))
    · exact congrArg (· ::ₘ R) (cls_close_eq v A x _ B hv _)

/-- A contraction takes away the two slots of its edge. -/
theorem Contract.stateSlots_eq {x : X} {S T : State e} (h : Contract G x S T) :
    stateSlots S = x ::ₘ G.partner x ::ₘ stateSlots T := by
  classical
  cases h with
  | join u v A B C hu hv R =>
    change stateSlots (u.cls ::ₘ v.cls ::ₘ R) =
      x ::ₘ G.partner x ::ₘ stateSlots ((u.graft v A x _ B C hu hv _).cls ::ₘ R)
    rw [stateSlots_cons, stateSlots_cons, stateSlots_cons, ← add_assoc, ← Multiset.cons_add,
      ← Multiset.cons_add, hu, hv]
    refine congrArg (· + stateSlots R) (Multiset.coe_eq_coe.2 (List.perm_iff_count.2 fun a => ?_))
    simp [Vertex.graft, Vertex.close, List.count_cons]
    omega
  | close v A B hv R =>
    change stateSlots (v.cls ::ₘ R) =
      x ::ₘ G.partner x ::ₘ stateSlots ((v.close A x _ B hv _).cls ::ₘ R)
    rw [stateSlots_cons, stateSlots_cons, ← Multiset.cons_add, ← Multiset.cons_add, hv]
    refine congrArg (· + stateSlots R) (Multiset.coe_eq_coe.2 (List.perm_iff_count.2 fun a => ?_))
    simp [Vertex.close, List.count_cons]
    omega

theorem sum_map_congr {l : List X} {f g : X → ℝ} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem sum_eq_of_cls_eq {u v : Vertex e} (h : u.cls = v.cls) (z : X → ℝ) :
    (u.slots.map z).sum = (v.slots.map z).sum :=
  ((Vertex.Rot.isRotated (Quotient.exact h)).perm.map z).sum_eq

theorem HasPotentialOn.of_cls_eq {u v : Vertex e} {z ψ : X → ℝ}
    (h : HasPotentialOn G z ψ u.slots) (he : u.cls = v.cls) : HasPotentialOn G z ψ v.slots :=
  h.of_isRotated (Vertex.Rot.isRotated (Quotient.exact he))

/-- Joining two lists with potentials along an edge between their first members. -/
theorem HasPotentialOn.graft {z ψ : X → ℝ} {x : X} {B C : List X}
    (hu : HasPotentialOn G z ψ (x :: B)) (hv : HasPotentialOn G z ψ (G.partner x :: C)) :
    HasPotentialOn G z ψ (C ++ B) := by
  -- the slot after the edge on one side follows the last one on the other side
  have key : ∀ a b : X, Follows G z ψ a (G.partner x) → Follows G z ψ x b → Follows G z ψ a b := by
    intro a b ha hb
    have : ψ a = ψ x := ha.2.trans (by rw [G.partner_partner])
    exact ⟨by rw [this]; exact hb.1, this.trans hb.2⟩
  have key' : ∀ a b : X, Follows G z ψ a x → Follows G z ψ (G.partner x) b →
      Follows G z ψ a b := fun a b ha hb => ⟨by rw [ha.2]; exact hb.1, ha.2.trans hb.2⟩
  refine .of_isChain ?_
  have cu := hu.isChain
  have cv := hv.isChain
  simp only [List.take_succ_cons, List.take_zero, List.cons_append] at cu cv
  rcases List.eq_nil_or_concat' C with rfl | ⟨C', c, rfl⟩
  · rcases List.eq_nil_or_concat' B with rfl | ⟨B', b, rfl⟩
    · simp
    · obtain ⟨a, B'', hB⟩ := List.exists_cons_of_ne_nil (l := B' ++ [b]) (by simp)
      have hwrap : Follows G z ψ b a := by
        refine key b a ⟨?_, ?_⟩ (hu.follows_next (A := []) (B := B'') (by simp [hB]))
        · have h₁ := hu.follows_last (A := B') (a := b) (b := x) (by simp)
          have h₂ := hv.follows_self rfl
          have := h₂.2
          rw [h₁.2]
          linarith [h₂.1]
        · have h₁ := hu.follows_last (A := B') (a := b) (b := x) (by simp)
          exact h₁.2.trans (hv.follows_self rfl).2
      have hc := cu.infix (l₁ := B' ++ [b]) ⟨[x], [x], by simp⟩
      simp only [List.nil_append, hB, List.take_succ_cons, List.take_zero] at hc ⊢
      refine List.isChain_append.2 ⟨hc, by simp, fun p hp q hq => ?_⟩
      rw [← hB] at hp
      obtain rfl : b = p := by simpa using hp
      obtain rfl : a = q := by simpa using hq
      exact hwrap
  · obtain ⟨a, C'', hC⟩ := List.exists_cons_of_ne_nil (l := C' ++ [c]) (by simp)
    have hcy : Follows G z ψ c (G.partner x) := hv.follows_last (A := C') (by simp)
    have hya : Follows G z ψ (G.partner x) a := hv.follows_next (A := []) (B := C'') (by simp [hC])
    have hCC := cv.infix (l₁ := C' ++ [c]) ⟨[G.partner x], [G.partner x], by simp⟩
    rcases List.eq_nil_or_concat' B with rfl | ⟨B', b, rfl⟩
    · have hwrap : Follows G z ψ c a := by
        have h₂ := hu.follows_self rfl
        refine key' c a ⟨?_, ?_⟩ hya
        · have h₁ := hcy
          rw [h₁.2, G.partner_partner]
          linarith [h₂.1]
        · rw [hcy.2, G.partner_partner]
          exact h₂.2
      simp only [List.append_nil, hC, List.take_succ_cons, List.take_zero] at hCC ⊢
      refine List.isChain_append.2 ⟨hCC, by simp, fun p hp q hq => ?_⟩
      rw [← hC] at hp
      obtain rfl : c = p := by simpa using hp
      obtain rfl : a = q := by simpa using hq
      exact hwrap
    · obtain ⟨d, B'', hB⟩ := List.exists_cons_of_ne_nil (l := B' ++ [b]) (by simp)
      have hbx : Follows G z ψ b x := hu.follows_last (A := B') (by simp)
      have hxd : Follows G z ψ x d := hu.follows_next (A := []) (B := B'') (by simp [hB])
      have hBB := cu.infix (l₁ := B' ++ [b]) ⟨[x], [x], by simp⟩
      have hlast : ((C' ++ [c]) ++ (B' ++ [b])).take 1 = [a] := by rw [hC]; rfl
      rw [hlast]
      refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hCC, hBB, fun p hp q hq => ?_⟩, by simp,
        fun p hp q hq => ?_⟩
      · rw [hB] at hq
        obtain rfl : c = p := by simpa using hp
        obtain rfl : d = q := by simpa using hq
        exact key c d hcy hxd
      · obtain rfl : b = p := by simpa [List.getLast?_append, List.getLast?_cons] using hp
        obtain rfl : a = q := by simpa using hq
        exact key' b a hbx hya

/-- Closing two neighbours of a list with a potential. -/
theorem HasPotentialOn.close {z ψ : X → ℝ} {x : X} {B : List X}
    (h : HasPotentialOn G z ψ (x :: G.partner x :: B)) : HasPotentialOn G z ψ B := by
  refine .of_isChain ?_
  rcases List.eq_nil_or_concat' B with rfl | ⟨B', b, rfl⟩
  · simp
  obtain ⟨a, B'', hB⟩ := List.exists_cons_of_ne_nil (l := B' ++ [b]) (by simp)
  have c := h.isChain
  have hxy : Follows G z ψ x (G.partner x) := h.follows_next (A := []) (B := B' ++ [b]) (by simp)
  have hbx : Follows G z ψ b x := h.follows_last (A := G.partner x :: B') (by simp)
  have hya : Follows G z ψ (G.partner x) a :=
    h.follows_next (A := [x]) (B := B'') (by simp [hB])
  have hc := c.infix (l₁ := B' ++ [b]) ⟨[x, G.partner x], [x], by simp⟩
  simp only [hB, List.take_succ_cons, List.take_zero] at hc ⊢
  refine List.isChain_append.2 ⟨hc, by simp, fun p hp q hq => ?_⟩
  rw [← hB] at hp
  obtain rfl : b = p := by simpa using hp
  obtain rfl : a = q := by simpa using hq
  have h₁ : ψ b = ψ (G.partner x) := hbx.2
  exact ⟨by rw [h₁]; exact hya.1, h₁.trans hya.2⟩

theorem IsPlanarState.of_contract {x : X} {S T : State e} (hp : IsPlanarState G S)
    (h : Contract G x S T) (hn : (stateSlots S).Nodup) : IsPlanarState G T := by
  classical
  intro z hz hsum
  have hslots := h.stateSlots_eq
  rw [hslots, Multiset.nodup_cons, Multiset.nodup_cons] at hn
  obtain ⟨hx, hy, -⟩ := hn
  rw [Multiset.mem_cons, not_or] at hx
  -- the flow along the edge is what is left over at its end
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ z' : X → ℝ, (∀ y ∈ stateSlots T, z' y = z y) → z' x = t →
      z' (G.partner x) = -t → ∀ v : Vertex e, v.cls ∈ S → (v.slots.map z').sum = 0 := by
    have sum_eq : ∀ (R : State e) (z' : X → ℝ), (∀ y ∈ stateSlots R, z' y = z y) →
        ∀ v : Vertex e, v.cls ∈ R → (v.slots.map z').sum = (v.slots.map z).sum :=
      fun R z' hz' v hv => sum_map_congr fun y hy => hz' y (mem_stateSlots.2 ⟨v, hv, hy⟩)
    rcases h.exists_head with ⟨u, v, B, C, R, hu, hv, rfl, rfl⟩ | ⟨v, B, R, hv, rfl, rfl⟩
    · refine ⟨-(B.map z).sum, fun z' hz' hzx hzy w hw => ?_⟩
      have hM := hsum _ (Multiset.mem_cons_self _ _)
      simp [Vertex.graft, Vertex.close] at hM
      have hB : (B.map z').sum = (B.map z).sum := sum_map_congr fun y hy => hz' y
        (by simp [Vertex.graft, Vertex.close, hy])
      have hC : (C.map z').sum = (C.map z).sum := sum_map_congr fun y hy => hz' y
        (by simp [Vertex.graft, Vertex.close, hy])
      rcases Multiset.mem_cons.1 hw with h₁ | h₁
      · rw [sum_eq_of_cls_eq h₁, hu]
        simp [hzx, hB]
      rcases Multiset.mem_cons.1 h₁ with h₁ | h₁
      · rw [sum_eq_of_cls_eq h₁, hv]
        simp [hzy, hC]
        linarith
      · rw [sum_eq R z' (fun y hy => hz' y (by simp [hy])) w h₁]
        exact hsum w (Multiset.mem_cons_of_mem h₁)
    · refine ⟨0, fun z' hz' hzx hzy w hw => ?_⟩
      have hM := hsum _ (Multiset.mem_cons_self _ _)
      simp [Vertex.close] at hM
      have hB : (B.map z').sum = (B.map z).sum := sum_map_congr fun y hy => hz' y
        (by simp [Vertex.close, hy])
      rcases Multiset.mem_cons.1 hw with h₁ | h₁
      · rw [sum_eq_of_cls_eq h₁, hv]
        simp [hzx, hzy, hB, hM]
      · rw [sum_eq R z' (fun y hy => hz' y (by simp [hy])) w h₁]
        exact hsum w (Multiset.mem_cons_of_mem h₁)
  let z' : X → ℝ := fun y => if y = x then t else if y = G.partner x then -t else z y
  have hne := G.partner_ne x
  have hz' : ∀ y, z' (G.partner y) = -z' y := fun y => by
    by_cases h₁ : y = x
    · simp [z', h₁, hne]
    by_cases h₂ : y = G.partner x
    · simp [z', h₂, G.partner_partner, hne]
    have h₃ : G.partner y ≠ x := fun h => h₂ (by rw [← h, G.partner_partner])
    have h₄ : G.partner y ≠ G.partner x := fun h => h₁ (G.partner.injective h)
    simp [z', h₁, h₂, h₃, h₄, hz]
  have heq : ∀ y ∈ stateSlots T, z' y = z y := fun y hy' => by
    have h₁ : y ≠ x := fun h => hx.2 (h ▸ hy')
    have h₂ : y ≠ G.partner x := fun h => hy (h ▸ hy')
    simp [z', h₁, h₂]
  obtain ⟨ψ, hψ⟩ := hp z' hz' (ht z' heq (by simp [z']) (by simp [z', hne]))
  refine ⟨ψ, fun v hv => ?_⟩
  have congr_pot : HasPotentialOn G z' ψ v.slots → HasPotentialOn G z ψ v.slots :=
    fun hh a b R hR hb => by
      have hbm : b ∈ v.slots := hR.perm.mem_iff.2 (by
        rcases R with _ | ⟨r, R⟩ <;> simp at hb <;> simp [hb])
      rw [← heq b (mem_stateSlots.2 ⟨v, hv, hbm⟩)]
      exact hh a b R hR hb
  refine congr_pot ?_
  rcases h.exists_head with ⟨u, w, B, C, R, hu, hw, rfl, rfl⟩ | ⟨w, B, R, hw, rfl, rfl⟩
  · rcases Multiset.mem_cons.1 hv with h₁ | h₁
    · refine HasPotentialOn.of_cls_eq ?_ h₁.symm
      have hg := HasPotentialOn.graft (x := x) (B := B) (C := C)
        (by simpa [hu] using hψ u (Multiset.mem_cons_self _ _))
        (by simpa [hw] using hψ w (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      simpa [Vertex.graft, Vertex.close] using hg
    · exact hψ v (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h₁))
  · rcases Multiset.mem_cons.1 hv with h₁ | h₁
    · refine HasPotentialOn.of_cls_eq ?_ h₁.symm
      have hg := HasPotentialOn.close (x := x) (B := B) (z := z') (ψ := ψ)
        (by simpa [hw] using hψ w (Multiset.mem_cons_self _ _))
      simpa [Vertex.close] using hg
    · exact hψ v (Multiset.mem_cons_of_mem h₁)

theorem IsGood.of_contract {x : X} {S T : State e} (hS : IsGood G S) (h : Contract G x S T) :
    IsGood G T := by
  have hs := h.stateSlots_eq
  have hn := hs ▸ hS.nodup
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  refine ⟨hn.2.2, fun y hy => ?_, hS.planar.of_contract h hS.nodup⟩
  have h₁ := hS.closed y (by rw [hs]; simp [hy])
  rw [hs] at h₁
  simp only [Multiset.mem_cons] at h₁
  rcases h₁ with h₁ | h₁ | h₁
  · exact absurd (show y = G.partner x by rw [← h₁, G.partner_partner]) fun h => hn.2.1 (h ▸ hy)
  · exact absurd (G.partner.injective h₁) fun h => hn.1.2 (h ▸ hy)
  · exact h₁

/-- The edge between two vertices can be contracted. -/
theorem exists_contract_join {S : State e} {u v : Vertex e} (hu : u.cls ∈ S) (hv : v.cls ∈ S)
    {x : X} (hxu : x ∈ u.slots) (hxv : G.partner x ∈ v.slots) (hne : u.cls ≠ v.cls) :
    ∃ T, Contract G x S T := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hu
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.1 hv).resolve_left hne.symm)
  obtain ⟨A, B, hA⟩ := List.append_of_mem hxu
  obtain ⟨C, D, hC⟩ := List.append_of_mem hxv
  have h := Contract.join (G := G) (x := x) u (v.turn C _ hC) A B (D ++ C)
    (by simp [hA]) (by simp [Vertex.turn]) R'
  exact ⟨_, by
    rw [show v.cls = (v.turn C _ hC).cls from Quotient.sound (Vertex.rot_turn v C _ hC)]
    exact h⟩

/-- A good state with slots has an edge to contract. -/
theorem IsGood.exists_contract {S : State e} (hS : IsGood G S) (h : stateSlots S ≠ 0) :
    ∃ x T, Contract G x S T := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨v, hv, hxv⟩ := mem_stateSlots.1 hx
  by_cases hall : ∀ d ∈ v.slots, G.partner d ∈ v.slots
  swap
  · push Not at hall
    obtain ⟨d, hd, hd'⟩ := hall
    obtain ⟨w, hw, hdw⟩ := mem_stateSlots.1 (hS.closed d (mem_stateSlots.2 ⟨v, hv, hd⟩))
    exact ⟨d, exists_contract_join hv hw hd hdw fun he =>
      hd' ((Vertex.Rot.isRotated (Quotient.exact he)).perm.mem_iff.2 hdw)⟩
  obtain ⟨A, B, hA⟩ := List.append_of_mem hxv
  have hy : G.partner x ∈ B ++ A := by
    have := hall x hxv
    simp [hA, G.partner_ne x] at this ⊢
    tauto
  obtain ⟨I, R, hI⟩ := List.append_of_mem hy
  have hrot : v.slots ~r x :: I ++ G.partner x :: R :=
    hA ▸ (List.isRotated_append.trans
      ((show (x :: B) ++ A = x :: I ++ G.partner x :: R by simp [← hI]) ▸ .refl _))
  have of_eq : ∀ {l l' : List X}, l = l' → l ~r l' := fun h => h ▸ .refl _
  suffices ∃ (d : X) (P Q : List X), v.slots ~r P ++ d :: G.partner d :: Q by
    obtain ⟨d, P, Q, hd⟩ := this
    obtain ⟨v', hv', hs⟩ := exists_cls_eq hd
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem (hv' ▸ hv)
    exact ⟨d, _, .close v' P Q hs S'⟩
  rcases eq_or_ne I [] with rfl | hne
  · exact ⟨x, [], R, hrot⟩
  obtain ⟨I₁, I₂, d, rfl⟩ := hS.planar.exists_adjacent hS.nodup hv hrot hne
    fun d hd => hall d (hrot.perm.mem_iff.2 (by simp; tauto))
  exact ⟨d, x :: I₁, I₂ ++ G.partner x :: R, hrot.trans (of_eq (by simp))⟩

theorem IsGood.exists_value {S : State e} (hS : IsGood G S) : ∃ w, Value G S w := by
  induction hk : (stateSlots S).card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases h : stateSlots S = 0
    · obtain ⟨l, rfl⟩ : ∃ l : List (Quotient (rotSetoid e)), S = ↑l := ⟨S.toList, S.coe_toList.symm⟩
      refine ⟨(l.map fun q => q.out).flatMap Vertex.word, ?_⟩
      have : (l.map fun q => q.out).map (fun v => (⟦v⟧ : Quotient (rotSetoid e))) = l := by
        simp [Function.comp_def]
      refine (congrArg (fun m : List _ => Value G (↑m : State e) _) this).mp ?_
      refine .done _ fun v hv => List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      have : y ∈ stateSlots (↑l : State e) := mem_stateSlots.2 ⟨q.out, by simp [Vertex.cls, hq], hy⟩
      simp [h] at this
    · obtain ⟨x, T, hT⟩ := hS.exists_contract h
      obtain ⟨w, hw⟩ := ih _ (by rw [← hk, hT.stateSlots_eq]; simp; omega) (hS.of_contract hT) rfl
      exact ⟨w, .step x hT hw⟩

end Canon.CodeValue
