import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Confluence
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Step
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal

/-!
# The value around a chosen vertex

In a good state one vertex may be left open: the value is then the diagram of that vertex set
among fixed slices, and these hold no crossings but those of the other vertices. The same slices
serve when colours are identified and strands are reversed colour by colour.

## Main result

* `Canon.CodeValue.exists_hole`
-/

namespace Canon

namespace SlicedTangle

variable {κ κ' : Type} (g : κ → κ') (s : κ → Bool)

theorem Slice.redirect_whisker (x : Slice κ (NoCoupon κ)) (l r : List (TangleEnd κ)) :
    (x.whisker l r).redirect g s =
      (x.redirect g s).whisker (l.map (redirectEnd g s)) (r.map (redirectEnd g s)) := by
  simp [Slice.redirect, Slice.whisker]

theorem Slice.redirect_cap (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    (⟨l, .cap a, r⟩ : Slice κ (NoCoupon κ)).redirect g s =
      ⟨l.map (redirectEnd g s), .cap (redirectEnd g s a), r.map (redirectEnd g s)⟩ := rfl

theorem map_redirectEnd_dualEnds (A : List (TangleEnd κ)) :
    (dualEnds A).map (redirectEnd g s) = dualEnds (A.map (redirectEnd g s)) := by
  simp [dualEnds, List.map_reverse, Function.comp_def, redirectEnd_flip]

theorem map_redirect_cupsWord : ∀ A : List (TangleEnd κ),
    (cupsWord A).map (Slice.redirect g s) =
      cupsWord (Coupon := NoCoupon κ') (A.map (redirectEnd g s))
  | [] => rfl
  | a :: A => by
    have h := map_redirect_cupsWord A
    simp only [cupsWord, List.map_cons, List.map_map, Function.comp_def, Slice.redirect_whisker,
      redirectEnd_flip, ← h, List.map_nil]
    rfl

theorem map_redirect_capsWord : ∀ A : List (TangleEnd κ),
    (capsWord A).map (Slice.redirect g s) =
      capsWord (Coupon := NoCoupon κ') (A.map (redirectEnd g s))
  | [] => rfl
  | a :: A => by
    have h := map_redirect_capsWord A
    simp only [capsWord, List.map_cons, List.map_append, List.map_map, Function.comp_def,
      Slice.redirect_whisker, redirectEnd_flip, ← h, List.map_nil]
    rfl

theorem map_redirect_capsWord_whisker (A : List (TangleEnd κ)) (l r : List (TangleEnd κ')) :
    (capsWord A).map (fun x => (Slice.redirect g s x).whisker l r) =
      (capsWord (Coupon := NoCoupon κ') (A.map (redirectEnd g s))).map (Slice.whisker · l r) := by
  rw [← map_redirect_capsWord, List.map_map]
  rfl

variable {M : Type*} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M)

/-- A weight of slices that ignores vertical strands and extremes. -/
structure IsCrossingWeight : Prop where
  whisker : ∀ x l r, F (x.whisker l r) = F x
  cup : ∀ l a r, F ⟨l, .cup a, r⟩ = 1
  cap : ∀ l a r, F ⟨l, .cap a, r⟩ = 1

variable {F}

theorem IsCrossingWeight.prod_whisker (hF : IsCrossingWeight F) (w : List (Slice κ (NoCoupon κ)))
    (l r : List (TangleEnd κ)) :
    ((w.map (Slice.whisker · l r)).map F).prod = (w.map F).prod := by
  simp [List.map_map, Function.comp_def, hF.whisker]

theorem IsCrossingWeight.prod_cupsWord (hF : IsCrossingWeight F) :
    ∀ A : List (TangleEnd κ), ((cupsWord A).map F).prod = 1
  | [] => rfl
  | a :: A => by
    rw [cupsWord, List.map_cons, List.prod_cons, hF.prod_whisker, hF.cup,
      IsCrossingWeight.prod_cupsWord hF A, one_mul]

theorem IsCrossingWeight.prod_capsWord (hF : IsCrossingWeight F) :
    ∀ A : List (TangleEnd κ), ((capsWord A).map F).prod = 1
  | [] => rfl
  | a :: A => by
    rw [capsWord, List.map_append, List.prod_append, hF.prod_whisker,
      IsCrossingWeight.prod_capsWord hF A, List.map_singleton, List.prod_singleton, hF.cap,
      one_mul]

end SlicedTangle

namespace CodeValue

open SlicedTangle

variable {κ κ' X : Type} {e : X → End κ}

section Redirect

variable (g : κ → κ') (s : κ → Bool)

/-- The edges with new colours, chosen colours reversed. -/
abbrev Edges.redirect (G : Edges e) : Edges (redirectEnd g s ∘ e) where
  partner := G.partner
  partner_partner := G.partner_partner
  partner_ne := G.partner_ne
  flip x := by simp [G.flip x, redirectEnd_flip]

/-- A vertex with new colours, the strands of chosen colours reversed. -/
abbrev Vertex.redirect (v : Vertex e) : Vertex (redirectEnd g s ∘ e) where
  slots := v.slots
  word := v.word.map (Slice.redirect g s)
  isPath := by simpa using v.isPath.redirect g s

theorem Vertex.redirect_turn (v : Vertex e) (A B : List X) (h : v.slots = A ++ B) :
    (v.turn A B h).redirect g s = (v.redirect g s).turn A B h := by
  simp [Vertex.redirect, Vertex.turn, Function.comp_def, Slice.redirect_whisker,
    map_redirectEnd_dualEnds, map_redirect_cupsWord, map_redirect_capsWord_whisker]

theorem Vertex.redirect_insert (u v : Vertex e) (A B : List X) (h : u.slots = A ++ B) :
    (u.insert v A B h).redirect g s = (u.redirect g s).insert (v.redirect g s) A B h := by
  simp [Vertex.redirect, Vertex.insert, Function.comp_def, Slice.redirect_whisker]

theorem Vertex.redirect_close (v : Vertex e) (A : List X) (x y : X) (B : List X)
    (h : v.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip) :
    (v.close A x y B h hxy).redirect g s =
      (v.redirect g s).close A x y B h (by simp [hxy, redirectEnd_flip]) := by
  simp [Vertex.redirect, Vertex.close, Slice.redirect_cap]

theorem Vertex.redirect_graft (u v : Vertex e) (A : List X) (x y : X) (B C : List X)
    (hu : u.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C) (hxy : e y = (e x).flip) :
    (u.graft v A x y B C hu hv hxy).redirect g s = (u.redirect g s).graft (v.redirect g s)
      A x y B C hu hv (by simp [hxy, redirectEnd_flip]) := by
  simp [Vertex.graft, Vertex.redirect_close, Vertex.redirect_insert]

end Redirect

/-- A vertex with a hole for a vertex with the slots `s₀`: slices before the hole, strands to its
sides, and slices after it. -/
@[ext]
structure Hole (e : X → End κ) (s₀ : List X) where
  /-- The slots. -/
  slots : List X
  /-- The slices before the hole. -/
  before : Word κ
  /-- The slices after the hole. -/
  after : Word κ
  /-- The strands to the left of the hole. -/
  left : List (End κ)
  /-- The strands to the right of the hole. -/
  right : List (End κ)
  isPath_before : IsPath [] before (left ++ right)
  isPath_after : IsPath (left ++ (s₀.map e ++ right)) after (slots.map e)

namespace Hole

variable {s₀ : List X} (H : Hole e s₀)

/-- The hole filled with the vertex `W`. -/
abbrev plug (W : Vertex e) (hW : W.slots = s₀) : Vertex e where
  slots := H.slots
  word := H.before ++ (W.word.map (Slice.whisker · H.left H.right) ++ H.after)
  isPath := H.isPath_before.append <|
    IsPath.append (t := H.left ++ (s₀.map e ++ H.right))
      (by simpa [hW] using W.isPath.whisker H.left H.right) H.isPath_after

/-- The hole with nothing around it. -/
def bare (e : X → End κ) (s₀ : List X) : Hole e s₀ where
  slots := s₀
  before := []
  after := []
  left := []
  right := []
  isPath_before := rfl
  isPath_after := by simp [IsPath]

theorem plug_bare (W : Vertex e) (hW : W.slots = s₀) : ((bare e s₀).plug W hW).Iso W :=
  Vertex.Iso.of_eq hW.symm (by simp [bare])

/-- The first slots brought round to the end. -/
def turn (A B : List X) (h : H.slots = A ++ B) : Hole e s₀ where
  slots := B ++ A
  before := cupsWord (dualEnds (A.map e)) ++
    H.before.map (Slice.whisker · (dualEnds (A.map e)) (A.map e))
  after := H.after.map (Slice.whisker · (dualEnds (A.map e)) (A.map e)) ++
    (capsWord (dualEnds (A.map e))).map (Slice.whisker · [] (B.map e ++ A.map e))
  left := dualEnds (A.map e) ++ H.left
  right := H.right ++ A.map e
  isPath_before := IsPath.append (t := dualEnds (A.map e) ++ A.map e)
    (by simpa using isPath_cupsWord (dualEnds (A.map e)))
    (by simpa using H.isPath_before.whisker (dualEnds (A.map e)) (A.map e))
  isPath_after := IsPath.append
    (t := dualEnds (A.map e) ++ (A.map e ++ (B.map e ++ A.map e)))
    (by simpa [h] using H.isPath_after.whisker (dualEnds (A.map e)) (A.map e))
    (by simpa using
      (isPath_capsWord_dual (Coupon := NoCoupon κ) (A.map e)).whisker [] (B.map e ++ A.map e))

/-- The vertex `v` put into the gap between `A` and `B`. -/
def insert (v : Vertex e) (A B : List X) (h : H.slots = A ++ B) : Hole e s₀ where
  slots := A ++ (v.slots ++ B)
  before := H.before
  after := H.after ++ v.word.map (Slice.whisker · (A.map e) (B.map e))
  left := H.left
  right := H.right
  isPath_before := H.isPath_before
  isPath_after := IsPath.append (t := A.map e ++ B.map e) (by simpa [h] using H.isPath_after)
    (by simpa using v.isPath.whisker (A.map e) (B.map e))

/-- Two neighbouring slots with opposite ends closed by a maximum. -/
def close (A : List X) (x y : X) (B : List X) (h : H.slots = A ++ x :: y :: B)
    (hxy : e y = (e x).flip) : Hole e s₀ where
  slots := A ++ B
  before := H.before
  after := H.after ++ [⟨A.map e, .cap (e x), B.map e⟩]
  left := H.left
  right := H.right
  isPath_before := H.isPath_before
  isPath_after := IsPath.append (t := (A ++ x :: y :: B).map e) (h ▸ H.isPath_after)
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hxy])

/-- The vertex `v`, whose first slot is `y`, joined along the edge from `x` to `y`. -/
def graft (v : Vertex e) (A : List X) (x y : X) (B C : List X) (h : H.slots = (A ++ [x]) ++ B)
    (hv : v.slots = y :: C) (hxy : e y = (e x).flip) : Hole e s₀ :=
  (H.insert v (A ++ [x]) B h).close A x y (C ++ B) (by simp [insert, hv]) hxy

theorem plug_graft (W : Vertex e) (hW : W.slots = s₀) (v : Vertex e) (A : List X) (x y : X)
    (B C : List X) (h : H.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C)
    (hxy : e y = (e x).flip) :
    ((H.plug W hW).graft v A x y B C h hv hxy).Iso ((H.graft v A x y B C h hv hxy).plug W hW) :=
  Vertex.Iso.of_eq rfl (by simp [graft, insert, close, Vertex.graft, Vertex.insert,
    Vertex.close])

theorem plug_turn (W : Vertex e) (hW : W.slots = s₀) (A B : List X) (h : H.slots = A ++ B) :
    ((H.plug W hW).turn A B h).Iso ((H.turn A B h).plug W hW) :=
  Vertex.Iso.of_eq rfl (by simp [turn, Vertex.turn, Function.comp_def, Slice.whisker])

theorem plug_close (W : Vertex e) (hW : W.slots = s₀) (A : List X) (x y : X) (B : List X)
    (h : H.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip) :
    ((H.plug W hW).close A x y B h hxy).Iso ((H.close A x y B h hxy).plug W hW) :=
  Vertex.Iso.of_eq rfl (by simp [close, Vertex.close])

/-- The hole with new colours, the strands of chosen colours reversed. -/
abbrev redirect (g : κ → κ') (s : κ → Bool) : Hole (redirectEnd g s ∘ e) s₀ where
  slots := H.slots
  before := H.before.map (Slice.redirect g s)
  after := H.after.map (Slice.redirect g s)
  left := H.left.map (redirectEnd g s)
  right := H.right.map (redirectEnd g s)
  isPath_before := by simpa using H.isPath_before.redirect g s
  isPath_after := by simpa using H.isPath_after.redirect g s

theorem redirect_turn (g : κ → κ') (s : κ → Bool) (A B : List X) (h : H.slots = A ++ B) :
    (H.turn A B h).redirect g s = (H.redirect g s).turn A B h := by
  ext1 <;> simp [turn, Function.comp_def, Slice.redirect_whisker,
    map_redirectEnd_dualEnds, map_redirect_cupsWord, map_redirect_capsWord_whisker]

theorem redirect_close (g : κ → κ') (s : κ → Bool) (A : List X) (x y : X) (B : List X)
    (h : H.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip) :
    (H.close A x y B h hxy).redirect g s =
      (H.redirect g s).close A x y B h (by simp [hxy, redirectEnd_flip]) := by
  ext1 <;> simp [close, Slice.redirect_cap]

theorem redirect_graft (g : κ → κ') (s : κ → Bool) (v : Vertex e) (A : List X) (x y : X)
    (B C : List X) (h : H.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C)
    (hxy : e y = (e x).flip) :
    (H.graft v A x y B C h hv hxy).redirect g s =
      (H.redirect g s).graft (v.redirect g s) A x y B C h hv (by simp [hxy, redirectEnd_flip]) := by
  ext1 <;> simp [graft, insert, close, Function.comp_def,
    Slice.redirect_whisker, Slice.redirect_cap]

variable {M : Type*} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M)

/-- The weight of the slices around the hole. -/
abbrev weight : M := ((H.before ++ H.after).map F).prod

variable {F}

theorem weight_turn (hF : IsCrossingWeight F) (A B : List X) (h : H.slots = A ++ B) :
    (H.turn A B h).weight F = H.weight F := by
  simp only [weight, turn, List.map_append, List.prod_append, hF.prod_whisker, hF.prod_cupsWord,
    hF.prod_capsWord, one_mul, mul_one]

theorem weight_graft (hF : IsCrossingWeight F) (v : Vertex e) (A : List X) (x y : X) (B C : List X)
    (h : H.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C) (hxy : e y = (e x).flip) :
    (H.graft v A x y B C h hv hxy).weight F = H.weight F * (v.word.map F).prod := by
  simp only [weight, graft, close, insert, List.map_append, List.prod_append, hF.prod_whisker,
    List.map_singleton, List.prod_singleton, hF.cap, mul_one, mul_assoc]

theorem weight_close (hF : IsCrossingWeight F) (A : List X) (x y : X) (B : List X)
    (h : H.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip) :
    (H.close A x y B h hxy).weight F = H.weight F := by
  simp only [weight, close, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, hF.cap, mul_one]

end Hole

theorem Vertex.prod_turn {M : Type*} [CommMonoid M] {F : Slice κ (NoCoupon κ) → M}
    (hF : IsCrossingWeight F) (v : Vertex e) (A B : List X) (h : v.slots = A ++ B) :
    ((v.turn A B h).word.map F).prod = (v.word.map F).prod := by
  simp only [Vertex.turn, List.map_append, List.prod_append, hF.prod_whisker, hF.prod_cupsWord,
    hF.prod_capsWord, one_mul, mul_one]

variable {G : Edges e}

/-- The partner of a slot that is contracted lies after it on the same vertex or on another one. -/
theorem Contract.cases_of_mem {x : X} {S T : State e} (h : Contract G x S T)
    (hn : (stateSlots S).Nodup) {u : Vertex e} (hu : u.cls ∈ S) (hx : x ∈ u.slots) :
    (∃ A B, u.slots = A ++ B ∧ ∃ C, B ++ A = x :: G.partner x :: C) ∨
      G.partner x ∉ u.slots := by
  cases h with
  | join u' v A B C hu' hv R =>
    refine Or.inr fun hy => cls_ne_of_pair hn (x := x) (by simp [hu']) ?_
    have h₁ : u.cls = v.cls := cls_eq_of_mem hn hu
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hy (by simp [hv])
    exact (Vertex.Rot.isRotated (Quotient.exact h₁)).perm.mem_iff.1 hx
  | close v A B hv R =>
    have h₁ : u.cls = v.cls := cls_eq_of_mem hn hu (Multiset.mem_cons_self _ _) hx (by simp [hv])
    obtain ⟨k, hk⟩ := (Vertex.Rot.isRotated (Quotient.exact h₁)).trans
      (show v.slots ~r (x :: G.partner x :: B) ++ A from hv ▸ List.isRotated_append)
    rw [List.rotate_eq_drop_append_take_mod] at hk
    exact Or.inl ⟨_, _, (List.take_append_drop (k % u.slots.length) _).symm, B ++ A,
      by simpa using hk⟩

theorem stateSlots_map_redirect (g : κ → κ') (s : κ → Bool) (R : Multiset (Vertex e)) :
    stateSlots (R.map fun v => (v.redirect g s).cls) =
      R.bind fun v => (↑v.slots : Multiset X) := by
  simp only [stateSlots, Multiset.bind_map]
  rfl

/-- The value of a good state whose vertex is left open is a hole without slots: filled with
any diagram with the same ends it gives the value, in any colours and directions got colour by
colour. It is enough that the state is good in some colours and directions. -/
theorem Hole.exists_value {s₀ : List X} {κ₀ : Type} (γ : κ → κ₀) (σ : κ → Bool)
    (W₀ : Vertex (redirectEnd γ σ ∘ e)) (h₀ : W₀.slots = s₀) (H : Hole e s₀)
    (R : Multiset (Vertex e))
    (hS : IsGood (G.redirect γ σ)
      (((H.redirect γ σ).plug W₀ h₀).cls ::ₘ R.map fun v => (v.redirect γ σ).cls)) :
    ∃ H' : Hole e s₀, H'.slots = [] ∧
      (∀ {κ' : Type} (g : κ → κ') (s : κ → Bool) (W : Vertex (redirectEnd g s ∘ e))
        (hW : W.slots = s₀), Value (G.redirect g s)
          (((H.redirect g s).plug W hW).cls ::ₘ R.map fun v => (v.redirect g s).cls)
          ((H'.redirect g s).plug W hW).word) ∧
      ∀ {M : Type} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M), IsCrossingWeight F →
        H'.weight F = H.weight F * (R.map fun v => (v.word.map F).prod).prod := by
  generalize hn : (stateSlots
    (((H.redirect γ σ).plug W₀ h₀).cls ::ₘ R.map fun v => (v.redirect γ σ).cls)).card = n
  induction n using Nat.strong_induction_on generalizing H R with
  | _ n ih =>
  subst hn
  set S := ((H.redirect γ σ).plug W₀ h₀).cls ::ₘ R.map fun v => (v.redirect γ σ).cls with hS'
  by_cases h : stateSlots S = 0
  · -- nothing is left to contract
    rw [hS', stateSlots_cons] at h
    obtain ⟨hH, hR⟩ : H.slots = [] ∧ ∀ v ∈ R, v.slots = [] := by
      obtain ⟨h₁, h₂⟩ : (↑H.slots : Multiset X) = 0 ∧
          stateSlots (R.map fun v => (v.redirect γ σ).cls) = 0 :=
        add_eq_zero.1 h
      exact ⟨(Multiset.coe_eq_zero _).1 h₁, fun v hv => List.eq_nil_iff_forall_not_mem.2 fun z hz =>
        Multiset.notMem_zero z (h₂ ▸ mem_stateSlots.2 ⟨v.redirect γ σ, Multiset.mem_map_of_mem _ hv, hz⟩)⟩
    have hQ : IsPath [] (R.toList.flatMap Vertex.word) [] :=
      isPath_flatMap_word fun v hv => hR v (Multiset.mem_toList.1 hv)
    refine ⟨⟨[], H.before, H.after ++ R.toList.flatMap Vertex.word, H.left, H.right,
      H.isPath_before, IsPath.append (by simpa [hH] using H.isPath_after) hQ⟩, rfl,
      fun {κ'} g s W hW => ?_, fun {M} _ F hF => ?_⟩
    · have hv := Value.done (G := G.redirect g s)
        (((H.redirect g s).plug W hW) :: R.toList.map (Vertex.redirect g s))
        (List.forall_mem_cons.2 ⟨hH, fun v hv => by
          obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
          exact hR v' (Multiset.mem_toList.1 hv')⟩)
      convert hv using 1
      · rw [List.map_cons, ← Multiset.cons_coe, List.map_map, ← Multiset.map_coe,
          Multiset.coe_toList]
        rfl
      · simp [Hole.plug, List.flatMap_map, List.map_flatMap]
    · rw [Hole.weight, ← List.append_assoc, List.map_append, List.prod_append]
      refine congrArg (_ * ·) ?_
      have : ∀ l : List (Vertex e),
          ((l.flatMap Vertex.word).map F).prod = (l.map fun v => (v.word.map F).prod).prod :=
        fun l => by induction l <;> simp [*]
      rw [this, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨x, T, hc⟩ := hS.exists_contract h
  -- one contraction, made on the hole and the given vertices themselves
  have step : ∀ {x : X} (H₁ : Hole e s₀) (R₁ : Multiset (Vertex e)),
      (∀ {κ' : Type} (g : κ → κ') (s : κ → Bool) (W : Vertex (redirectEnd g s ∘ e))
        (hW : W.slots = s₀), Contract (G.redirect g s) x
          (((H.redirect g s).plug W hW).cls ::ₘ R.map fun v => (v.redirect g s).cls)
          (((H₁.redirect g s).plug W hW).cls ::ₘ R₁.map fun v => (v.redirect g s).cls)) →
      (∀ {M : Type} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M), IsCrossingWeight F →
        H₁.weight F * (R₁.map fun v => (v.word.map F).prod).prod =
          H.weight F * (R.map fun v => (v.word.map F).prod).prod) →
      ∃ H' : Hole e s₀, H'.slots = [] ∧
        (∀ {κ' : Type} (g : κ → κ') (s : κ → Bool) (W : Vertex (redirectEnd g s ∘ e))
          (hW : W.slots = s₀), Value (G.redirect g s)
            (((H.redirect g s).plug W hW).cls ::ₘ R.map fun v => (v.redirect g s).cls)
            ((H'.redirect g s).plug W hW).word) ∧
        ∀ {M : Type} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M), IsCrossingWeight F →
          H'.weight F = H.weight F * (R.map fun v => (v.word.map F).prod).prod := by
    intro x H₁ R₁ hval hwt
    have hstep := hval γ σ W₀ h₀
    obtain ⟨H', h'slots, h'val, h'wt⟩ := ih _ hstep.card_lt H₁ R₁ (hS.of_contract hstep) rfl
    exact ⟨H', h'slots, fun g s W hW => .step x (hval g s W hW) (h'val g s W hW),
      fun F hF => (h'wt F hF).trans (hwt F hF)⟩
  have hnd := hS.nodup
  have hmem : ∀ z ∈ stateSlots S, z ∉ H.slots → ∃ v R', R = v ::ₘ R' ∧ z ∈ v.slots :=
    fun z hz hzH => by
      rw [hS', stateSlots_cons, stateSlots_map_redirect, Multiset.mem_add, Multiset.mem_bind] at hz
      obtain hz | ⟨v, hv, hz⟩ := hz
      · exact absurd (Multiset.mem_coe.1 hz) hzH
      · obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hv
        exact ⟨v, R', rfl, hz⟩
  -- the slot on the hole, when exactly one end of the edge lies there
  have mixed : ∀ z, z ∈ H.slots → G.partner z ∈ stateSlots S → G.partner z ∉ H.slots →
      ∃ H' : Hole e s₀, H'.slots = [] ∧
        (∀ {κ' : Type} (g : κ → κ') (s : κ → Bool) (W : Vertex (redirectEnd g s ∘ e))
          (hW : W.slots = s₀), Value (G.redirect g s)
            (((H.redirect g s).plug W hW).cls ::ₘ R.map fun v => (v.redirect g s).cls)
            ((H'.redirect g s).plug W hW).word) ∧
        ∀ {M : Type} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M), IsCrossingWeight F →
          H'.weight F = H.weight F * (R.map fun v => (v.word.map F).prod).prod := by
    intro z hz hp hpH
    obtain ⟨v, R', rfl, hzv⟩ := hmem _ hp hpH
    obtain ⟨A, B, hA⟩ := List.append_of_mem hz
    obtain ⟨C, D, hC⟩ := List.append_of_mem hzv
    have hA' : H.slots = (A ++ [z]) ++ B := by simp [hA]
    have hC' : (v.turn C _ hC).slots = G.partner z :: (D ++ C) := rfl
    refine step (x := z) (H.graft (v.turn C _ hC) A z (G.partner z) B (D ++ C) hA' hC' (G.flip z))
      R' (fun g s W hW => ?_) fun F hF => ?_
    · rw [Multiset.map_cons,
        show (v.redirect g s).cls = ((v.turn C _ hC).redirect g s).cls from
          (Quotient.sound (Vertex.rot_turn (v.redirect g s) C _ hC)).trans
            (congrArg Vertex.cls (Vertex.redirect_turn g s v C _ hC).symm),
        Hole.redirect_graft, ← ((H.redirect g s).plug_graft W hW _ A z _ B (D ++ C) hA' hC' _).cls_eq]
      exact Contract.join (G := G.redirect g s) ((H.redirect g s).plug W hW)
        ((v.turn C _ hC).redirect g s) A B (D ++ C) hA' hC' _
    · rw [Hole.weight_graft _ hF, Vertex.prod_turn hF, Multiset.map_cons, Multiset.prod_cons,
        mul_assoc]
  have hxS : x ∈ stateSlots S := hc.stateSlots_eq ▸ Multiset.mem_cons_self _ _
  have hyS : G.partner x ∈ stateSlots S := hS.closed x hxS
  by_cases hxH : x ∈ H.slots
  · rcases hc.cases_of_mem hnd (u := (H.redirect γ σ).plug W₀ h₀) (Multiset.mem_cons_self _ _) hxH with
      ⟨A, B, hA₀, C, hC⟩ | hy
    · -- both ends on the hole
      have hA : H.slots = A ++ B := hA₀
      have hC₁ : (H.turn A B hA).slots = [] ++ x :: G.partner x :: C := hC
      refine step (x := x) ((H.turn A B hA).close [] x (G.partner x) C hC₁ (G.flip x)) R
        (fun g s W hW => ?_) fun F hF => ?_
      · have hj := Contract.close (G := G.redirect g s) (x := x)
          (((H.redirect g s).turn A B hA).plug W hW) [] C hC (R.map fun v => (v.redirect g s).cls)
        rw [show ((H.redirect g s).plug W hW).cls =
            (((H.redirect g s).turn A B hA).plug W hW).cls from
          (Quotient.sound (Vertex.rot_turn ((H.redirect g s).plug W hW) A B hA)).trans
            ((H.redirect g s).plug_turn W hW A B hA).cls_eq]
        convert hj using 2
        rw [Hole.redirect_close]
        simp only [Hole.redirect_turn]
        exact (((H.redirect g s).turn A B hA).plug_close W hW _ _ _ _ _ _).cls_eq.symm
      · rw [Hole.weight_close _ hF, Hole.weight_turn _ hF]
    · exact mixed x hxH hyS hy
  by_cases hyH : G.partner x ∈ H.slots
  · exact mixed _ hyH (by rwa [G.partner_partner]) (by rwa [G.partner_partner])
  -- both ends off the hole
  obtain ⟨u, R', rfl, hxu⟩ := hmem x hxS hxH
  rcases hc.cases_of_mem hnd (u := u.redirect γ σ) (by simp [hS']) hxu with ⟨A, B, hA, C, hC⟩ | hy
  · have hC₁ : (u.turn A B hA).slots = [] ++ x :: G.partner x :: C := hC
    refine step (x := x) H ((u.turn A B hA).close [] x (G.partner x) C hC₁ (G.flip x) ::ₘ R')
      (fun g s W hW => ?_) fun F hF => ?_
    · rw [Multiset.map_cons, Multiset.map_cons,
        show (u.redirect g s).cls = ((u.redirect g s).turn A B hA).cls from
          Quotient.sound (Vertex.rot_turn (u.redirect g s) A B hA)]
      simp only [Vertex.redirect_close, Vertex.redirect_turn]
      exact (Contract.close (G := G.redirect g s) ((u.redirect g s).turn A B hA) [] C hC _).cons _
    · rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      congr 2
      rw [← Vertex.prod_turn hF u A B hA]
      simp [Vertex.close, hF.cap]
  · obtain ⟨v, R'', rfl, hyv⟩ : ∃ v R'', R' = v ::ₘ R'' ∧ G.partner x ∈ v.slots := by
      rw [hS', stateSlots_cons, Multiset.map_cons, stateSlots_cons, stateSlots_map_redirect,
        Multiset.mem_add, Multiset.mem_add, Multiset.mem_bind] at hyS
      obtain h₁ | h₁ | ⟨v, hv, h₁⟩ := hyS
      · exact absurd (Multiset.mem_coe.1 h₁) hyH
      · exact absurd (Multiset.mem_coe.1 h₁) hy
      · obtain ⟨R'', rfl⟩ := Multiset.exists_cons_of_mem hv
        exact ⟨v, R'', rfl, h₁⟩
    obtain ⟨A, B, hA⟩ := List.append_of_mem hxu
    obtain ⟨C, D, hC⟩ := List.append_of_mem hyv
    have hA' : u.slots = (A ++ [x]) ++ B := by simp [hA]
    refine step (x := x) H (u.graft (v.turn C _ hC) A x (G.partner x) B (D ++ C) hA'
      (by simp [Vertex.turn]) (G.flip x) ::ₘ R'') (fun g s W hW => ?_) fun F hF => ?_
    · rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        show (v.redirect g s).cls = ((v.redirect g s).turn C _ hC).cls from
          Quotient.sound (Vertex.rot_turn (v.redirect g s) C _ hC)]
      simp only [Vertex.redirect_graft, Vertex.redirect_turn]
      exact (Contract.join (G := G.redirect g s) (u.redirect g s)
        ((v.redirect g s).turn C _ hC) A B (D ++ C) hA' _ _).cons _
    · rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc (u.word.map F).prod]
      congr 2
      rw [← Vertex.prod_turn hF v C _ hC]
      simp [Vertex.graft, Vertex.close, Vertex.insert, hF.cap, hF.whisker, Function.comp_def]

/-- The value of a good state around one of its vertices: one hole that serves for every diagram
with that vertex's ends, in any colours and directions got colour by colour. -/
theorem exists_hole {κ₀ : Type} (γ : κ → κ₀) (σ : κ → Bool) (W₀ : Vertex (redirectEnd γ σ ∘ e))
    (R : Multiset (Vertex e))
    (hS : IsGood (G.redirect γ σ) (W₀.cls ::ₘ R.map fun v => (v.redirect γ σ).cls)) :
    ∃ H : Hole e W₀.slots, H.slots = [] ∧
      (∀ {κ' : Type} (g : κ → κ') (s : κ → Bool) (W : Vertex (redirectEnd g s ∘ e))
        (hW : W.slots = W₀.slots), Value (G.redirect g s)
          (W.cls ::ₘ R.map fun v => (v.redirect g s).cls) ((H.redirect g s).plug W hW).word) ∧
      ∀ {M : Type} [CommMonoid M] (F : Slice κ (NoCoupon κ) → M), IsCrossingWeight F →
        H.weight F = (R.map fun v => (v.word.map F).prod).prod := by
  have hb : ∀ {κ' : Type} (g : κ → κ') (s : κ → Bool),
      (Hole.bare e W₀.slots).redirect g s = Hole.bare (redirectEnd g s ∘ e) W₀.slots :=
    fun g s => by ext1 <;> simp [Hole.bare]
  obtain ⟨H, h₁, h₂, h₃⟩ := Hole.exists_value γ σ W₀ rfl (Hole.bare e W₀.slots) R
    (by rwa [hb, (Hole.plug_bare W₀ rfl).cls_eq])
  refine ⟨H, h₁, fun g s W hW => ?_, fun F hF => ?_⟩
  · simpa [hb, (Hole.plug_bare W hW).cls_eq] using h₂ g s W hW
  · simpa [Hole.weight, Hole.bare] using h₃ F hF

end CodeValue

end Canon
