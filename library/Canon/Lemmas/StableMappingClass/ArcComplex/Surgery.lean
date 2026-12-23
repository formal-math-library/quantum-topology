/-
Surgery of a chord system along a fixed chord, at the crossing nearest one of its ends.
-/
import Canon.Lemmas.StableMappingClass.Chord.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Surgery of chord systems

Let `ab` be a chord that crosses none of its translates and `E` a system.  The chords of `E` that
cross `ab` do not cross one another, so if there are finitely many, one is nearest to `a`; call it
`xy`.  Both chords `xa` and `ya` then cross neither `E` nor their own translates, fewer translates
of them cross `ab`, and adjoining them does not move the nearest crossing.

## Main definitions

* `IsNearest E a b x y`: `xy` is the chord of `E` crossing `ab` nearest to `a`.
* `crossers H a b x y`: the group elements taking `xy` to a chord crossing `ab`.

## Main results

* `IsNearest.not_crosses_of_mem`, `IsNearest.not_linked_translate`: the new chord is admissible.
* `IsNearest.crossers_ssubset`: it has strictly fewer crossings.
* `IsNearest.union_orbit`: it does not move the nearest crossing.
* `exists_isNearest`: a nearest crossing exists.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E E' : Set (Sym2 P)} {a b x y : P}

/-- The chord `xy` of `E` crosses `ab`, and every other chord of `E` that crosses `ab` lies on
the side of `xy` away from `a`. -/
def IsNearest (E : Set (Sym2 P)) (a b x y : P) : Prop :=
  s(x, y) ∈ E ∧ Linked a b x y ∧
    ∀ p q, s(p, q) ∈ E → Linked a b p q → p = x ∨ p = y ∨ Linked x y a p

/-- The elements of `H` that take the chord `xy` to a chord crossing `ab`. -/
def crossers (H : Subgroup π) (a b x y : P) : Set π :=
  {g | g ∈ H ∧ Linked a b (g • x) (g • y)}

/-! ### Configurations of points -/

/-- A chord that does not cross `xy`, and lies beyond it whenever it crosses `ab`, does not cross
`xa`. -/
private theorem not_linked_aux {a b x y p q : P} (h : Linked a b x y) (h₁ : ¬Linked x y p q)
    (h₂ : Linked a b p q → p = x ∨ p = y ∨ Linked x y a p)
    (h₃ : Linked a b p q → q = x ∨ q = y ∨ Linked x y a q) : ¬Linked x a p q := by
  grind (splits := 100) [Between, Linked]

/-- Two crossing chords, each beyond the other, are equal. -/
private theorem unique_aux {a b x y p q : P} (h : Linked a b x y) (h' : Linked a b p q)
    (h₁ : p = x ∨ p = y ∨ Linked x y a p) (h₂ : q = x ∨ q = y ∨ Linked x y a q)
    (h₃ : x = p ∨ x = q ∨ Linked p q a x) (h₄ : y = p ∨ y = q ∨ Linked p q a y) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  grind (splits := 100) [Between, Linked]

/-- A translate `XA` of a new chord that crosses `ab` lies beyond the nearest crossing. -/
private theorem far_orbit_aux {a b x y A X Y : P} (h : Linked a b x y) (h₁ : Linked a b X A)
    (h₂ : Linked a b X Y) (h₃ : X = x ∨ X = y ∨ Linked x y a X) (h₄ : ¬Linked x y X Y)
    (h₅ : ¬Linked x y X A) (h₆ : ¬Linked x a X A) (h₇ : X = x → A = a) :
    (X = x ∨ X = y ∨ Linked x y a X) ∧ (A = x ∨ A = y ∨ Linked x y a A) := by
  refine ⟨h₃, ?_⟩
  grind (splits := 100) [Between, Linked]

/-- The position of a point in the linear order that starts at `a`. -/
private def cutKey (a p : P) : Lex (Bool × P) :=
  toLex (decide (p < a), p)

/-- Cutting open elsewhere gives the same cyclic order. -/
private theorem between_cutKey (a p q r : P) :
    Between (cutKey a p) (cutKey a q) (cutKey a r) ↔ Between p q r := by
  simp only [Between, cutKey, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
  grind

/-- Cutting open elsewhere gives the same linking. -/
private theorem linked_cutKey (a p q r s : P) :
    Linked (cutKey a p) (cutKey a q) (cutKey a r) (cutKey a s) ↔ Linked p q r s := by
  simp only [Linked, between_cutKey]

/-- The point at which the order is cut open comes first. -/
private theorem cutKey_le (a p : P) : cutKey a a ≤ cutKey a p := by
  simp only [cutKey, Prod.Lex.toLex_le_toLex, Bool.lt_iff]
  grind

/-- Cutting open elsewhere loses no point. -/
private theorem cutKey_inj {a p q : P} : cutKey a p = cutKey a q ↔ p = q :=
  ⟨fun h => congrArg Prod.snd (congrArg ofLex h), fun h => h ▸ rfl⟩

/-- A crossing chord that is not before the first one lies beyond it; the order starts at `a`. -/
private theorem far_of_min {α : Type*} {f : α → P} {a b x y p q : α} (h : ∀ z, f a ≤ f z)
    (h₁ : Linked (f a) (f b) (f x) (f y)) (h₂ : Between (f a) (f x) (f b))
    (h₃ : ¬Linked (f x) (f y) (f p) (f q)) (h₄ : Linked (f a) (f b) (f p) (f q))
    (k₁ : Between (f a) (f p) (f b) → f x < f p ∨ f x = f p ∧ f q ≤ f y)
    (k₂ : Between (f a) (f q) (f b) → f x < f q ∨ f x = f q ∧ f p ≤ f y) :
    f p = f x ∨ f p = f y ∨ Linked (f x) (f y) (f a) (f p) := by
  have := h b
  have := h x
  have := h y
  have := h p
  have := h q
  grind (splits := 60) [Between, Linked]

/-- If `XY` is beyond `xy`, seen along its own chord `AB`, then `XA` does not cross `xa`; the
order starts at `a`. -/
private theorem not_linked_translate_bot {a b x y A B X Y : P}
    (h : ∀ p, p ∈ [a, b, x, y, A, B, X, Y] → a ≤ p)
    (h₀ : Linked a b x y) (h₁ : ¬Linked a b A B) (h₂ : ¬Linked x a X Y)
    (o : Between a x b ∧ Between b y a → Between A X B ∧ Between B Y A)
    (o' : Between a y b ∧ Between b x a → Between A Y B ∧ Between B X A)
    (h₃ : Linked A B x y → x = X ∨ x = Y ∨ Linked X Y A x)
    (h₄ : Linked A B x y → y = X ∨ y = Y ∨ Linked X Y A y) : ¬Linked x a X A := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨-, hb, hx, hy, hA, hB, hX, hY⟩ := h
  intro hl
  have hu : (a < x ∧ x < b ∧ b < y) ∨ (a < y ∧ y < b ∧ b < x) := by grind [Between, Linked]
  have hv : (a < X ∧ X < x ∧ x < A) ∨ (a < A ∧ A < x ∧ x < X) := by grind [Between, Linked]
  rcases hu with ⟨u₁, u₂, u₃⟩ | ⟨u₁, u₂, u₃⟩
  · obtain ⟨o₁, o₂⟩ := o ⟨by grind [Between], by grind [Between]⟩
    clear o o' h₀ hl
    rcases hv with ⟨v₁, v₂, v₃⟩ | ⟨v₁, v₂, v₃⟩ <;> grind (splits := 60) [Between, Linked]
  · obtain ⟨o₁, o₂⟩ := o' ⟨by grind [Between], by grind [Between]⟩
    clear o o' h₀ hl
    rcases hv with ⟨v₁, v₂, v₃⟩ | ⟨v₁, v₂, v₃⟩ <;> grind (splits := 60) [Between, Linked]

/-- If `XY` is beyond `xy`, seen along its own chord `AB`, then `XA` does not cross `xa`. -/
private theorem not_linked_translate_aux {a b x y A B X Y : P} (h₀ : Linked a b x y)
    (h₁ : ¬Linked a b A B) (h₂ : ¬Linked x a X Y)
    (o : Between a x b ∧ Between b y a → Between A X B ∧ Between B Y A)
    (o' : Between a y b ∧ Between b x a → Between A Y B ∧ Between B X A)
    (h₃ : Linked A B x y → x = X ∨ x = Y ∨ Linked X Y A x)
    (h₄ : Linked A B x y → y = X ∨ y = Y ∨ Linked X Y A y) : ¬Linked x a X A := by
  rw [← linked_cutKey a x a X A]
  refine not_linked_translate_bot (b := cutKey a b) (y := cutKey a y) (B := cutKey a B)
    (Y := cutKey a Y) (fun p hp => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e | e | e | e | e | e | e <;> rw [e] <;> exact cutKey_le a _
  all_goals simp only [linked_cutKey, between_cutKey, cutKey_inj]
  all_goals assumption

namespace IsNearest

/-- The condition does not depend on the order of the ends of the nearest chord. -/
theorem symm (h : IsNearest E a b x y) : IsNearest E a b y x := by
  refine ⟨Sym2.eq_swap ▸ h.1, linked_swap_right.mpr h.2.1, fun p q hpq hl => ?_⟩
  rcases h.2.2 p q hpq hl with e | e | e
  exacts [.inr (.inl e), .inl e, .inr (.inr (linked_swap_left.mpr e))]

/-- A nearest chord stays nearest in a smaller family that still contains it. -/
theorem mono (h : IsNearest E a b x y) (hsub : E' ⊆ E) (hmem : s(x, y) ∈ E') :
    IsNearest E' a b x y :=
  ⟨hmem, h.2.1, fun p q hpq => h.2.2 p q (hsub hpq)⟩

/-- The nearest chord is unique. -/
theorem unique (h : IsNearest E a b x y) {x' y' : P} (h' : IsNearest E a b x' y') :
    s(x, y) = s(x', y') := by
  have h1 := h.2.2 x' y' h'.1 h'.2.1
  have h2 := h.2.2 y' x' (Sym2.eq_swap ▸ h'.1) (linked_swap_right.mpr h'.2.1)
  have h3 := h'.2.2 x y h.1 h.2.1
  have h4 := h'.2.2 y x (Sym2.eq_swap ▸ h.1) (linked_swap_right.mpr h.2.1)
  have h5 := h.2.1
  have h6 := h'.2.1
  rw [Sym2.eq_iff]
  exact unique_aux h5 h6 h1 h2 h3 h4

variable (h : IsNearest E a b x y)

include h

/-- No chord of the system crosses the chord from an end of the nearest crossing to `a`. -/
theorem not_linked_of_mem (hE : IsSystem H Q E) {p q : P} (hpq : s(p, q) ∈ E) :
    ¬Linked x a p q := by
  exact not_linked_aux h.2.1 (hE.not_linked h.1 hpq) (h.2.2 p q hpq)
    fun k => h.2.2 q p (Sym2.eq_swap ▸ hpq) (linked_swap_right.mpr k)

/-- No chord of the system crosses the new chord. -/
theorem not_crosses_of_mem (hE : IsSystem H Q E) {c : Sym2 P} (hc : c ∈ E) :
    ¬Crosses s(x, a) c := by
  induction c using Sym2.ind with
  | h p q => rw [crosses_mk]; exact h.not_linked_of_mem hE hc

/-- A chord of `E` that crosses `ab` crosses, when its translate does, on the far side. -/
theorem far_smul (hA : IsActing H Q) (hE : IsSystem H Q E) (ha : a ∈ Q) (hb : b ∈ Q)
    {p q : P} (hpq : s(p, q) ∈ E) {g : π} (hg : g ∈ H)
    (hl : Linked (g • a) (g • b) p q) :
    p = g • x ∨ p = g • y ∨ Linked (g • x) (g • y) (g • a) p := by
  have hp : g⁻¹ • p ∈ Q := hA.smul_mem _ (H.inv_mem hg) p (hE.mem p q hpq)
  have hq : g⁻¹ • q ∈ Q := hA.smul_mem _ (H.inv_mem hg) q (hE.mem_right hpq)
  have hx : x ∈ Q := hE.mem x y h.1
  have hy : y ∈ Q := hE.mem_right h.1
  have hpq' : s(g⁻¹ • p, g⁻¹ • q) ∈ E := hE.translate_mem _ (H.inv_mem hg) _ hpq
  have key := hA.linked_smul_iff hg ha hb hp hq
  rw [smul_inv_smul, smul_inv_smul] at key
  rcases h.2.2 _ _ hpq' (key.mp hl) with e | e | e
  · exact .inl (by rw [← e, smul_inv_smul])
  · exact .inr (.inl (by rw [← e, smul_inv_smul]))
  · refine .inr (.inr ?_)
    simpa using (hA.linked_smul_iff hg hx hy ha hp).mpr e

/-- The new chord crosses none of its translates. -/
theorem not_linked_translate (hA : IsActing H Q) (hE : IsSystem H Q E) (ha : a ∈ Q) (hb : b ∈ Q)
    (hsimple : ∀ g ∈ H, ¬Linked a b (g • a) (g • b)) {g : π} (hg : g ∈ H) :
    ¬Linked x a (g • x) (g • a) := by
  intro hl
  have hx : x ∈ Q := hE.mem x y h.1
  have hy : y ∈ Q := hE.mem_right h.1
  have hv : s(g • x, g • y) ∈ E := hE.translate_mem g hg _ h.1
  have hT := h.not_linked_of_mem hE hv
  have hs := hsimple g hg
  have hab := h.2.1
  have hB1 := hA.between_smul_iff hg ha hx hb
  have hf1 := h.far_smul hA hE ha hb h.1 hg
  have hf2 := fun k => h.far_smul hA hE ha hb (p := y) (q := x) (Sym2.eq_swap ▸ h.1) hg
    (linked_swap_right.mpr k)
  exact not_linked_translate_aux hab hs hT
    (fun k => ⟨hB1.mpr k.1, hA.between_smul g hg b hb y hy a ha k.2⟩)
    (fun k => ⟨hA.between_smul g hg a ha y hy b hb k.1, hA.between_smul g hg b hb x hx a ha k.2⟩)
    hf1 hf2 hl

/-- The translates of the new chord that cross `ab` come from translates of the old one. -/
theorem crossers_subset (hA : IsActing H Q) (hE : IsSystem H Q E) (ha : a ∈ Q) (hb : b ∈ Q)
    (hsimple : ∀ g ∈ H, ¬Linked a b (g • a) (g • b)) :
    crossers H a b x a ⊆ crossers H a b x y := by
  rintro g ⟨hg, hl⟩
  refine ⟨hg, ?_⟩
  have hk := H.inv_mem hg
  have hka := hA.smul_mem _ hk a ha
  have hkb := hA.smul_mem _ hk b hb
  have hx : x ∈ Q := hE.mem x y h.1
  have hy : y ∈ Q := hE.mem_right h.1
  have e1 := hA.linked_smul_iff hg hka hkb hx ha
  have e2 := hA.linked_smul_iff hg hka hkb hx hy
  rw [smul_inv_smul, smul_inv_smul] at e1 e2
  rw [e2]
  have hs := hsimple g⁻¹ hk
  have hab := h.2.1
  have hl' := e1.mp hl
  grind [Between, Linked]

/-- The new chord has strictly fewer translates crossing `ab` than the old one. -/
theorem crossers_ssubset (hA : IsActing H Q) (hE : IsSystem H Q E) (ha : a ∈ Q) (hb : b ∈ Q)
    (hsimple : ∀ g ∈ H, ¬Linked a b (g • a) (g • b)) :
    crossers H a b x a ⊂ crossers H a b x y := by
  refine (Set.ssubset_iff_of_subset (h.crossers_subset hA hE ha hb hsimple)).mpr
    ⟨1, ⟨H.one_mem, by simpa using h.2.1⟩, fun k => ?_⟩
  have := k.2
  grind [Between, Linked, one_smul]

/-- Adjoining the translates of the new chord leaves the nearest crossing in place. -/
theorem union_orbit (hA : IsActing H Q) (hE : IsSystem H Q E) (ha : a ∈ Q) (hb : b ∈ Q)
    (hsimple : ∀ g ∈ H, ¬Linked a b (g • a) (g • b)) :
    IsNearest (E ∪ {c | ∃ g ∈ H, translate g s(x, a) = c}) a b x y := by
  refine ⟨.inl h.1, h.2.1, fun p q hpq hl => ?_⟩
  rcases hpq with hpq | ⟨g, hg, hpq⟩
  · exact h.2.2 p q hpq hl
  have hx : x ∈ Q := hE.mem x y h.1
  have hl' : Linked a b (g • x) (g • a) := by
    rcases Sym2.eq_iff.mp hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only at e1 e2 <;> rw [e1, e2]
    · exact hl
    · exact linked_swap_right.mpr hl
  have hold := (h.crossers_subset hA hE ha hb hsimple ⟨hg, hl'⟩).2
  have hv : s(g • x, g • y) ∈ E := hE.translate_mem g hg _ h.1
  have hfar := h.2.2 _ _ hv hold
  have hfix : g • x = x → g • a = a := fun e => by
    rw [hA.eq_one_of_smul_eq g hg x hx e, one_smul]
  have hs := h.not_linked_translate hA hE ha hb hsimple hg
  have hT : ¬Linked x y (g • x) (g • a) := by
    intro k
    have hk := H.inv_mem hg
    have hy : y ∈ Q := hE.mem_right h.1
    have e := hA.linked_smul_iff hg (hA.smul_mem _ hk x hx) (hA.smul_mem _ hk y hy) hx ha
    rw [smul_inv_smul, smul_inv_smul] at e
    exact h.not_linked_of_mem hE (hE.translate_mem _ hk _ h.1) (linked_comm.mp (e.mp k))
  have hab := h.2.1
  rcases Sym2.eq_iff.mp hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact e1 ▸ (far_orbit_aux hab hl' hold hfar (hE.not_linked h.1 hv) hT hs hfix).1
  · exact e2 ▸ (far_orbit_aux hab hl' hold hfar (hE.not_linked h.1 hv) hT hs hfix).2

end IsNearest

/-- If a system has crossings with `ab`, and only finitely many, one of them is nearest to `a`. -/
theorem exists_isNearest (hE : IsSystem H Q E) (hfin : {c ∈ E | Crosses c s(a, b)}.Finite)
    {p q : P} (hpq : s(p, q) ∈ E) (hl : Linked a b p q) :
    ∃ x y, IsNearest E a b x y ∧ Between a x b := by
  classical
  set S : Set (P × P) := {w | s(w.1, w.2) ∈ E ∧ Linked a b w.1 w.2 ∧ Between a w.1 b} with hS
  have hSfin : S.Finite := by
    let ends : Sym2 P → Set P := fun c => {z | z ∈ c}
    have hends : (⋃ c ∈ {c ∈ E | Crosses c s(a, b)}, ends c).Finite :=
      hfin.biUnion fun c _ => by
        induction c using Sym2.ind with
        | h u v =>
          exact ((Set.finite_singleton v).insert u).subset fun z hz => by simpa [ends] using hz
    refine (hends.prod hends).subset fun w hw => ⟨?_, ?_⟩ <;>
      refine Set.mem_biUnion (x := s(w.1, w.2)) ⟨hw.1, crosses_mk.mpr (linked_comm.mp hw.2.1)⟩ ?_
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  have hne : hSfin.toFinset.Nonempty := by
    have hl' := hl
    rcases hl with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨(p, q), hSfin.mem_toFinset.mpr ⟨hpq, hl', h1⟩⟩
    · exact ⟨(q, p), hSfin.mem_toFinset.mpr
        ⟨Sym2.eq_swap ▸ hpq, linked_swap_right.mpr hl', h1⟩⟩
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := Finset.exists_min_image hSfin.toFinset
    (fun w => toLex (cutKey a w.1, OrderDual.toDual (cutKey a w.2))) hne
  obtain ⟨hxyE, hxyl, hxb⟩ := hSfin.mem_toFinset.mp hxy
  refine ⟨x, y, ⟨hxyE, hxyl, fun p q hpq hl => ?_⟩, hxb⟩
  have hn : ¬Linked x y p q := hE.not_linked hxyE hpq
  have k1 : Between a p b → toLex (cutKey a x, OrderDual.toDual (cutKey a y)) ≤
      toLex (cutKey a p, OrderDual.toDual (cutKey a q)) := fun k =>
    hmin (p, q) (hSfin.mem_toFinset.mpr ⟨hpq, hl, k⟩)
  have k2 : Between a q b → toLex (cutKey a x, OrderDual.toDual (cutKey a y)) ≤
      toLex (cutKey a q, OrderDual.toDual (cutKey a p)) := fun k =>
    hmin (q, p) (hSfin.mem_toFinset.mpr ⟨Sym2.eq_swap ▸ hpq, linked_swap_right.mpr hl, k⟩)
  rw [← cutKey_inj (a := a), ← cutKey_inj (a := a) (q := y), ← linked_cutKey a x y a p]
  rw [← linked_cutKey a x y p q] at hn
  rw [← linked_cutKey a a b p q] at hl
  rw [← linked_cutKey a a b x y] at hxyl
  rw [← between_cutKey a a p b] at k1
  rw [← between_cutKey a a q b] at k2
  rw [← between_cutKey a a x b] at hxb
  simp only [Prod.Lex.toLex_le_toLex, OrderDual.toDual_le_toDual] at k1 k2
  exact far_of_min (cutKey_le a) hxyl hxb hn hl k1 k2

end StableMappingClass.Chord
