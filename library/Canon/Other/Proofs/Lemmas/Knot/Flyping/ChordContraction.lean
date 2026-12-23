import Canon.Other.Proofs.Lemmas.Knot.Flyping.ChordCount
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Subdivision

/-!
# Deleting and joining chords that do not cross

The ends of the chords are ordered round the discs by a permutation `σ` and matched by an
involution `m`. The chords do not cross when the cycles of `σ * m` number as many as those of `σ`
and the chords together. This is kept when chords are deleted, and when two ends that follow each
other once those are deleted are joined, so that the chords at them become one.

## Main results

* `Canon.Flyping.two_mul_classCount_contract`: contraction keeps chords from crossing.
* `Canon.Flyping.classCount_cut_add`: counting gaps or counting ends of chords comes to the same.
-/

namespace Canon.Flyping

open Relation Function

variable {ι κ P : Type}

/-- There are at most as many pieces as discs and chords. -/
theorem two_mul_classCount_mul_le [Finite ι] (σ : Equiv.Perm ι) {m : Equiv.Perm ι}
    (hinv : ∀ p, m (m p) = p) (hne : ∀ p, m p ≠ p) :
    2 * classCount (fun a b => (σ * m) a = b) ≤
      Nat.card ι + 2 * classCount (fun a b => σ a = b) :=
  two_mul_classCount_cut_le (σ := σ) (τ := σ * m) (pos := id) (m := m) (fun _ => rfl)
    (fun g hg => absurd rfl (hg g)) hinv hne

/-- Along a permutation the points between two placed points that are placed themselves are
those between them along the first return. -/
theorem exists_iterate_between {τ : Equiv.Perm P} {f : κ → P} {g : Equiv.Perm κ}
    (h : IsFirstReturn τ f g) {n : ℕ} {x y : κ} (hn0 : 0 < n) (hn : τ^[n] (f x) = f y) :
    ∃ l, 0 < l ∧ g^[l] x = y ∧
      ∀ i, 0 < i → i < l → ∃ j, 0 < j ∧ j < n ∧ τ^[j] (f x) = f (g^[i] x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate x
    rcases lt_trichotomy k n with hkn | rfl | hkn
    · obtain ⟨l, hl, hl', hli⟩ := ih (n - k) (by omega) (x := g x) (by omega)
        (by rw [← hk', ← iterate_add_apply, Nat.sub_add_cancel hkn.le, hn])
      refine ⟨l + 1, by omega, by rwa [iterate_succ_apply], fun i hi hi' => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact ⟨k, hk, hkn, hk'⟩
      · obtain ⟨j, hj0, hjn, hj'⟩ := hli i hi0 (by omega)
        refine ⟨j + k, by omega, by omega, ?_⟩
        rw [iterate_add_apply, hk', hj', ← iterate_succ_apply]
    · exact ⟨1, one_pos, h.injective (hk'.symm.trans hn), fun i hi hi' => by omega⟩
    · exact absurd ⟨y, hn.symm⟩ (hj n hn0 hkn)

/-- The cycles through placed points are those of the first return. -/
theorem eqvGen_of_isFirstReturn [Finite κ] [Finite P] {τ : Equiv.Perm P} {f : κ → P}
    {g : Equiv.Perm κ} (h : IsFirstReturn τ f g) (x y : κ) :
    EqvGen (fun a b => τ a = b) (f x) (f y) ↔ EqvGen (fun a b => g a = b) x y := by
  have key : ∀ {α : Type} [Finite α] (e : Equiv.Perm α) (a b : α),
      EqvGen (fun a b => e a = b) a b ↔ e.SameCycle a b := fun {α} _ e a b => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h with
      | rel a b hab => exact hab ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      | refl => exact .refl _ _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => exact .refl _
      | succ n ih => exact ih.trans _ _ _ (.rel _ _ (by rw [pow_succ', Equiv.Perm.mul_apply]))
  rw [key, key, h.sameCycle_iff]

/-- The classes that avoid the placed points. -/
abbrev Free (τ : Equiv.Perm P) (f : κ → P) : Type :=
  {q : Quotient (EqvGen.setoid fun a b => τ a = b) // ∀ x, Quotient.mk _ (f x) ≠ q}

/-- The cycles of a permutation are those of a first return and those without placed points. -/
theorem classCount_eq_add_free [Finite κ] [Finite P] {τ : Equiv.Perm P} {f : κ → P}
    {g : Equiv.Perm κ} (h : IsFirstReturn τ f g) :
    classCount (fun a b => τ a = b) =
      classCount (fun a b => g a = b) + Nat.card (Free τ f) := by
  classical
  let Qτ := Quotient (EqvGen.setoid fun a b => τ a = b)
  let i : Quotient (EqvGen.setoid fun a b => g a = b) → Qτ :=
    Quotient.lift (fun x => Quotient.mk _ (f x))
      fun a b hab => Quotient.sound ((eqvGen_of_isFirstReturn h a b).2 hab)
  rw [classCount, classCount, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim i Subtype.val) ⟨?_, fun q => ?_⟩).symm
  · rintro (a | a) (b | b) hab
    · induction a using Quotient.ind with
      | _ a => induction b using Quotient.ind with
        | _ b => exact congrArg _ (Quotient.sound ((eqvGen_of_isFirstReturn h a b).1
            (Quotient.exact hab)))
    · induction a using Quotient.ind with
      | _ a => exact absurd hab (b.2 a)
    · induction b using Quotient.ind with
      | _ b => exact absurd hab.symm (a.2 b)
    · exact congrArg _ (Subtype.ext hab)
  · by_cases hq : ∃ x, Quotient.mk _ (f x) = q
    · obtain ⟨x, rfl⟩ := hq
      exact ⟨.inl (Quotient.mk _ x), rfl⟩
    · push Not at hq
      exact ⟨.inr ⟨q, hq⟩, rfl⟩

variable {σ m : Equiv.Perm ι}

/-- Removing two ends loses at most one piece, and one more for a disc without other ends, when
the steps left stay in the pieces joined by one link. -/
private theorem noCross_remove [Finite ι] {x y : ι} (hxy : x ≠ y)
    (htight : Nat.card ι + 2 * classCount (fun a b => σ a = b) ≤
      2 * classCount fun a b => (σ * m) a = b)
    {σ₁ m₁ : Equiv.Perm {p // p ≠ x ∧ p ≠ y}} (hσ₁ : IsFirstReturn σ Subtype.val σ₁)
    (hm₁ : ∀ p, m₁ (m₁ p) = p) (hne₁ : ∀ p, m₁ p ≠ p) {u v : ι}
    (hstep : ∀ q, EqvGen (fun a b => (σ * m) a = b ∨ (a = u ∧ b = v)) q.1 (σ₁ (m₁ q)).1)
    (hout : (∀ z, ∃ q : {p // p ≠ x ∧ p ≠ y},
        EqvGen (fun a b => (σ * m) a = b ∨ (a = u ∧ b = v)) z q.1) ∨
      (σ x ∈ ({x, y} : Set ι) ∧ σ y ∈ ({x, y} : Set ι) ∧
        EqvGen (fun a b => (σ * m) a = b ∨ (a = u ∧ b = v)) x y ∧ ∀ z, z ≠ x → z ≠ y →
        ∃ q : {p // p ≠ x ∧ p ≠ y},
          EqvGen (fun a b => (σ * m) a = b ∨ (a = u ∧ b = v)) z q.1)) :
    2 * classCount (fun a b => (σ₁ * m₁) a = b) =
      Nat.card {p // p ≠ x ∧ p ≠ y} + 2 * classCount (fun a b => σ₁ a = b) := by
  classical
  refine le_antisymm (two_mul_classCount_mul_le σ₁ hm₁ hne₁) ?_
  set r := fun a b => (σ * m) a = b ∨ (a = u ∧ b = v)
  let Qr := Quotient (EqvGen.setoid r)
  have hle : classCount (fun a b => (σ * m) a = b) ≤ classCount r + 1 := by
    -- one link joins at most two classes
    let Qτ := Quotient (EqvGen.setoid fun a b => (σ * m) a = b)
    let key : Qτ → Qr ⊕ Unit := fun q =>
      if q = Quotient.mk _ v then .inr () else .inl (Quotient.liftOn q (fun a => Quotient.mk _ a)
        fun a b hab => Quotient.sound (hab.mono fun _ _ h => .inl h))
    have hkey : Injective key := by
      intro a b hab
      by_cases ha : a = Quotient.mk _ v <;> by_cases hb : b = Quotient.mk _ v <;>
        simp only [key, ha, hb, if_true, if_false, reduceCtorEq] at hab ⊢
      induction a using Quotient.ind with
      | _ a => induction b using Quotient.ind with
        | _ b =>
          let R : ι → Qτ := fun z =>
            if Quotient.mk _ z = (Quotient.mk _ v : Qτ) then Quotient.mk _ u else Quotient.mk _ z
          have hR : ∀ z w, EqvGen r z w → R z = R w := by
            intro z w hzw
            induction hzw with
            | rel z w hzw =>
              rcases hzw with h | ⟨rfl, rfl⟩
              · have e : (Quotient.mk _ z : Qτ) = Quotient.mk _ w := Quotient.sound (.rel _ _ h)
                simp only [R, e]
              · simp only [R]
                split_ifs <;> rfl
            | refl => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
          have e := hR a b (Quotient.exact (Sum.inl_injective hab))
          simp only [R] at e
          rwa [if_neg ha, if_neg hb] at e
    exact (Nat.card_le_card_of_injective key hkey).trans_eq
      (by rw [Nat.card_sum]; simp [classCount, Qr])
  have hcard : Nat.card ι = Nat.card {p // p ≠ x ∧ p ≠ y} + 2 := by
    have := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h : Finset.univ.filter (fun p => p ≠ x ∧ p ≠ y) = Finset.univ \ {x, y} := by
      ext; simp [not_or]
    rw [h, Finset.card_univ_sdiff, Finset.card_pair hxy]
    have := Finset.card_le_univ {x, y}
    rw [Finset.card_pair hxy] at this
    omega
  let F : Quotient (EqvGen.setoid fun a b => (σ₁ * m₁) a = b) → Qr :=
    Quotient.lift (fun q => Quotient.mk _ q.1) fun a b hab => by
      induction hab with
      | rel a b h => exact h ▸ Quotient.sound (hstep a)
      | refl => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hV := classCount_eq_add_free hσ₁
  rcases hout with hout | ⟨hsx, hsy, hxy', hout⟩
  · have hF : classCount r ≤ classCount fun a b => (σ₁ * m₁) a = b :=
      Nat.card_le_card_of_surjective F fun z => by
        induction z using Quotient.ind with
        | _ z =>
          obtain ⟨q, hq⟩ := hout z
          exact ⟨Quotient.mk _ q, (Quotient.sound hq).symm⟩
    omega
  · -- the disc of the two ends has no others
    have hclosed : ∀ a b, EqvGen (fun a b => σ a = b) a b →
        (a ∈ ({x, y} : Set ι) ↔ b ∈ ({x, y} : Set ι)) := by
      intro a b h
      induction h with
      | rel a b hab =>
        subst hab
        refine ⟨?_, fun hb => ?_⟩
        · rintro (rfl | rfl) <;> assumption
        · rcases hb with hb | hb
          · rcases hsx with e | e <;> rcases hsy with e' | e'
            · exact absurd (σ.injective (e.trans e'.symm)) hxy
            · exact .inl (σ.injective (hb.trans e.symm))
            · exact .inr (σ.injective (hb.trans e'.symm))
            · exact absurd (σ.injective (e.trans e'.symm)) hxy
          · rcases hsx with e | e <;> rcases hsy with e' | e'
            · exact absurd (σ.injective (e.trans e'.symm)) hxy
            · exact .inr (σ.injective (hb.trans e'.symm))
            · exact .inl (σ.injective (hb.trans e.symm))
            · exact absurd (σ.injective (e.trans e'.symm)) hxy
      | refl => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    have hfree : 1 ≤ Nat.card (Free σ (Subtype.val : {p // p ≠ x ∧ p ≠ y} → ι)) := by
      have : Nonempty (Free σ (Subtype.val : {p // p ≠ x ∧ p ≠ y} → ι)) :=
        ⟨⟨Quotient.mk _ x, fun q hq => by
          rcases (hclosed _ _ (Quotient.exact hq)).2 (.inl rfl) with h | h
          exacts [q.2.1 h, q.2.2 h]⟩⟩
      exact Nat.card_pos
    let Fx : Quotient (EqvGen.setoid fun a b => (σ₁ * m₁) a = b) ⊕ Unit → Qr :=
      Sum.elim F fun _ => Quotient.mk _ x
    have hF : classCount r ≤ (classCount fun a b => (σ₁ * m₁) a = b) + 1 := by
      refine (Nat.card_le_card_of_surjective Fx fun z => ?_).trans_eq (by
        rw [Nat.card_sum]; simp [classCount])
      induction z using Quotient.ind with
      | _ z =>
        rcases eq_or_ne z x with rfl | hzx
        · exact ⟨.inr (), rfl⟩
        rcases eq_or_ne z y with rfl | hzy
        · exact ⟨.inr (), Quotient.sound hxy'⟩
        obtain ⟨q, hq⟩ := hout z hzx hzy
        exact ⟨.inl (Quotient.mk _ q), (Quotient.sound hq).symm⟩
    omega

/-- Deleting the chord at `x` keeps the chords from crossing. -/
theorem noCross_delete [Finite ι] {x : ι} (hm : ∀ p, m (m p) = p) (hne : ∀ p, m p ≠ p)
    (htight : Nat.card ι + 2 * classCount (fun a b => σ a = b) ≤
      2 * classCount fun a b => (σ * m) a = b)
    {σ₁ m₁ : Equiv.Perm {p // p ≠ x ∧ p ≠ m x}} (hσ₁ : IsFirstReturn σ Subtype.val σ₁)
    (hm₁ : ∀ p, (m₁ p).1 = m p.1) :
    2 * classCount (fun a b => (σ₁ * m₁) a = b) =
      Nat.card {p // p ≠ x ∧ p ≠ m x} + 2 * classCount (fun a b => σ₁ a = b) := by
  set r := fun a b => (σ * m) a = b ∨ (a = x ∧ b = m x)
  have hstep : ∀ a, r a (σ (m a)) := fun a => .inl rfl
  have hx : EqvGen r x (m x) := .rel _ _ (.inr ⟨rfl, rfl⟩)
  have hy : EqvGen r x (σ x) := hx.trans _ _ _ (.rel _ _ (by simpa [hm] using hstep (m x)))
  have hz : EqvGen r x (σ (m x)) := .rel _ _ (hstep x)
  refine noCross_remove (u := x) (v := m x) (hne x).symm htight hσ₁
    (fun p => Subtype.ext (by rw [hm₁, hm₁, hm]))
    (fun p h => hne p.1 ((hm₁ p).symm.trans (congrArg Subtype.val h))) (fun q => ?_) ?_
  · obtain ⟨k, hk, hk', hj⟩ := hσ₁.exists_iterate (m₁ q)
    have key : ∀ i, 0 < i → i ≤ k → EqvGen r q.1 (σ^[i] (m q.1)) := fun i hi hik => by
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact .rel _ _ (hstep _)
        refine (ih hi0 (by omega)).trans _ _ _ ?_
        rw [iterate_succ_apply']
        have h := hj i hi0 (by omega)
        rw [hm₁] at h
        generalize σ^[i] (m q.1) = z at h ⊢
        rw [Subtype.range_coe_subtype, Set.mem_ofPred_eq, not_and_or, not_not, not_not] at h
        rcases h with rfl | rfl
        · exact hy
        · exact (hx.symm _ _).trans _ _ _ hz
    rw [← hk', hm₁]
    exact key k hk le_rfl
  · by_cases h : (σ x = x ∨ σ x = m x) ∧ (σ (m x) = x ∨ σ (m x) = m x)
    · exact .inr ⟨h.1, h.2, hx, fun z hzx hzy => ⟨⟨z, hzx, hzy⟩, .refl _⟩⟩
    · refine .inl fun z => ?_
      rw [not_and_or, not_or, not_or] at h
      obtain ⟨q, hq⟩ : ∃ q : {p // p ≠ x ∧ p ≠ m x}, EqvGen r x q.1 := by
        rcases h with h | h
        · exact ⟨⟨σ x, h⟩, hy⟩
        · exact ⟨⟨σ (m x), h⟩, hz⟩
      by_cases hzx : z = x
      · rw [hzx]; exact ⟨q, hq⟩
      by_cases hzy : z = m x
      · rw [hzy]; exact ⟨q, (hx.symm _ _).trans _ _ _ hq⟩
      · exact ⟨⟨z, hzx, hzy⟩, .refl _⟩

/-- Joining two ends that follow each other keeps the chords from crossing. -/
theorem noCross_join [Finite ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (hσ : σ x = y)
    (hm : ∀ p, m (m p) = p)
    (hne : ∀ p, m p ≠ p) (hmxy : m x ≠ y)
    (htight : Nat.card ι + 2 * classCount (fun a b => σ a = b) ≤
      2 * classCount fun a b => (σ * m) a = b)
    {σ₁ m₁ : Equiv.Perm {p // p ≠ x ∧ p ≠ y}} (hσ₁ : IsFirstReturn σ Subtype.val σ₁)
    (hm₁ : ∀ p, (m₁ p).1 = if m p.1 = x then m y else if m p.1 = y then m x else m p.1) :
    2 * classCount (fun a b => (σ₁ * m₁) a = b) =
      Nat.card {p // p ≠ x ∧ p ≠ y} + 2 * classCount (fun a b => σ₁ a = b) := by
  set r := fun a b => (σ * m) a = b ∨ (a = x ∧ b = σ y)
  have hstep : ∀ a, r a (σ (m a)) := fun a => .inl rfl
  have hlink : EqvGen r x (σ y) := .rel _ _ (.inr ⟨rfl, rfl⟩)
  have hax : EqvGen r (m x) y := .rel _ _ (by simpa [hm, hσ] using hstep (m x))
  have hyb : EqvGen r y (σ (m y)) := .rel _ _ (hstep y)
  have hxa : EqvGen r x (σ (m x)) := .rel _ _ (hstep x)
  have hbn : EqvGen r (m y) (σ y) := .rel _ _ (by simpa [hm] using hstep (m y))
  have hmy : m y ≠ x := fun h => hmxy (by rw [← h, hm])
  refine noCross_remove (u := x) (v := σ y) hxy htight hσ₁ (fun p => Subtype.ext ?_)
    (fun p h => ?_) (fun q => ?_) ?_
  · rw [hm₁, hm₁]
    by_cases h1 : m p.1 = x
    · rw [if_pos h1, hm, if_neg hxy.symm, if_pos rfl]
      exact ((hm _).symm.trans (congrArg m h1)).symm
    · rw [if_neg h1]
      by_cases h2 : m p.1 = y
      · rw [if_pos h2, hm, if_pos rfl]
        exact ((hm _).symm.trans (congrArg m h2)).symm
      · rw [if_neg h2, hm, if_neg p.2.1, if_neg p.2.2]
  · have e := (hm₁ p).symm.trans (congrArg Subtype.val h)
    split_ifs at e with h1 h2
    · exact hxy (h1.symm.trans ((congrArg m e).symm.trans (hm _)))
    · exact hxy (((congrArg m e).symm.trans (hm _)).symm.trans h2)
    · exact hne _ e
  · -- the step goes on from the mate of `q`, jumping over the two ends
    obtain ⟨k, hk, hk', hj⟩ := hσ₁.exists_iterate (m₁ q)
    have hu := (m₁ q).2
    have hnext : (σ₁ (m₁ q)).1 = σ (m₁ q).1 ∨ σ (m₁ q).1 = x ∧ (σ₁ (m₁ q)).1 = σ y := by
      rcases Nat.lt_or_ge 1 k with h | h
      · refine .inr ?_
        have h' := hj 1 one_pos h
        rw [Subtype.range_coe_subtype, Set.mem_ofPred_eq, not_and_or, not_not, not_not,
          iterate_one] at h'
        have hx' : σ (m₁ q).1 = x := h'.resolve_right fun e => hu.1 (σ.injective (e.trans hσ.symm))
        refine ⟨hx', ?_⟩
        have h2 : σ^[2] (m₁ q).1 = y := by rw [iterate_succ_apply, iterate_one, hx', hσ]
        rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | h3
        · exact absurd (hk'.symm.trans h2) (σ₁ (m₁ q)).2.2
        have h3' : σ^[3] (m₁ q).1 = σ y := by rw [iterate_succ_apply', h2]
        rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | h4
        · exact hk'.symm.trans h3'
        · have h4' := hj 3 (by omega) h4
          rw [h3', Subtype.range_coe_subtype, Set.mem_ofPred_eq, not_and_or, not_not,
            not_not] at h4'
          rcases h4' with e | e
          · exact absurd (σ.injective (hx'.trans e.symm)) hu.2
          · exact absurd (σ.injective (hσ.trans e.symm)) hxy
      · obtain rfl : k = 1 := by omega
        exact .inl hk'.symm
    by_cases h1 : m q.1 = x
    · -- the end at the far side of the chord at `x`
      have ea : q.1 = m x := (hm _).symm.trans (congrArg m h1)
      have eu : (m₁ q).1 = m y := by rw [hm₁, if_pos h1]
      have base : EqvGen r q.1 (σ (m₁ q).1) := by rw [ea, eu]; exact hax.trans _ _ _ hyb
      rcases hnext with e | ⟨e, e'⟩
      · rwa [e]
      · rw [e']; rw [e] at base; exact base.trans _ _ _ hlink
    by_cases h2 : m q.1 = y
    · have eb : q.1 = m y := (hm _).symm.trans (congrArg m h2)
      have eu : (m₁ q).1 = m x := by rw [hm₁, if_neg h1, if_pos h2]
      rcases hnext with e | ⟨-, e⟩ <;> rw [e, eb]
      · rw [eu]; exact hbn.trans _ _ _ ((hlink.symm _ _).trans _ _ _ hxa)
      · exact hbn
    · have eu : (m₁ q).1 = m q.1 := by rw [hm₁, if_neg h1, if_neg h2]
      have base : EqvGen r q.1 (σ (m q.1)) := .rel _ _ (hstep _)
      rcases hnext with e | ⟨e, e'⟩
      · rwa [e, eu]
      · rw [e']; rw [eu] at e; rw [e] at base; exact base.trans _ _ _ hlink
  · refine .inl fun z => ?_
    have ha : m x ≠ x ∧ m x ≠ y := ⟨hne x, hmxy⟩
    have hy : ∃ q : {p // p ≠ x ∧ p ≠ y}, EqvGen r y q.1 := ⟨⟨m x, ha⟩, hax.symm _ _⟩
    by_cases hzx : z = x
    · subst hzx
      by_cases h' : σ (m z) = y
      · obtain ⟨q, hq⟩ := hy
        exact ⟨q, (h' ▸ hxa).trans _ _ _ hq⟩
      by_cases h'' : σ (m z) = z
      · exact ⟨⟨m y, hmy, hne y⟩, hlink.trans _ _ _ (hbn.symm _ _)⟩
      · exact ⟨⟨σ (m z), h'', h'⟩, hxa⟩
    by_cases hzy : z = y
    · rw [hzy]; exact hy
    · exact ⟨⟨z, hzx, hzy⟩, .refl _⟩

/-- The inherited first return through a set of deleted ends. -/
private theorem inherit_path {p : ι → Prop} {σ₁ : Equiv.Perm {a // p a}}
    (hσ₁ : IsFirstReturn σ Subtype.val σ₁) {D : Set ι} {a b : {a // p a}} {k : ℕ}
    (hk : σ^[k + 1] a.1 = b.1) (hD : ∀ i < k, σ^[i + 1] a.1 ∈ D) :
    ∃ l, σ₁^[l + 1] a = b ∧ ∀ i < l, σ₁^[i + 1] a ∈ Subtype.val ⁻¹' D := by
  obtain ⟨l, hl, hl', hli⟩ := exists_iterate_between hσ₁ k.succ_pos hk
  refine ⟨l - 1, by rwa [Nat.sub_add_cancel hl], fun i hi => ?_⟩
  obtain ⟨j, hj, hjk, hj'⟩ := hli (i + 1) i.succ_pos (by omega)
  rw [Set.mem_preimage, ← hj', show j = j - 1 + 1 by omega]
  exact hD _ (by omega)

/-- **Chords stay uncrossed under contraction.** Delete the chords in `D`, then join the ends that
`J` pairs, two of which follow each other once `D` is deleted. If the chords did not cross, neither
do those left, which follow `m` through the joins. -/
theorem two_mul_classCount_contract [Finite ι] [Finite κ] {σ m J : Equiv.Perm ι} {D : Set ι}
    {f : κ → ι} {σ' m' : Equiv.Perm κ} (hm : ∀ p, m (m p) = p) (hne : ∀ p, m p ≠ p)
    (hJ : ∀ p, J (J p) = p) (hDm : ∀ p, p ∈ D → m p ∈ D) (hDJ : ∀ p, p ∈ D → J p = p)
    (hadj : ∀ p, J p ≠ p → ∃ a b k, ((a = p ∧ b = J p) ∨ (a = J p ∧ b = p)) ∧
      σ^[k + 1] a = b ∧ ∀ i < k, σ^[i + 1] a ∈ D)
    (hf : ∀ p, p ∈ Set.range f ↔ p ∉ D ∧ J p = p) (hσ' : IsFirstReturn σ f σ')
    (hm' : IsFirstReturn (m.trans J) f m')
    (htight : Nat.card ι + 2 * classCount (fun a b => σ a = b) ≤
      2 * classCount fun a b => (σ * m) a = b) :
    Nat.card κ + 2 * classCount (fun a b => σ' a = b) ≤
      2 * classCount fun a b => (σ' * m') a = b := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    have go : ∀ x y : ι, x ≠ y → x ∉ Set.range f → y ∉ Set.range f →
        ∀ (σ₁ m₁ J₁ : Equiv.Perm {p // p ≠ x ∧ p ≠ y}),
        IsFirstReturn σ Subtype.val σ₁ → IsFirstReturn (m.trans J) Subtype.val (m₁.trans J₁) →
        (∀ p, (J₁ p).1 = J p.1) → (∀ p, m₁ (m₁ p) = p) → (∀ p, m₁ p ≠ p) →
        (∀ p, p.1 ∈ D → (m₁ p).1 ∈ D) →
        2 * classCount (fun a b => (σ₁ * m₁) a = b) =
          Nat.card {p // p ≠ x ∧ p ≠ y} + 2 * classCount (fun a b => σ₁ a = b) →
        Nat.card κ + 2 * classCount (fun a b => σ' a = b) ≤
          2 * classCount fun a b => (σ' * m') a = b := by
      intro x y hxy hx hy σ₁ m₁ J₁ hσ₁ hmJ hJ₁ hm₁ hne₁ hDm₁ ht₁
      have hcard : Nat.card {p // p ≠ x ∧ p ≠ y} < n := by
        have := Fintype.ofFinite ι
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := x) fun h => h.1 rfl
      let f₁ : κ → {p // p ≠ x ∧ p ≠ y} := fun z =>
        ⟨f z, fun h => hx ⟨z, h⟩, fun h => hy ⟨z, h⟩⟩
      refine @ih _ hcard _ _ σ₁ m₁ J₁ (Subtype.val ⁻¹' D) f₁ hm₁ hne₁
        (fun p => Subtype.ext (by rw [hJ₁, hJ₁, hJ])) hDm₁
        (fun p hp => Subtype.ext ((hJ₁ p).trans (hDJ _ hp))) (fun p hp => ?_) (fun p => ?_)
        (hσ₁.of_comp hσ') (hmJ.of_comp hm') ht₁.ge rfl
      · obtain ⟨a, b, k, hab, hk, hk'⟩ := hadj p.1 fun h => hp (Subtype.ext ((hJ₁ p).trans h))
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨l, h⟩ := inherit_path hσ₁ (b := J₁ p) (hk.trans (hJ₁ p).symm) hk'
          exact ⟨p, J₁ p, l, .inl ⟨rfl, rfl⟩, h⟩
        · rw [← hJ₁] at hk hk'
          obtain ⟨l, h⟩ := inherit_path hσ₁ hk hk'
          exact ⟨J₁ p, p, l, .inr ⟨rfl, rfl⟩, h⟩
      · refine ⟨?_, fun hp => ?_⟩
        · rintro ⟨z, rfl⟩
          obtain ⟨h1, h2⟩ := (hf (f z)).1 ⟨z, rfl⟩
          exact ⟨h1, Subtype.ext ((hJ₁ _).trans h2)⟩
        · obtain ⟨z, hz⟩ := (hf p.1).2 ⟨hp.1, (hJ₁ p).symm.trans (congrArg Subtype.val hp.2)⟩
          exact ⟨z, Subtype.ext hz⟩
    -- the joins restrict
    have restrict : ∀ {p : ι → Prop}, (∀ a, p a → p (J a)) →
        ∃ J₁ : Equiv.Perm {a // p a}, ∀ a, (J₁ a).1 = J a.1 := fun hp =>
      ⟨⟨fun a => ⟨J a.1, hp _ a.2⟩, fun a => ⟨J a.1, hp _ a.2⟩,
        fun a => Subtype.ext (hJ _), fun a => Subtype.ext (hJ _)⟩, fun _ => rfl⟩
    by_cases hD : D.Nonempty
    · obtain ⟨x, hx⟩ := hD
      have hmx := hDm x hx
      have hpJ : ∀ a, a ≠ x ∧ a ≠ m x → J a ≠ x ∧ J a ≠ m x := fun a ha =>
        ⟨fun h => ha.1 (by rw [← hJ a, h, hDJ x hx]),
          fun h => ha.2 (by rw [← hJ a, h, hDJ _ hmx])⟩
      obtain ⟨J₁, hJ₁⟩ := restrict hpJ
      obtain ⟨σ₁, hσ₁⟩ := exists_isFirstReturn σ
        (f := (Subtype.val : {a // a ≠ x ∧ a ≠ m x} → ι)) Subtype.val_injective
      let m₁ : Equiv.Perm {a // a ≠ x ∧ a ≠ m x} :=
        Function.Involutive.toPerm (fun a => ⟨m a.1,
          fun h => a.2.2 ((hm _).symm.trans (congrArg m h)), fun h => a.2.1 (m.injective h)⟩)
          fun a => Subtype.ext (hm _)
      refine go x (m x) (hne x).symm (fun h => ((hf x).1 h).1 hx) (fun h => ((hf _).1 h).1 hmx)
        σ₁ m₁ J₁ hσ₁ ⟨Subtype.val_injective,
          fun a => ⟨1, one_pos, ?_, fun j hj hj' => by omega⟩⟩
        hJ₁ (fun a => Subtype.ext (hm _)) (fun a h => hne a.1 (congrArg Subtype.val h))
        (fun a ha => hDm _ ha) (noCross_delete hm hne htight hσ₁ fun _ => rfl)
      exact (hJ₁ (m₁ a)).symm
    rw [Set.not_nonempty_iff_eq_empty] at hD
    by_cases hJx : ∃ p, J p ≠ p
    · obtain ⟨p₀, hp₀⟩ := hJx
      obtain ⟨x, y, k, hab, hk, hk'⟩ := hadj p₀ hp₀
      obtain ⟨hJxy, hxy⟩ : J x = y ∧ x ≠ y := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, hp₀.symm⟩
        · exact ⟨hJ _, hp₀⟩
      obtain rfl : k = 0 := by
        by_contra hk0
        exact (hD ▸ hk' 0 (Nat.pos_of_ne_zero hk0) : _ ∈ (∅ : Set ι)).elim
      have hσ : σ x = y := hk
      have hJyx : J y = x := by rw [← hJxy, hJ]
      obtain ⟨J₁, hJ₁⟩ := restrict (p := fun a => a ≠ x ∧ a ≠ y) fun a ha =>
        ⟨fun h => ha.2 (by rw [← hJxy, ← h, hJ]), fun h => ha.1 (by rw [← hJyx, ← h, hJ])⟩
      obtain ⟨σ₁, hσ₁⟩ := exists_isFirstReturn σ
        (f := (Subtype.val : {a // a ≠ x ∧ a ≠ y} → ι)) Subtype.val_injective
      by_cases hmxy : m x = y
      · subst hmxy
        let m₁ : Equiv.Perm {a // a ≠ x ∧ a ≠ m x} :=
          Function.Involutive.toPerm (fun a => ⟨m a.1,
            fun h => a.2.2 ((hm _).symm.trans (congrArg m h)), fun h => a.2.1 (m.injective h)⟩)
            fun a => Subtype.ext (hm _)
        refine go x (m x) hxy (fun h => hxy (((hf x).1 h).2.symm.trans hJxy))
          (fun h => hxy (hJyx.symm.trans ((hf _).1 h).2))
          σ₁ m₁ J₁ hσ₁ ⟨Subtype.val_injective,
          fun a => ⟨1, one_pos, ?_, fun j hj hj' => by omega⟩⟩
          hJ₁ (fun a => Subtype.ext (hm _)) (fun a h => hne a.1 (congrArg Subtype.val h))
          (fun a ha => hDm _ ha) (noCross_delete hm hne htight hσ₁ fun _ => rfl)
        exact (hJ₁ (m₁ a)).symm
      have hmyx : m y ≠ x := fun h => hmxy (by rw [← h, hm])
      let g : {a // a ≠ x ∧ a ≠ y} → {a // a ≠ x ∧ a ≠ y} := fun a =>
        ⟨if m a.1 = x then m y else if m a.1 = y then m x else m a.1, by
          split_ifs with h1 h2
          exacts [⟨hmyx, hne y⟩, ⟨hne x, hmxy⟩, ⟨h1, h2⟩]⟩
      have hg : Function.Involutive g := fun a => Subtype.ext (by
        show (if m (g a).1 = x then m y else if m (g a).1 = y then m x else m (g a).1) = a.1
        simp only [g]
        by_cases h1 : m a.1 = x
        · rw [if_pos h1, hm, if_neg hxy.symm, if_pos rfl]
          exact ((hm _).symm.trans (congrArg m h1)).symm
        by_cases h2 : m a.1 = y
        · rw [if_neg h1, if_pos h2, hm, if_pos rfl]
          exact ((hm _).symm.trans (congrArg m h2)).symm
        · rw [if_neg h1, if_neg h2, hm, if_neg a.2.1, if_neg a.2.2])
      let m₁ : Equiv.Perm {a // a ≠ x ∧ a ≠ y} := hg.toPerm g
      have hm₁ : ∀ a, (m₁ a).1 = if m a.1 = x then m y else if m a.1 = y then m x else m a.1 :=
        fun _ => rfl
      have hne₁ : ∀ a, m₁ a ≠ a := fun a h => by
        have e := (hm₁ a).symm.trans (congrArg Subtype.val h)
        split_ifs at e with h1 h2
        · exact hxy (h1.symm.trans ((congrArg m e).symm.trans (hm _)))
        · exact hxy (((congrArg m e).symm.trans (hm _)).symm.trans h2)
        · exact hne _ e
      have hout : ∀ z, z ∈ Set.range (Subtype.val : {a // a ≠ x ∧ a ≠ y} → ι) →
          z ≠ x ∧ z ≠ y := by
        rintro _ ⟨a, rfl⟩; exact a.2
      refine go x y hxy (fun h => hxy (((hf x).1 h).2.symm.trans hJxy))
        (fun h => hxy (hJyx.symm.trans ((hf y).1 h).2)) σ₁ m₁ J₁ hσ₁
        ⟨Subtype.val_injective, fun a => ?_⟩ hJ₁ hg hne₁
        (fun a ha => by simp [hD] at ha) (noCross_join hxy hσ hm hne hmxy htight hσ₁ hm₁)
      have e : ((m₁.trans J₁) a).1 = J (m₁ a).1 := hJ₁ _
      have e1 : (m.trans J)^[1] a.1 = J (m a.1) := rfl
      by_cases h1 : m a.1 = x
      · refine ⟨2, two_pos, ?_, fun j hj hj' => ?_⟩
        · rw [e, hm₁, if_pos h1, iterate_succ_apply', e1, h1, hJxy]
          rfl
        · obtain rfl : j = 1 := by omega
          exact fun h => (hout _ h).2 (e1.trans (by rw [h1, hJxy]))
      by_cases h2 : m a.1 = y
      · refine ⟨2, two_pos, ?_, fun j hj hj' => ?_⟩
        · rw [e, hm₁, if_neg h1, if_pos h2, iterate_succ_apply', e1, h2, hJyx]
          rfl
        · obtain rfl : j = 1 := by omega
          exact fun h => (hout _ h).1 (e1.trans (by rw [h2, hJyx]))
      · exact ⟨1, one_pos, by rw [e, hm₁, if_neg h1, if_neg h2, e1], fun j hj hj' => by omega⟩
    push Not at hJx
    -- nothing is left to delete or to join
    have hsurj : Function.Surjective f := fun p =>
      (hf p).2 ⟨by simp [hD], hJx p⟩
    have hσe : ∀ z, σ (f z) = f (σ' z) := fun z => by
      obtain ⟨w, hw⟩ := hsurj (σ (f z))
      rw [← hw, hσ'.apply_eq_of_next hw.symm]
    have hme : ∀ z, m (f z) = f (m' z) := fun z => by
      obtain ⟨w, hw⟩ := hsurj (m (f z))
      rw [← hw, hm'.apply_eq_of_next (y := w) ((hJx _).trans hw.symm)]
    have hb : Function.Bijective f := ⟨hσ'.injective, hsurj⟩
    have hcount : ∀ (g : Equiv.Perm κ) (h : Equiv.Perm ι), (∀ z, h (f z) = f (g z)) →
        classCount (fun a b => h a = b) = classCount fun a b => g a = b := fun g h e =>
      (Nat.card_congr (Quotient.congr (Equiv.ofBijective f hb) fun a b => by
        refine (eqvGen_of_isFirstReturn (τ := h) (f := f) ⟨hb.1, fun z => ⟨1, one_pos, e z,
          fun j hj hj' => by omega⟩⟩ a b).symm)).symm
    have h1 := hcount σ' σ hσe
    have h2 := hcount (σ' * m') (σ * m) fun z => by
      rw [Equiv.Perm.mul_apply, hme, hσe, Equiv.Perm.mul_apply]
    have h3 := Nat.card_eq_of_bijective f hb
    omega

/-- Counting gaps or counting ends of chords, the pieces exceed the discs by as many. -/
theorem classCount_cut_add [Finite ι] [Finite P] {σ τ : Equiv.Perm P} {pos : ι → P}
    {ρ m : Equiv.Perm ι} (hρ : IsFirstReturn σ pos ρ) (hτ : ∀ p, τ (pos p) = σ (pos (m p)))
    (hτ' : ∀ g, (∀ p, pos p ≠ g) → τ g = σ g) :
    classCount (fun a b => τ a = b) + classCount (fun a b => ρ a = b) =
      classCount (fun a b => σ a = b) + classCount (fun a b => (ρ * m) a = b) := by
  classical
  have hfr : IsFirstReturn τ pos (ρ * m) := by
    refine ⟨hρ.injective, fun p => ?_⟩
    obtain ⟨k, hk, hk', hj⟩ := hρ.exists_iterate (m p)
    have key : ∀ i, 0 < i → i ≤ k → τ^[i] (pos p) = σ^[i] (pos (m p)) := fun i hi hik => by
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hτ p
        rw [iterate_succ_apply', iterate_succ_apply', ih hi0 (by omega), hτ']
        exact fun q hq => hj i hi0 (by omega) ⟨q, hq⟩
    exact ⟨k, hk, (key k hk le_rfl).trans hk', fun j hj0 hjk => by
      rw [key j hj0 hjk.le]; exact hj j hj0 hjk⟩
  rw [classCount_eq_add_free hfr, classCount_eq_add_free hρ]
  have same : ∀ {α β : Equiv.Perm P}, (∀ g, (∀ p, pos p ≠ g) → α g = β g) →
      ∀ {g}, (∀ p, ¬ EqvGen (fun a b => α a = b) (pos p) g) →
        ∀ {h}, EqvGen (fun a b => α a = b) g h → EqvGen (fun a b => β a = b) g h := by
    intro α β hαβ g hg h hgh
    suffices ∀ a b, EqvGen (fun a b => α a = b) a b → EqvGen (fun a b => α a = b) g a →
        EqvGen (fun a b => β a = b) a b from this g h hgh (.refl _)
    intro a b hab
    induction hab with
    | rel a b hab =>
      exact fun ha => .rel _ _ ((hαβ a fun p hp => hg p (hp ▸ ha.symm _ _)).symm.trans hab)
    | refl => exact fun _ => .refl _
    | symm a b hab ih => exact fun hb => (ih (hb.trans _ _ _ (hab.symm _ _))).symm
    | trans a b c hab hbc ih ih' => exact fun ha => (ih ha).trans _ _ _ (ih' (ha.trans _ _ _ hab))
  have free : ∀ {α β : Equiv.Perm P}, (∀ g, (∀ p, pos p ≠ g) → α g = β g) →
      ∀ {g}, (∀ p, ¬ EqvGen (fun a b => α a = b) (pos p) g) →
        ∀ p, ¬ EqvGen (fun a b => β a = b) (pos p) g := by
    intro α β hαβ g hg p hp
    have key : ∀ i, EqvGen (fun a b => α a = b) g (β^[i] g) := fun i => by
      induction i with
      | zero => exact .refl _
      | succ i ih =>
        rw [iterate_succ_apply', ← hαβ _ fun q hq => hg q (hq ▸ ih.symm _ _)]
        exact ih.trans _ _ _ (.rel _ _ rfl)
    have hs : β.SameCycle g (pos p) := by
      have hcyc : ∀ a b, EqvGen (fun a b => β a = b) a b → β.SameCycle a b := by
        intro a b h
        induction h with
        | rel a b hab => exact hab ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
        | refl => exact .refl _ _
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      exact (hcyc _ _ hp).symm
    obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hi
    exact hg p (hi ▸ (key i).symm)
  let e : Free τ pos ≃ Free σ pos :=
    { toFun := fun q => ⟨Quotient.mk _ q.1.out, fun p hp => free hτ'
        (fun p' h => q.2 p' ((Quotient.sound h).trans (Quotient.out_eq _))) p (Quotient.exact hp)⟩
      invFun := fun q => ⟨Quotient.mk _ q.1.out, fun p hp => free (fun g h => (hτ' g h).symm)
        (fun p' h => q.2 p' ((Quotient.sound h).trans (Quotient.out_eq _))) p (Quotient.exact hp)⟩
      left_inv := fun q => by
        refine Subtype.ext (Eq.trans (Quotient.sound ?_) (Quotient.out_eq q.1))
        exact same (fun g h => (hτ' g h).symm)
          (free hτ' fun p' h => q.2 p' ((Quotient.sound h).trans (Quotient.out_eq _)))
          (EqvGen.symm _ _ (Quotient.exact (Quotient.out_eq
            (Quotient.mk (EqvGen.setoid fun a b => σ a = b) q.1.out)))) |>.symm
      right_inv := fun q => by
        refine Subtype.ext (Eq.trans (Quotient.sound ?_) (Quotient.out_eq q.1))
        exact same hτ'
          (free (fun g h => (hτ' g h).symm)
            fun p' h => q.2 p' ((Quotient.sound h).trans (Quotient.out_eq _)))
          (EqvGen.symm _ _ (Quotient.exact (Quotient.out_eq
            (Quotient.mk (EqvGen.setoid fun a b => τ a = b) q.1.out)))) |>.symm }
  rw [Nat.card_congr e]
  omega

/-- Gaps followed across seams and along chords are counted by the ends of the chords. -/
theorem classCount_step_add [Finite ι] [Finite P] {σ : Equiv.Perm P} {pos : ι → P}
    {ρ m : Equiv.Perm ι} {seam : P → P → Prop} (hρ : IsFirstReturn σ pos ρ)
    (hm : ∀ p, m (m p) = p) (hseam : ∀ g g', seam g g' ↔ σ g = g' ∧ ∀ p, pos p ≠ g) :
    classCount (fun g g' => seam g g' ∨ ∃ p, g = pos p ∧ g' = σ (pos (m p))) +
        classCount (fun a b => ρ a = b) =
      classCount (fun g g' => σ g = g') + classCount (fun a b => (ρ * m) a = b) := by
  classical
  let M : P → P := extend pos (fun p => pos (m p)) id
  have hM : ∀ p, M (pos p) = pos (m p) := hρ.injective.extend_apply _ _
  have hM' : ∀ g, (∀ p, pos p ≠ g) → M g = g := fun g hg =>
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hg p hp
  have hMM : Involutive M := fun g => by
    by_cases hg : ∃ p, pos p = g
    · obtain ⟨p, rfl⟩ := hg
      rw [hM, hM, hm]
    · push Not at hg
      rw [hM' g hg, hM' g hg]
  let τ : Equiv.Perm P := σ * hMM.toPerm M
  have hτ : ∀ p, τ (pos p) = σ (pos (m p)) := fun p => congrArg σ (hM p)
  have hτ' : ∀ g, (∀ p, pos p ≠ g) → τ g = σ g := fun g hg => congrArg σ (hM' g hg)
  rw [← classCount_cut_add hρ hτ hτ']
  congr 2
  ext g g'
  constructor
  · rintro (h | ⟨p, rfl, rfl⟩)
    · obtain ⟨h1, h2⟩ := (hseam g g').1 h
      rw [hτ' g h2, h1]
    · exact hτ p
  · rintro rfl
    by_cases hg : ∃ p, pos p = g
    · obtain ⟨p, rfl⟩ := hg
      exact .inr ⟨p, rfl, hτ p⟩
    · push Not at hg
      exact .inl ((hseam g _).2 ⟨(hτ' g hg).symm, hg⟩)

end Canon.Flyping
