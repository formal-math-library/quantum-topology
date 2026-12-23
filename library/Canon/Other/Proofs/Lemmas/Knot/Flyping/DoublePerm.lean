import Canon.Other.Proofs.Lemmas.Knot.Flyping.ChordContraction

/-!
# Doubled chords

Each point round a disc becomes two neighbours, one before it and one after, and each chord two
parallel ones, which join a point before to a point after. If the chords did not cross, neither
do the doubled ones.

## Main definitions

* `Canon.Flyping.doublePerm`: each point becomes two, one after the other.

## Main results

* `Canon.Flyping.tight_doublePerm`: doubling keeps chords from crossing.
-/

namespace Canon.Flyping

open Function Relation

variable {ι P : Type}

/-- Each point becomes two, one after the other. -/
def doublePerm (τ : Equiv.Perm P) : Equiv.Perm (P × Bool) where
  toFun x := if x.2 then (τ x.1, false) else (x.1, true)
  invFun x := if x.2 then (x.1, false) else (τ.symm x.1, true)
  left_inv := by rintro ⟨x, _ | _⟩ <;> simp
  right_inv := by rintro ⟨x, _ | _⟩ <;> simp

theorem doublePerm_apply (τ : Equiv.Perm P) (x : P × Bool) :
    doublePerm τ x = if x.2 then (τ x.1, false) else (x.1, true) := rfl

/-- The doubled first return is the first return of the doubled permutation. -/
theorem isFirstReturn_doublePerm {τ : Equiv.Perm P} {pos : ι → P} {ρ : Equiv.Perm ι}
    (h : IsFirstReturn τ pos ρ) :
    IsFirstReturn (doublePerm τ) (Prod.map pos (id : Bool → Bool)) (doublePerm ρ) := by
  refine ⟨h.injective.prodMap injective_id, fun ⟨p, b⟩ => ?_⟩
  cases b
  · exact ⟨1, one_pos, by simp [doublePerm_apply], fun j hj hj' => by omega⟩
  obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate p
  have even : ∀ i a c, (doublePerm τ)^[2 * i] (a, c) = (τ^[i] a, c) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro a c
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, iterate_succ_apply, iterate_succ_apply]
      cases c <;> simp [doublePerm_apply, ih]
  have odd : ∀ i a, (doublePerm τ)^[2 * i + 1] (a, true) = (τ^[i + 1] a, false) := fun i a => by
    rw [iterate_succ_apply, iterate_succ_apply]
    simp [doublePerm_apply, even]
  refine ⟨2 * (k - 1) + 1, by omega, ?_, fun j hj0 hjk ⟨⟨q, c⟩, hq⟩ => ?_⟩
  · simp [odd, Nat.sub_add_cancel hk, hk', doublePerm_apply]
  · rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [show Prod.map pos id (p, true) = (pos p, true) from rfl, even] at hq
      exact hj i (by omega) (by omega) ⟨q, congrArg Prod.fst hq⟩
    · rw [show Prod.map pos id (p, true) = (pos p, true) from rfl, odd] at hq
      exact hj (i + 1) (by omega) (by omega) ⟨q, congrArg Prod.fst hq⟩

/-- Exchanging the two booleans is negation. -/
theorem swap_bool_apply (b : Bool) : Equiv.swap false true b = !b := by cases b <;> rfl

/-- Doubled chords do not cross. -/
theorem tight_doublePerm [Finite ι] {σ m : Equiv.Perm ι} (hm : ∀ p, m (m p) = p)
    (htight : Nat.card ι + 2 * classCount (fun a b => σ a = b) ≤
      2 * classCount fun a b => (σ * m) a = b) :
    Nat.card (ι × Bool) + 2 * classCount (fun a b => doublePerm σ a = b) ≤
      2 * classCount fun a b => (doublePerm σ * m.prodCongr (Equiv.swap false true)) a = b := by
  classical
  set Q := Quotient (EqvGen.setoid fun a b : ι × Bool =>
    (doublePerm σ * m.prodCongr (Equiv.swap false true)) a = b)
  have hpieces : classCount (fun a b => (σ * m) a = b) + classCount (fun a b => m a = b) ≤
      classCount fun a b => (doublePerm σ * m.prodCongr (Equiv.swap false true)) a = b := by
    rw [classCount, classCount, ← Nat.card_sum]
    let key : ι × Bool → Quotient (EqvGen.setoid fun a b => (σ * m) a = b) ⊕
        Quotient (EqvGen.setoid fun a b => m a = b) := fun x =>
      if x.2 then .inr (Quotient.mk _ x.1) else .inl (Quotient.mk _ x.1)
    refine Nat.card_le_card_of_surjective (Quotient.lift (s := EqvGen.setoid _) key
      fun a b hab => ?_) ?_
    · induction hab with
      | rel a b h =>
        subst h
        obtain ⟨p, _ | _⟩ := a
        · simp only [key, Equiv.Perm.mul_apply, doublePerm_apply, Equiv.prodCongr_apply,
            Prod.map, swap_bool_apply, Bool.not_false, if_true]
          exact congrArg Sum.inl (Quotient.sound (.rel _ _ rfl))
        · simp only [key, Equiv.Perm.mul_apply, doublePerm_apply, Equiv.prodCongr_apply,
            Prod.map, swap_bool_apply, Bool.not_true, Bool.false_eq_true, if_false, if_true]
          exact congrArg Sum.inr (Quotient.sound (.rel _ _ rfl))
      | refl => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    · rintro (q | q) <;> induction q using Quotient.ind with
      | _ p => first | exact ⟨Quotient.mk _ (p, false), rfl⟩ | exact ⟨Quotient.mk _ (p, true), rfl⟩
  have hdiscs : classCount (fun a b => doublePerm σ a = b) ≤
      classCount fun a b => σ a = b := by
    refine Nat.card_le_card_of_surjective (Quotient.lift (s := EqvGen.setoid _)
      (fun p => Quotient.mk _ (p, false)) fun a b hab => ?_) fun q => ?_
    · induction hab with
      | rel a b h =>
        subst h
        exact Quotient.sound (EqvGen.trans _ (a, true) _ (.rel _ _ rfl)
          (.rel _ (σ a, false) rfl))
      | refl => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    · induction q using Quotient.ind with
      | _ x =>
        obtain ⟨p, _ | _⟩ := x
        · exact ⟨Quotient.mk _ p, rfl⟩
        · exact ⟨Quotient.mk _ p, Quotient.sound (.rel _ _ rfl)⟩
  have hchords : Nat.card ι ≤ 2 * classCount fun a b => m a = b := by
    let cl : ι → Quotient (EqvGen.setoid fun a b => m a = b) := Quotient.mk _
    have hcl : ∀ a b, EqvGen (fun a b => m a = b) a b → a = b ∨ a = m b := by
      intro a b h
      induction h with
      | rel a b h => exact .inr (h ▸ (hm a).symm)
      | refl => exact .inl rfl
      | symm a b _ ih => rcases ih with e | e <;> simp [e, hm]
      | trans a b c _ _ ih ih' => rcases ih with e | e <;> rcases ih' with e' | e' <;>
        simp [e, e', hm]
    refine (Nat.card_le_card_of_injective (fun p => (cl p, decide (p = (cl p).out)))
      fun a b hab => ?_).trans_eq (by rw [Nat.card_prod, classCount]; simp [mul_comm])
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    simp only at h1 h2
    rcases hcl a b (Quotient.exact h1) with e | e
    · exact e
    have ho := hcl (cl b).out b (Quotient.exact (Quotient.out_eq (cl b)))
    rw [h1] at h2
    rcases ho with ho | ho <;> rw [ho] at h2 <;> simp [e] at h2
    · exact e.trans h2
    · exact e.trans h2.symm
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

end Canon.Flyping
