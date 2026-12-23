import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Lattice

/-!
# Counting classes under a switch of two pairs

Of two equivalences, the finer with classes counted as boundary curves and the coarser as
regions, let two new pairs `a b` and `A B` be replaced by `a A` and `b B`, which the coarser one
has already. Then twice the regions less the curves can only drop by one, if each finer class with
one of the four points has another of them whenever `a` and `b` lie apart in the coarser one.

## Main results

* `Canon.ClarkMorrisonWalker.classCount_sup_pairSetoid`,
  `Canon.ClarkMorrisonWalker.two_mul_classCount_switch`;
* `Canon.ClarkMorrisonWalker.even_card_fixed`: two involutions of a set have fixed points of one
  parity.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open Relation

variable {α : Type*} {s : Setoid α} {a b u v : α}

/-- The equivalence that joins two points. -/
def pairSetoid (a b : α) : Setoid α :=
  EqvGen.setoid fun u v => u = a ∧ v = b

theorem pairSetoid_le_iff : pairSetoid a b ≤ s ↔ s a b := by
  refine ⟨fun h => h (.rel _ _ ⟨rfl, rfl⟩), fun h u v huv => ?_⟩
  induction huv with
  | rel u v huv => exact huv.1 ▸ huv.2 ▸ h
  | refl u => exact s.refl u
  | symm u v _ ih => exact s.symm ih
  | trans u v w _ _ ih ih' => exact s.trans ih ih'

theorem sup_pairSetoid_rel (s : Setoid α) (a b : α) : (s ⊔ pairSetoid a b) a b :=
  pairSetoid_le_iff.1 le_sup_right

/-- Joining two classes joins exactly the points of these two. -/
theorem sup_pairSetoid_iff :
    (s ⊔ pairSetoid a b) u v ↔ s u v ∨ s u a ∧ s b v ∨ s u b ∧ s a v := by
  constructor
  · let t : Setoid α :=
      { r := fun u v => s u v ∨ s u a ∧ s b v ∨ s u b ∧ s a v
        iseqv :=
          { refl := fun u => .inl (s.refl u)
            symm := by
              rintro u v (h | ⟨h, h'⟩ | ⟨h, h'⟩)
              · exact .inl (s.symm h)
              · exact .inr (.inr ⟨s.symm h', s.symm h⟩)
              · exact .inr (.inl ⟨s.symm h', s.symm h⟩)
            trans := by
              rintro u v w (h | ⟨h, h'⟩ | ⟨h, h'⟩) (k | ⟨k, k'⟩ | ⟨k, k'⟩)
              · exact .inl (s.trans h k)
              · exact .inr (.inl ⟨s.trans h k, k'⟩)
              · exact .inr (.inr ⟨s.trans h k, k'⟩)
              · exact .inr (.inl ⟨h, s.trans h' k⟩)
              · exact .inr (.inl ⟨h, k'⟩)
              · exact .inl (s.trans h k')
              · exact .inr (.inr ⟨h, s.trans h' k⟩)
              · exact .inl (s.trans h k')
              · exact .inr (.inr ⟨h, k'⟩) } }
    exact fun h => (sup_le (fun _ _ h => .inl h)
      (pairSetoid_le_iff.2 (.inr (.inl ⟨s.refl a, s.refl b⟩))) : s ⊔ pairSetoid a b ≤ t) h
  · have hab := sup_pairSetoid_rel s a b
    have hle : s ≤ s ⊔ pairSetoid a b := le_sup_left
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hle h
    · exact Setoid.trans' _ (hle h) (Setoid.trans' _ hab (hle h'))
    · exact Setoid.trans' _ (hle h) (Setoid.trans' _ (Setoid.symm' _ hab) (hle h'))

variable {S : Finset α}

/-- The number of classes that meet a set. -/
def classCount (s : Setoid α) (S : Finset α) : ℕ :=
  (S.image (Quotient.mk s)).card

/-- Joining two points leaves one class less if they were apart. -/
theorem classCount_sup_pairSetoid (hS : ∀ u v, s u v → u ∈ S → v ∈ S) (hab : a ∈ S ↔ b ∈ S) :
    classCount (s ⊔ pairSetoid a b) S + (if a ∈ S ∧ ¬s a b then 1 else 0) = classCount s S := by
  set t := s ⊔ pairSetoid a b
  let φ : Quotient s → Quotient t :=
    Quotient.map' id fun _ _ h => (le_sup_left : s ≤ t) h
  have himg : S.image (Quotient.mk t) = (S.image (Quotient.mk s)).image φ := by
    rw [Finset.image_image]
    exact Finset.image_congr fun _ _ => rfl
  unfold classCount
  rw [himg]
  by_cases hs : a ∈ S ∧ ¬s a b
  · rw [if_pos hs]
    set X := S.image (Quotient.mk s)
    have hb : Quotient.mk s b ∈ X := Finset.mem_image_of_mem _ (hab.1 hs.1)
    have ha : Quotient.mk s a ∈ X.erase (Quotient.mk s b) :=
      Finset.mem_erase.2 ⟨fun e => hs.2 (Quotient.exact e), Finset.mem_image_of_mem _ hs.1⟩
    have he : X.image φ = (X.erase (Quotient.mk s b)).image φ := by
      refine Finset.Subset.antisymm (fun q hq => ?_)
        (Finset.image_subset_image (Finset.erase_subset _ _))
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
      by_cases hkb : k = Quotient.mk s b
      · subst hkb
        exact Finset.mem_image.2 ⟨_, ha, Quotient.sound (sup_pairSetoid_rel s a b)⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hkb, hk⟩)
    have hinj : Set.InjOn φ ↑(X.erase (Quotient.mk s b)) := by
      intro k hk k' hk' e
      induction k using Quotient.ind with | _ u => ?_
      induction k' using Quotient.ind with | _ v => ?_
      have hk := (Finset.mem_erase.1 hk).1
      have hk' := (Finset.mem_erase.1 hk').1
      rcases sup_pairSetoid_iff.1 (Quotient.exact e) with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact Quotient.sound h
      · exact absurd (Quotient.sound (s.symm h)) hk'
      · exact absurd (Quotient.sound h) hk
    rw [he, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hb]
    exact Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, hb⟩)
  · rw [if_neg hs, Nat.add_zero]
    refine Finset.card_image_of_injOn ?_
    intro k hk k' _ e
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hk
    induction k' using Quotient.ind with | _ v => ?_
    refine Quotient.sound ?_
    rcases sup_pairSetoid_iff.1 (Quotient.exact e) with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · have := of_not_not fun h₀ => hs ⟨hS _ _ h hu, h₀⟩
      exact s.trans h (s.trans this h')
    · have := of_not_not fun h₀ => hs ⟨hab.2 (hS _ _ h hu), h₀⟩
      exact s.trans h (s.trans (s.symm this) h')

/-- Joining two classes of a finite type leaves one less if they were apart. -/
theorem natCard_quotient_sup_pairSetoid [Fintype α] (s : Setoid α) (a b : α) :
    Nat.card (Quotient (s ⊔ pairSetoid a b)) + (if s a b then 0 else 1) =
      Nat.card (Quotient s) := by
  have key : ∀ t : Setoid α, classCount t Finset.univ = Nat.card (Quotient t) := fun t => by
    rw [classCount, Finset.image_univ_of_surjective Quotient.mk_surjective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have h := classCount_sup_pairSetoid (s := s) (S := Finset.univ)
    (fun _ v _ _ => Finset.mem_univ v) (a := a) (b := b) (by simp)
  simpa only [key, Finset.mem_univ, true_and, ite_not] using h

/-- Replacing the pairs `a b`, `A B` by `a A`, `b B` lets twice the regions less the curves grow
by one at most. -/
theorem two_mul_classCount_switch {C J : Setoid α} {A B : α}
    (hS : ∀ u v, (J ⊔ pairSetoid a b) u v → u ∈ S → v ∈ S) (hCJ : C ≤ J) (hA : J a A) (hB : J b B)
    (hpar : a ∈ S → ¬J a b → C a A ∧ C b B) :
    2 * classCount J S + classCount (C ⊔ pairSetoid a b ⊔ pairSetoid A B) S ≤
      2 * classCount (J ⊔ pairSetoid a b) S + classCount (C ⊔ pairSetoid a A ⊔ pairSetoid b B) S +
        (if a ∈ S then 1 else 0) := by
  have hJS : ∀ u v, J u v → u ∈ S → v ∈ S := fun u v h => hS u v ((le_sup_left : J ≤ _) h)
  have hCS : ∀ u v, C u v → u ∈ S → v ∈ S := fun u v h => hJS u v (hCJ h)
  have hab : a ∈ S ↔ b ∈ S :=
    ⟨hS _ _ (sup_pairSetoid_rel J a b), hS _ _ (Setoid.symm' _ (sup_pairSetoid_rel J a b))⟩
  have haA : a ∈ S ↔ A ∈ S := ⟨hJS _ _ hA, hJS _ _ (J.symm hA)⟩
  have hbB : b ∈ S ↔ B ∈ S := ⟨hJS _ _ hB, hJS _ _ (J.symm hB)⟩
  have hsup : ∀ {p q : α}, (p ∈ S ↔ q ∈ S) →
      ∀ u v, (C ⊔ pairSetoid p q) u v → u ∈ S → v ∈ S := fun {p q} hpq u v h hu => by
    rcases sup_pairSetoid_iff.1 h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hCS u v h hu
    · exact hCS _ _ h' (hpq.1 (hCS _ _ h hu))
    · exact hCS _ _ h' (hpq.2 (hCS _ _ h hu))
  have e₀ := classCount_sup_pairSetoid hJS hab
  have e₁ := classCount_sup_pairSetoid hCS hab
  have e₂ := classCount_sup_pairSetoid (hsup hab) (haA.symm.trans (hab.trans hbB))
  have e₃ := classCount_sup_pairSetoid hCS haA
  have e₄ := classCount_sup_pairSetoid (hsup haA) hbB
  by_cases ha : a ∈ S
  swap
  · simp only [ha, haA.not.1 ha, hab.not.1 ha, false_and, if_false]
      at e₀ e₁ e₂ e₃ e₄ ⊢
    omega
  simp only [ha, haA.1 ha, hab.1 ha, true_and, if_true] at e₀ e₁ e₂ e₃ e₄ ⊢
  by_cases hJ : J a b
  · rw [if_neg (not_not.2 hJ)] at e₀
    by_cases hC : C a b
    · rw [if_neg (not_not.2 hC)] at e₁
      by_cases hC' : (C ⊔ pairSetoid a b) A B
      · rw [if_neg (not_not.2 hC')] at e₂
        have hAB : C A B := by
          rcases sup_pairSetoid_iff.1 hC' with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact h
          · exact C.trans h (C.trans hC h')
          · exact C.trans h (C.trans (C.symm hC) h')
        have : C a A ∨ (C ⊔ pairSetoid a A) b B := or_iff_not_imp_left.2 fun _ =>
          sup_pairSetoid_iff.2 (.inr (.inl ⟨C.symm hC, hAB⟩))
        rcases this with h | h
        · rw [if_neg (not_not.2 h)] at e₃
          split_ifs at e₄ <;> omega
        · rw [if_neg (not_not.2 h)] at e₄
          split_ifs at e₃ <;> omega
      · rw [if_pos hC'] at e₂
        split_ifs at e₃ e₄ <;> omega
    · rw [if_pos hC] at e₁
      split_ifs at e₂ e₃ e₄ <;> omega
  · rw [if_pos hJ] at e₀
    obtain ⟨hCA, hCB⟩ := hpar ha hJ
    rw [if_neg (not_not.2 hCA)] at e₃
    rw [if_neg (not_not.2 ((le_sup_left : C ≤ C ⊔ pairSetoid a A) hCB))] at e₄
    rw [if_pos fun h => hJ (hCJ h)] at e₁
    split_ifs at e₂ <;> omega

/-- Two involutions of a set have fixed points of one parity. -/
theorem even_card_fixed {f g : α → α} (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hfS : ∀ u ∈ S, f u ∈ S) (hgS : ∀ u ∈ S, g u ∈ S) :
    Even ((S.filter fun u => f u = u).card + (S.filter fun u => g u = u).card) := by
  have key : ∀ {h : α → α}, Function.Involutive h → (∀ u ∈ S, h u ∈ S) →
      ((S.filter fun u => h u = u).card : ZMod 2) = S.card := fun {h} hh hhS => by
    have hzero : ∑ _u ∈ S.filter (fun u => ¬h u = u), (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun u _ => h u) (fun _ _ => CharTwo.add_self_eq_zero _)
        (fun u hu _ => (Finset.mem_filter.1 hu).2)
        (fun u hu => Finset.mem_filter.2 ⟨hhS u (Finset.mem_filter.1 hu).1, fun e =>
          (Finset.mem_filter.1 hu).2 ((hh u).symm.trans e).symm⟩)
        fun u _ => hh u
    rw [Finset.sum_const, nsmul_one] at hzero
    rw [← Finset.card_filter_add_card_filter_not (s := S) fun u => h u = u, Nat.cast_add, hzero,
      add_zero]
  rw [← ZMod.natCast_eq_zero_iff_even]
  rw [Nat.cast_add, key hf hfS, key hg hgS, CharTwo.add_self_eq_zero]

end Canon.ClarkMorrisonWalker
