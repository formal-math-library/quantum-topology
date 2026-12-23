/-
HNN extensions with several stable letters.
-/
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Data.Fintype.Basic

/-!
# Several stable letters

Given a group and finitely many pairs of embeddings of groups into it, there is a larger group with
one stable letter for each pair, in which a word with letters that lies in the group has two
neighbouring letters that cancel: Britton's lemma, by adjoining one letter after another.

## Main definitions

* `NormalSurfaces.Knottedness.HasPinch`: two neighbouring letters that cancel.

## Main results

* `NormalSurfaces.Knottedness.exists_tower`.
-/

namespace NormalSurfaces.Knottedness

open HNNExtension

universe u

variable {G : Type u} [Group G] {J : Type*} {K : J → Type*} [∀ j, Group (K j)]

/-- The value of a list of powers of stable letters, each followed by an element of the group. -/
def lettersValue {H : Type*} [Group H] (of : G →* H) (t : J → H) (l : List (J × ℤˣ × G)) : H :=
  (l.map fun x => t x.1 ^ (x.2.1 : ℤ) * of x.2.2).prod

/-- Somewhere a letter is followed by its inverse, and what is between lies in the subgroup past
which it moves. -/
def HasPinch (pos neg : ∀ j, K j →* G) (l : List (J × ℤˣ × G)) : Prop :=
  ∃ p q j e h h', l = p ++ (j, e, h) :: (j, -e, h') :: q ∧
    h ∈ toSubgroup (neg j).range (pos j).range e

/-- A pinch is one in a longer word. -/
theorem HasPinch.append {pos neg : ∀ j, K j →* G} {l : List (J × ℤˣ × G)}
    (h : HasPinch pos neg l) (m n : List (J × ℤˣ × G)) : HasPinch pos neg (m ++ l ++ n) := by
  obtain ⟨p, q, j, e, x, y, rfl, hx⟩ := h
  exact ⟨m ++ p, q ++ n, j, e, x, y, by simp, hx⟩

variable [DecidableEq J] {H : Type u} [Group H] (of₁ : G →* H) (t₁ : J → H) (a : J)

/-- The word seen with the single stable letter `a` over the group that has the others. -/
def splitLetters : List (J × ℤˣ × G) → H × List (ℤˣ × H)
  | [] => (1, [])
  | (j, e, h) :: r =>
    if j = a then (1, (e, of₁ h * (splitLetters r).1) :: (splitLetters r).2)
    else (t₁ j ^ (e : ℤ) * of₁ h * (splitLetters r).1, (splitLetters r).2)

/-- Letters other than `a` before a word multiply its first part. -/
theorem splitLetters_append {p : List (J × ℤˣ × G)} (hp : ∀ x ∈ p, x.1 ≠ a)
    (m : List (J × ℤˣ × G)) : splitLetters of₁ t₁ a (p ++ m) =
      (lettersValue of₁ t₁ p * (splitLetters of₁ t₁ a m).1, (splitLetters of₁ t₁ a m).2) := by
  induction p with
  | nil => simp [lettersValue]
  | cons x p ih =>
    obtain ⟨j, e, h⟩ := x
    rw [List.forall_mem_cons] at hp
    rw [List.cons_append, splitLetters, if_neg hp.1, ih hp.2]
    simp [lettersValue, mul_assoc]

variable {a}

/-- A cancellation of the single letter is a pinch, or the others between have one. -/
theorem hasPinch_of_not_isChain (pos neg : ∀ j, K j →* G) {s : Finset J}
    (hinj : Function.Injective of₁)
    (hs : ∀ g l, l ≠ [] → (∀ x ∈ l, x.1 ∈ s) → of₁ g * lettersValue of₁ t₁ l ∈ of₁.range →
      HasPinch pos neg l)
    {l : List (J × ℤˣ × G)} (hl : ∀ x ∈ l, x.1 = a ∨ x.1 ∈ s)
    (h : ¬ (splitLetters of₁ t₁ a l).2.IsChain fun x y =>
      x.2 ∈ toSubgroup (of₁.comp (neg a)).range (of₁.comp (pos a)).range x.1 → x.1 = y.1) :
    HasPinch pos neg l := by
  induction l with
  | nil => exact absurd List.isChain_nil h
  | cons x r ih =>
    obtain ⟨j, e, g⟩ := x
    rw [List.forall_mem_cons] at hl
    by_cases hj : j = a
    · subst hj
      rw [splitLetters, if_pos rfl, List.isChain_cons] at h
      by_cases hr : (splitLetters of₁ t₁ j r).2.IsChain fun x y =>
          x.2 ∈ toSubgroup (of₁.comp (neg j)).range (of₁.comp (pos j)).range x.1 → x.1 = y.1
      · obtain ⟨y, hy, hmem, hne⟩ : ∃ y ∈ (splitLetters of₁ t₁ j r).2.head?,
            of₁ g * (splitLetters of₁ t₁ j r).1 ∈
              toSubgroup (of₁.comp (neg j)).range (of₁.comp (pos j)).range e ∧ e ≠ y.1 := by
          by_contra hno
          push Not at hno
          exact h ⟨fun y hy hm => hno y hy hm, hr⟩
        obtain ⟨p, q, e', g', hp, rfl⟩ : ∃ p q e' g', (∀ z ∈ p, z.1 ≠ j) ∧
            r = p ++ (j, e', g') :: q := by
          clear ih h hl hr hmem hne
          induction r with
          | nil => simp [splitLetters] at hy
          | cons z r ih =>
            obtain ⟨i, e', g'⟩ := z
            by_cases hi : i = j
            · exact ⟨[], r, e', g', by simp, by simp [hi]⟩
            · rw [splitLetters, if_neg hi] at hy
              obtain ⟨p, q, e'', g'', hp, rfl⟩ := ih hy
              exact ⟨(i, e', g') :: p, q, e'', g'', by simpa [hi] using hp, rfl⟩
        rw [splitLetters_append of₁ t₁ j hp, splitLetters, if_pos rfl, List.head?_cons,
          Option.mem_some_iff] at hy
        subst hy
        rw [splitLetters_append of₁ t₁ j hp, splitLetters, if_pos rfl, mul_one] at hmem
        obtain rfl : e' = -e := Int.units_ne_iff_eq_neg.1 (Ne.symm hne)
        rcases eq_or_ne p [] with rfl | hpne
        · refine ⟨[], q, j, e, g, g', rfl, ?_⟩
          rcases Int.units_eq_one_or e with rfl | rfl <;>
            simp only [toSubgroup_one, toSubgroup_neg_one, lettersValue, List.map_nil,
              List.prod_nil, mul_one, MonoidHom.mem_range, MonoidHom.comp_apply] at hmem ⊢ <;>
            exact hmem.imp fun k hk => hinj hk
        · have hr' : HasPinch pos neg p := by
            refine hs g p hpne (fun z hz => ?_) ?_
            · exact (hl.2 z (List.mem_append_left _ hz)).resolve_left (hp z hz)
            · rcases Int.units_eq_one_or e with rfl | rfl <;>
                simp only [toSubgroup_one, toSubgroup_neg_one, MonoidHom.mem_range,
                  MonoidHom.comp_apply] at hmem ⊢ <;>
                obtain ⟨k, hk⟩ := hmem <;> exact ⟨_, hk⟩
          simpa using hr'.append [(j, e, g)] ((j, -e, g') :: q)
      · simpa using (ih hl.2 hr).append [(j, e, g)] []
    · rw [splitLetters, if_neg hj] at h
      simpa using (ih hl.2 h).append [(j, e, g)] []

omit [DecidableEq J] in
/-- **Britton's lemma for several letters**: there is a group over `G` with stable letters for the
pairs of embeddings, in which a word with letters that lies in `G` has a pinch. -/
theorem exists_tower [Finite J] (pos neg : ∀ j, K j →* G) (hpos : ∀ j, Function.Injective (pos j))
    (hneg : ∀ j, Function.Injective (neg j)) :
    ∃ (H : Type u) (_ : Group H) (of : G →* H) (t : J → H), Function.Injective of ∧
      (∀ j k, t j * of (neg j k) = of (pos j k) * t j) ∧
      ∀ g l, l ≠ [] → of g * lettersValue of t l ∈ of.range → HasPinch pos neg l := by
  classical
  cases nonempty_fintype J
  suffices ∀ s : Finset J, ∃ (H : Type u) (_ : Group H) (of : G →* H) (t : J → H),
      Function.Injective of ∧ (∀ j ∈ s, ∀ k, t j * of (neg j k) = of (pos j k) * t j) ∧
      ∀ g l, l ≠ [] → (∀ x ∈ l, x.1 ∈ s) → of g * lettersValue of t l ∈ of.range →
        HasPinch pos neg l by
    obtain ⟨H, i, of, t, h₁, h₂, h₃⟩ := this Finset.univ
    exact ⟨H, i, of, t, h₁, fun j => h₂ j (Finset.mem_univ _),
      fun g l hl => h₃ g l hl fun x _ => Finset.mem_univ _⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨G, inferInstance, MonoidHom.id G, fun _ => 1, fun _ _ h => h, by simp, ?_⟩
    intro g l hl hmem
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    simpa using hmem x (List.mem_cons_self)
  | insert a s ha ih =>
    obtain ⟨H₁, i₁, of₁, t₁, hinj, hrel, hs⟩ := ih
    have hA : Function.Injective (of₁.comp (neg a)) := hinj.comp (hneg a)
    have hB : Function.Injective (of₁.comp (pos a)) := hinj.comp (hpos a)
    let φ := (MonoidHom.ofInjective hA).symm.trans (MonoidHom.ofInjective hB)
    let H := HNNExtension H₁ (of₁.comp (neg a)).range (of₁.comp (pos a)).range φ
    let t : J → H := Function.update (fun j => HNNExtension.of (t₁ j)) a HNNExtension.t
    refine ⟨H, inferInstance, HNNExtension.of.comp of₁, t, (of_injective φ).comp hinj, ?_, ?_⟩
    · intro j hj k
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have hk := t_mul_of (φ := φ) (MonoidHom.ofInjective hA k)
        simp only [t, Function.update_self, MonoidHom.comp_apply]
        simpa [φ, MonoidHom.ofInjective_apply] using hk
      · have hja : j ≠ a := fun e => ha (e ▸ hj)
        simp only [t, Function.update_of_ne hja, MonoidHom.comp_apply, ← map_mul, hrel j hj k]
    · intro g l hl hmem hval
      have hmem' : ∀ x ∈ l, x.1 = a ∨ x.1 ∈ s := fun x hx => Finset.mem_insert.1 (hmem x hx)
      have hvalue : ∀ m, lettersValue (HNNExtension.of.comp of₁) t m =
          HNNExtension.of (splitLetters of₁ t₁ a m).1 *
            ((splitLetters of₁ t₁ a m).2.map fun x =>
              (HNNExtension.t : H) ^ (x.1 : ℤ) * HNNExtension.of x.2).prod := by
        intro m
        induction m with
        | nil => simp [lettersValue, splitLetters]
        | cons x m ihm =>
          obtain ⟨j, e, h⟩ := x
          simp only [lettersValue, List.map_cons, List.prod_cons] at ihm ⊢
          rw [ihm]
          by_cases hj : j = a
          · subst hj
            simp [splitLetters, t, mul_assoc]
          · simp [splitLetters, hj, t, mul_assoc, map_zpow]
      by_cases hchain : (splitLetters of₁ t₁ a l).2.IsChain fun x y =>
          x.2 ∈ toSubgroup (of₁.comp (neg a)).range (of₁.comp (pos a)).range x.1 → x.1 = y.1
      · have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ
          ⟨of₁ g * (splitLetters of₁ t₁ a l).1, (splitLetters of₁ t₁ a l).2, hchain⟩ (by
            obtain ⟨y, hy⟩ := hval
            refine ⟨of₁ y, ?_⟩
            rw [hvalue] at hy
            simpa [NormalWord.ReducedWord.prod, mul_assoc] using hy)
        dsimp only at hnil
        have hall : ∀ x ∈ l, x.1 ≠ a := by
          clear hval hchain hl hmem hmem'
          induction l with
          | nil => simp
          | cons x l ihl =>
            obtain ⟨j, e, h⟩ := x
            by_cases hj : j = a
            · simp [splitLetters, hj] at hnil
            · simpa [hj] using ihl (by simpa [splitLetters, hj] using hnil)
        refine hs g l hl (fun x hx => (hmem' x hx).resolve_left (hall x hx)) ?_
        obtain ⟨y, hy⟩ := hval
        refine ⟨y, of_injective φ ?_⟩
        have e := splitLetters_append of₁ t₁ a hall []
        rw [List.append_nil] at e
        rw [hvalue, hnil, e] at hy
        simpa [splitLetters] using hy
      · exact hasPinch_of_not_isChain of₁ t₁ pos neg hinj hs hmem' hchain

end NormalSurfaces.Knottedness
