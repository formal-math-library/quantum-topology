import Canon.Lemmas.SatakeTheory.Existence.Joins.Words

/-!
# Two steps joined before the others

In a join of steps with one label, two steps that follow each other and go to one output can be
joined first, to a step with two labels, in their order.

## Main definitions and results

* `SatakeTheory.pairJoin`: the join of two of some steps, in one of the two orders.
* `SatakeTheory.pairRest`: the join of the result with the other steps.
* `SatakeTheory.pairJoin_pairRest`: the word that these two maps compose to.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap)

noncomputable section

namespace SatakeTheory

variable {X : FactorisationOperad.{w}} {m : ℕ} (p q : Fin m)

/-- Two of some steps joined to one step with two labels, at the first position.  The others keep
their labels, and the positions of the two are left to colours of base kind. -/
def pairJoined : FactorisationOperad.{w} where
  index := FinPtd.of (m + 1)
  colour := (Fin.cons (.whole 1 true) fun a => .whole 0 (decide (a ≠ p ∧ a ≠ q)) :
    Fin (m + 1) → FactorisationColour.{w})

variable {p q}

/-- The new position of a step. -/
def pairPosition (p q a : Fin m) : Fin (m + 1) := if a = p ∨ a = q then 0 else a.succ

theorem pairPosition_eq_zero {a : Fin m} : pairPosition p q a = 0 ↔ a = p ∨ a = q := by
  unfold pairPosition
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (Fin.succ_ne_zero a) h

theorem pairPosition_eq_succ {a b : Fin m} (h : pairPosition p q a = b.succ) :
    a = b ∧ a ≠ p ∧ a ≠ q := by
  unfold pairPosition at h
  split_ifs at h with h'
  · exact (Fin.succ_ne_zero b h.symm).elim
  · exact ⟨Fin.succ_injective _ h, not_or.1 h'⟩

/-- Joining two of some steps in a given order. -/
def pairJoin (hpq : p ≠ q) (s : Equiv.Perm (Fin 2)) : steps.{w} m ⟶ pairJoined p q :=
  rankedMap (fun a : Fin m => some (pairPosition p q a))
    (fun (a : Fin m) b _ _ => Fin.cases (motive := fun b => ((pairJoined.{w} p q).colour b).Label)
      (if a = p then (0 : Fin 2) else 1) (fun _ => (0 : Fin 1)) b)
    (fun _ _ _ _ _ _ => trivial)
    (fun (a : Fin m) (b : Fin (m + 1)) h hk => by
      cases b using Fin.cases with
      | zero => cases hk
      | succ b =>
        obtain ⟨rfl, hp, hq⟩ := pairPosition_eq_succ (Option.some_injective _ h)
        exact absurd ⟨hp, hq⟩ (of_decide_eq_false hk))
    (fun (b : Fin (m + 1)) hk j => by
      cases b using Fin.cases with
      | zero =>
        change Fin 2 at j
        by_cases hj : j = 0
        · exact ⟨p, congrArg some (pairPosition_eq_zero.2 (Or.inl rfl)), 0, rfl,
            (if_pos rfl).trans hj.symm⟩
        · exact ⟨q, congrArg some (pairPosition_eq_zero.2 (Or.inr rfl)), 0, rfl,
            (if_neg hpq.symm).trans (Fin.eq_one_of_ne_zero j hj).symm⟩
      | succ b =>
        exact ⟨b, congrArg some (if_neg (not_or.2 (of_decide_eq_true hk))), 0, rfl,
          Subsingleton.elim (α := Fin 1) _ _⟩)
    (fun a : Fin m => if a = p then (s 0 : ℕ) else s 1)
    fun (a : Fin m) (a' : Fin m) (b : Fin (m + 1)) _ _ h h' hs => by
      cases b using Fin.cases with
      | zero =>
        have hne : (s 0 : ℕ) ≠ s 1 := fun h => absurd (s.injective (Fin.ext h)) (by decide)
        rcases pairPosition_eq_zero.1 (Option.some_injective _ h) with rfl | rfl <;>
          rcases pairPosition_eq_zero.1 (Option.some_injective _ h') with rfl | rfl
        · rfl
        · rw [if_pos rfl, if_neg hpq.symm] at hs
          exact (hne hs).elim
        · rw [if_pos rfl, if_neg hpq.symm] at hs
          exact (hne hs.symm).elim
        · rfl
      | succ b =>
        exact (pairPosition_eq_succ (Option.some_injective _ h)).1.trans
          (pairPosition_eq_succ (Option.some_injective _ h')).1.symm

/-- The position of the output over which a step lies once two of them are joined. -/
def pairIndex (p q : Fin m) (φ : Fin m → HeckeLabel X) :
    Fin (m + 1) → Option (Fin X.index.card) :=
  Fin.cases (some (φ p).1.1) fun a => if a = p ∨ a = q then none else some (φ a).1.1

theorem pairIndex_succ {φ : Fin m → HeckeLabel X} {a : Fin m} {b : Fin X.index.card}
    (h : pairIndex p q φ a.succ = some b) : (a ≠ p ∧ a ≠ q) ∧ (φ a).1.1 = b := by
  change (if a = p ∨ a = q then none else some (φ a).1.1) = some b at h
  split_ifs at h with h'
  exact ⟨not_or.1 h', Option.some_injective _ h⟩

/-- The join of two joined steps with the others. -/
def pairRest (φ : Fin m → HeckeLabel X) (hφ : Function.Surjective φ)
    (hpq : (φ q).1.1 = (φ p).1.1) (r : Fin (m + 1) → ℕ) (hr : Function.Injective r) :
    pairJoined.{w} p q ⟶ X :=
  rankedMap (pairIndex p q φ)
    (fun x b => Fin.cases (motive := fun x => pairIndex p q φ x = some b →
        ((pairJoined.{w} p q).colour x).Label → (X.colour b).Label)
      (fun h (k : Fin 2) => if k = 0 then Fin.cast (by rw [← Option.some_injective _ h]) (φ p).2
        else Fin.cast (by rw [← Option.some_injective _ h, hpq]) (φ q).2)
      (fun a h _ => Fin.cast (by rw [(pairIndex_succ h).2]) (φ a).2) x)
    (fun x _ _ _ _ _ => by cases x using Fin.cases <;> trivial)
    (fun x b h hk => by
      cases x using Fin.cases with
      | zero =>
        obtain rfl := Option.some_injective _ h
        cases hk.symm.trans (φ p).1.2
      | succ a =>
        obtain ⟨-, rfl⟩ := pairIndex_succ h
        cases hk.symm.trans (φ a).1.2)
    (fun b hk j => by
      obtain ⟨a, ha⟩ := hφ ⟨⟨b, hk⟩, j⟩
      have key : ∀ (x : HeckeLabel X), x = ⟨⟨b, hk⟩, j⟩ → ∃ h : x.1.1 = b,
          Fin.cast (by rw [h]) x.2 = j := by
        rintro x rfl
        exact ⟨rfl, rfl⟩
      obtain ⟨h, hj⟩ := key _ ha
      by_cases hp : a = p
      · subst hp
        exact ⟨(0 : Fin (m + 1)), congrArg some h, (0 : Fin 2), rfl, hj⟩
      by_cases hq : a = q
      · subst hq
        exact ⟨(0 : Fin (m + 1)), congrArg some (hpq.symm.trans h), (1 : Fin 2), rfl,
          hj⟩
      · exact ⟨(a.succ : Fin (m + 1)), (if_neg (not_or.2 ⟨hp, hq⟩)).trans (congrArg some h),
          (0 : Fin 1), decide_eq_true ⟨hp, hq⟩, hj⟩)
    r fun _ _ _ _ _ _ _ h => hr h

theorem pairIndex_pairPosition {φ : Fin m → HeckeLabel X} (hpq : (φ q).1.1 = (φ p).1.1)
    (a : Fin m) : pairIndex p q φ (pairPosition p q a) = some (φ a).1.1 := by
  unfold pairPosition
  split_ifs with h
  · rcases h with rfl | rfl
    · rfl
    · exact congrArg some hpq.symm
  · exact if_neg h

/-- **Two steps may be joined before the others** when no other step comes between them. -/
theorem pairJoin_pairRest (hne : p ≠ q) (s : Equiv.Perm (Fin 2)) (φ : Fin m → HeckeLabel X)
    (hφ : Function.Surjective φ) (hpq : (φ q).1.1 = (φ p).1.1) (r : Fin (m + 1) → ℕ)
    (hr : Function.Injective r) (o : Equiv.Perm (Fin m))
    (h₁ : ∀ a a', pairPosition p q a ≠ pairPosition p q a' → o a < o a' →
      r (pairPosition p q a) < r (pairPosition p q a'))
    (h₂ : o p < o q → s 0 < s 1) (h₃ : o q < o p → s 1 < s 0) :
    pairJoin.{w} hne s ≫ pairRest φ hφ hpq r hr = word φ hφ o := by
  symm
  have hlab : ∀ (a : Fin m) (x : Fin (m + 1)) (hx : pairPosition p q a = x) b
      (h : pairIndex p q φ x = some b) (h' : (φ a).1.1 = b),
        (pairRest.{w} φ hφ hpq r hr).label x b h
          ((pairJoin.{w} hne s).label a x (congrArg some hx) 0) =
            Fin.cast (by rw [h']) (φ a).2 := by
    intro a x hx b h h'
    cases x using Fin.cases with
    | zero =>
      rcases pairPosition_eq_zero.1 hx with rfl | rfl
      · change (if (if a = a then (0 : Fin 2) else 1) = 0 then _ else _) = _
        rw [if_pos (if_pos rfl)]
      · change (if (if a = p then (0 : Fin 2) else 1) = 0 then _ else _) = _
        rw [if_neg (by rw [if_neg hne.symm]; decide)]
    | succ x =>
      obtain ⟨rfl, -⟩ := pairPosition_eq_succ hx
      rfl
  refine hom_ext_of_before (funext fun (a : Fin m) => (pairIndex_pairPosition hpq a).symm)
    (fun (a : Fin m) b h h' i => ?_) fun b j (a : Fin m) (a' : Fin m) h => ?_
  · exact ((Hom.comp_label (pairJoin hne s) (pairRest φ hφ hpq r hr) (a := a)
      (b := pairPosition p q a) rfl h' i).trans (hlab a _ rfl b
        ((pairIndex_pairPosition hpq a).trans h) (Option.some_injective _ h))).symm
  · obtain ⟨hm, hm', hlt⟩ := h
    have key : ∀ {i : Fin m}, Meets (word φ hφ o).index (word φ hφ o).label b j i →
        ∃ h : pairIndex p q φ (pairPosition p q i) = some b, (X.colour b).cluster
          ((pairRest.{w} φ hφ hpq r hr).label (pairPosition p q i) b h
            ((pairJoin.{w} hne s).label i (pairPosition p q i) rfl 0)) j := fun {i} hi => by
      obtain ⟨h, hi⟩ := meets_word.1 hi
      have h' := (pairIndex_pairPosition hpq i).trans (congrArg some h)
      exact ⟨h', (hlab i _ rfl b h' h).symm ▸ hi⟩
    obtain ⟨hb, hj⟩ := key hm
    obtain ⟨hb', hj'⟩ := key hm'
    refine ⟨(meets_comp_iff _ _).2 ⟨rfl, _, rfl, hb, 0, hj⟩,
      (meets_comp_iff _ _).2 ⟨rfl, _, rfl, hb', 0, hj'⟩, ?_⟩
    have hk : ∀ i : Fin m, ((pairJoined.{w} p q).colour (pairPosition p q i)).isHecke = true :=
      fun i => (pairJoin.{w} hne s).hecke_of_meets (a := i) rfl rfl
    by_cases h : pairPosition p q a = pairPosition p q a'
    · have h₀ : pairPosition p q a = 0 := by
        generalize hx : pairPosition p q a = x at h ⊢
        cases x using Fin.cases with
        | zero => rfl
        | succ x =>
          rw [(pairPosition_eq_succ hx).1, (pairPosition_eq_succ h.symm).1] at hlt
          exact (lt_irrefl _ hlt).elim
      have hcl : ∀ x : Fin (m + 1), x = 0 → ∀ i j, ((pairJoined.{w} p q).colour x).cluster i j := by
        rintro _ rfl _ _
        trivial
      refine Or.inl ⟨pairPosition p q a, hb, _, rfl, congrArg some h.symm, hj,
        ⟨rfl, rfl, 0, hcl _ h₀ _ _⟩, ⟨rfl, congrArg some h.symm, 0, hcl _ h₀ _ _⟩, ?_⟩
      have hne' : a ≠ a' := fun e => lt_irrefl _ (e ▸ hlt)
      change (if a = p then (s 0 : ℕ) else s 1) < if a' = p then (s 0 : ℕ) else s 1
      rcases pairPosition_eq_zero.1 h₀ with rfl | rfl <;>
        rcases pairPosition_eq_zero.1 (h.symm.trans h₀) with rfl | rfl
      · exact (hne' rfl).elim
      · rw [if_pos rfl, if_neg hne.symm]
        exact h₂ hlt
      · rw [if_pos rfl, if_neg hne.symm]
        exact h₃ hlt
      · exact (hne' rfl).elim
    · exact Or.inr ⟨_, _, rfl, rfl, ⟨hk a, hb, _, hj⟩, ⟨hk a', hb', _, hj'⟩, h₁ a a' h hlt⟩

end SatakeTheory
