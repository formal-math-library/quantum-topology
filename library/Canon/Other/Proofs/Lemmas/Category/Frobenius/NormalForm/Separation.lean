import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Evaluation

/-!
# Closed components tell invariants of words apart

Closing an output with `k` handles on it makes, for large `k`, either a closed component of large
genus or a component with `k` more handles. So the closed components after all such closings
determine an invariant, and a functor that separates closed states separates all words.

## Main definitions

* `FrobeniusWord.handlesWord`, `FrobeniusWord.closingWord`: handles, and closing every factor.

## Main results

* `FrobeniusWord.Invariant.ext_of_counit`: one output closed with any number of handles.
* `FrobeniusWord.invariant_eq_of_closingWord`, `invariant_eq_of_closed`: closed components after
  closings determine the invariant.
* `FrobeniusWord.invariant_eq_of_map_eval_eq`, `eval_eq_of_map_eval_eq`: separation by a functor.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FrobeniusWord

namespace Invariant

variable {m : ℕ}

/-- No handles added. -/
@[simp]
theorem addGenus_zero (i : Fin m) (U : Invariant m) : U.addGenus i 0 = U := by
  ext1
  · rfl
  · rfl
  · funext x
    exact ite_self _

/-- Handles added twice. -/
theorem addGenus_addGenus (i : Fin m) (a b : ℕ) (U : Invariant m) :
    (U.addGenus i a).addGenus i b = U.addGenus i (a + b) := by
  ext1
  · rfl
  · rfl
  · funext x
    by_cases hx : U.rel i x
    · exact (if_pos hx).trans ((congrArg (· + b) (if_pos hx)).trans
        ((Nat.add_assoc _ _ _).trans (if_pos hx).symm))
    · exact (if_neg hx).trans ((if_neg hx).trans (if_neg hx).symm)

/-- An invariant is determined by the effect of closing its first output with handles on it. -/
theorem ext_of_counit {U U' : Invariant (m + 1)}
    (h : ∀ k, (U.addGenus 0 k).counit = (U'.addGenus 0 k).counit) : U = U' := by
  classical
  set k := U.closed.sum + U'.closed.sum + ∑ i, U.genus i + ∑ i, U'.genus i + 1 with hk
  have hg (i : Fin (m + 1)) : U.genus i < k ∧ U'.genus i < k := by
    have h₁ := Finset.single_le_sum (f := U.genus) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := U'.genus) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hS {a : ℕ} (ha : a ∈ U.closed ∨ a ∈ U'.closed) : a < k := by
    rcases ha with ha | ha <;> have := Multiset.le_sum_of_mem ha <;> omega
  have e := h k
  by_cases hU : ∃ i : Fin m, U.rel 0 i.succ <;> by_cases hU' : ∃ i : Fin m, U'.rel 0 i.succ
  · rw [counit, if_pos (show ∃ i : Fin m, (U.addGenus 0 k).rel 0 i.succ from hU), counit,
      if_pos (show ∃ i : Fin m, (U'.addGenus 0 k).rel 0 i.succ from hU')] at e
    have hrel (x y : Fin m) : U.rel x.succ y.succ ↔ U'.rel x.succ y.succ :=
      Setoid.ext_iff.1 (congrArg rel e) x y
    have hx (x : Fin m) :
        (U.rel 0 x.succ ↔ U'.rel 0 x.succ) ∧ U.genus x.succ = U'.genus x.succ := by
      have ex := congrFun (congrArg genus e) x
      simp only [tail, comap, addGenus, Function.comp_apply] at ex
      have := hg x.succ
      split_ifs at ex with h₁ h₂ h₂ <;> first
        | exact ⟨iff_of_true h₁ h₂, by omega⟩
        | exact ⟨iff_of_false h₁ h₂, by omega⟩
        | omega
    ext1
    · exact (congrArg closed e :)
    · ext x y
      induction x using Fin.cases with
      | zero =>
        induction y using Fin.cases with
        | zero => exact iff_of_true (U.rel.refl _) (U'.rel.refl _)
        | succ y => exact (hx y).1
      | succ x =>
        induction y using Fin.cases with
        | zero => exact ⟨fun r => U'.rel.symm ((hx x).1.1 (U.rel.symm r)),
            fun r => U.rel.symm ((hx x).1.2 (U'.rel.symm r))⟩
        | succ y => exact hrel x y
    · funext x
      induction x using Fin.cases with
      | zero =>
        obtain ⟨i, hi⟩ := hU
        exact (U.genus_congr hi).trans ((hx i).2.trans (U'.genus_congr ((hx i).1.1 hi)).symm)
      | succ x => exact (hx x).2
  · exfalso
    rw [counit, if_pos (show ∃ i : Fin m, (U.addGenus 0 k).rel 0 i.succ from hU), counit,
      if_neg (show ¬∃ i : Fin m, (U'.addGenus 0 k).rel 0 i.succ from hU')] at e
    have := hS (a := U'.genus 0 + k) (Or.inl ((congrArg closed e).symm ▸ by
      simp [addClosed, tail, comap, addGenus]))
    omega
  · exfalso
    rw [counit, if_neg (show ¬∃ i : Fin m, (U.addGenus 0 k).rel 0 i.succ from hU), counit,
      if_pos (show ∃ i : Fin m, (U'.addGenus 0 k).rel 0 i.succ from hU')] at e
    have := hS (a := U.genus 0 + k) (Or.inr ((congrArg closed e) ▸ by
      simp [addClosed, tail, comap, addGenus]))
    omega
  · rw [counit, if_neg (show ¬∃ i : Fin m, (U.addGenus 0 k).rel 0 i.succ from hU), counit,
      if_neg (show ¬∃ i : Fin m, (U'.addGenus 0 k).rel 0 i.succ from hU'),
      tail_addGenus_zero k U (not_exists.1 hU), tail_addGenus_zero k U' (not_exists.1 hU')] at e
    have ec : (U.genus 0 + k) ::ₘ U.closed = (U'.genus 0 + k) ::ₘ U'.closed := by
      simpa [addClosed, tail, comap, addGenus] using congrArg closed e
    have h0 : U.genus 0 = U'.genus 0 := by
      have hmem : U.genus 0 + k ∈ (U'.genus 0 + k) ::ₘ U'.closed :=
        ec ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.1 hmem with h₁ | h₁
      · omega
      · have := hS (Or.inr h₁); omega
    rw [h0] at ec
    ext1
    · exact (Multiset.cons_inj_right _).1 ec
    · ext x y
      induction x using Fin.cases with
      | zero =>
        induction y using Fin.cases with
        | zero => exact iff_of_true (U.rel.refl _) (U'.rel.refl _)
        | succ y => exact iff_of_false (fun r => hU ⟨y, r⟩) fun r => hU' ⟨y, r⟩
      | succ x =>
        induction y using Fin.cases with
        | zero =>
          exact iff_of_false (fun r => hU ⟨x, U.rel.symm r⟩) fun r => hU' ⟨x, U'.rel.symm r⟩
        | succ y => exact Setoid.ext_iff.1 (congrArg rel e) x y
    · funext x
      induction x using Fin.cases with
      | zero => exact h0
      | succ x => exact congrFun (congrArg genus e) x

end Invariant

/-- Handles on the first factor. -/
def handlesWord (m : ℕ) : ℕ → FrobeniusWord (m + 1) (m + 1)
  | 0 => .id _
  | k + 1 => .comp (handlesWord m k) (.comp (.comul m) (.mul m))

/-- Handles on the first factor add to its genus. -/
theorem act_handlesWord {m : ℕ} (U : Invariant (m + 1)) :
    ∀ k : ℕ, (handlesWord m k).act U = U.addGenus 0 k
  | 0 => (U.addGenus_zero 0).symm
  | k + 1 => by
    rw [handlesWord, act, act_handlesWord U k, act, act, act,
      Invariant.mul_of_rel _ (Invariant.join_rel 0 _), Invariant.tail_join,
      Invariant.addGenus_addGenus]

/-- Handles and a counit on each factor. -/
def closingWord : ∀ {m : ℕ}, (Fin m → ℕ) → FrobeniusWord m 0
  | 0, _ => .id 0
  | m + 1, k => .comp (.comp (handlesWord m (k 0)) (.counit m)) (closingWord (k ∘ Fin.succ))

/-- The closed components left by closing every output with handles determine an invariant. -/
theorem invariant_eq_of_closingWord : ∀ {m : ℕ} {U U' : Invariant m},
    (∀ k : Fin m → ℕ, ((closingWord k).act U).closed = ((closingWord k).act U').closed) → U = U'
  | 0, U, U', h => by
    ext1
    · exact h fun i => i.elim0
    · ext x; exact x.elim0
    · funext x; exact x.elim0
  | m + 1, U, U', h => Invariant.ext_of_counit fun j => by
    refine invariant_eq_of_closingWord fun k => ?_
    have := h (Fin.cons j k)
    rwa [closingWord, Fin.cons_zero, show Fin.cons j k ∘ Fin.succ = k from
      funext fun i => Fin.cons_succ _ _ i, act, act, act_handlesWord, act, act, act,
      act_handlesWord, act] at this

/-- The closed components left by all words determine an invariant. -/
theorem invariant_eq_of_closed {m : ℕ} {U U' : Invariant m}
    (h : ∀ v : FrobeniusWord m 0, (v.act U).closed = (v.act U').closed) : U = U' :=
  invariant_eq_of_closingWord fun k => h (closingWord k)

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
  [MonObj A] [ComonObj A] [IsFrobeniusObj A] [IsCommMonObj A] {E : Type u'} [Category.{v'} E]

omit [SymmetricCategory C] [IsFrobeniusObj A] [IsCommMonObj A] in
open scoped MonObj ComonObj in
/-- A closed component acting on no factor is its scalar. -/
theorem closedAct_zero (g : ℕ) : closedAct A g 0 = genusState A g ≫ ε[A] := by
  simp only [closedAct, cons, counitHead, Category.assoc, tensorPow]
  rw [← comp_whiskerRight_assoc, whiskerRight_id]
  simp [unitors_equal, unitors_inv_equal]

/-- A functor that separates closed states separates the invariants of all words. -/
theorem invariant_eq_of_map_eval_eq (G : C ⥤ E)
    (hsep : ∀ U U' : Invariant 0, G.map (state A U) = G.map (state A U') → U.closed = U'.closed)
    {m : ℕ} {w w' : FrobeniusWord 0 m} (h : G.map (w.eval A) = G.map (w'.eval A)) :
    w.invariant = w'.invariant :=
  invariant_eq_of_closed fun v => hsep _ _ <| by
    rw [state_act, state_act, ← eval_eq_state, ← eval_eq_state, G.map_comp, G.map_comp, h]

/-- A functor that separates closed states is injective on the values of words. -/
theorem eval_eq_of_map_eval_eq (G : C ⥤ E)
    (hsep : ∀ U U' : Invariant 0, G.map (state A U) = G.map (state A U') → U.closed = U'.closed)
    {m : ℕ} {w w' : FrobeniusWord 0 m} (h : G.map (w.eval A) = G.map (w'.eval A)) :
    w.eval A = w'.eval A :=
  eval_eq_of_invariant_eq (invariant_eq_of_map_eval_eq G hsep h)

end Canon.FrobeniusWord
