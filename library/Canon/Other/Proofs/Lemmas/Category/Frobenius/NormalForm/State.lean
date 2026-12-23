import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Invariant
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Split

/-!
# The normal form of an invariant

An invariant has a standard state: the first output is split off another output of its component,
or is a new factor with the handles of its component when it is alone there, and the closed
components act at the end of this recursion. The operations on invariants match the operations on
these states.

## Main definitions

* `FrobeniusWord.state`: the standard state of an invariant.

## Main results

* `FrobeniusWord.split_congr`: the output to split off may be any one of the component.
* `FrobeniusWord.state_comap_swap`, `state_counit`, `state_addGenus`: exchanges, counits and
  handles.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Def

variable [BraidedCategory C] (A : C) [MonObj A] [ComonObj A]

instance leftCommutative_closedAct :
    LeftCommutative fun g (f : tensorPow A 0 ⟶ tensorPow A 0) => f ≫ closedAct A g 0 :=
  ⟨fun g h f => by
    simp only [Category.assoc]
    rw [← closedAct_comp g (closedAct A h 0)]⟩

/-- The standard state of an invariant. -/
noncomputable def state : ∀ {m : ℕ}, Invariant m → (tensorPow A 0 ⟶ tensorPow A m)
  | 0, U => U.closed.foldr (fun g f => f ≫ closedAct A g 0) (𝟙 _)
  | m + 1, U =>
    haveI := Classical.dec (∃ i : Fin m, U.rel 0 i.succ)
    if h : ∃ i : Fin m, U.rel 0 i.succ then state U.tail ≫ split A h.choose
    else state U.tail ≫ cons A (U.genus 0) m

theorem state_succ_of_not_rel {m : ℕ} (U : Invariant (m + 1))
    (h : ∀ i : Fin m, ¬U.rel 0 i.succ) :
    state A U = state A U.tail ≫ cons A (U.genus 0) m := by
  rw [state, dif_neg (not_exists.2 h)]

/-- A further closed component acts after the state. -/
theorem state_addClosed : ∀ {m : ℕ} (g : ℕ) (U : Invariant m),
    state A (U.addClosed g) = state A U ≫ closedAct A g m := by
  intro m
  induction m with
  | zero => exact fun g U => Multiset.foldr_cons _ _ _ _
  | succ m ih =>
    intro g U
    have ht : (U.addClosed g).tail = U.tail.addClosed g := rfl
    by_cases h : ∃ i : Fin m, U.rel 0 i.succ
    · rw [state, dif_pos (show ∃ i : Fin m, (U.addClosed g).rel 0 i.succ from h), ht, ih, state,
        dif_pos h, Category.assoc, Category.assoc, ← closedAct_comp]
      rfl
    · rw [state, dif_neg (show ¬∃ i : Fin m, (U.addClosed g).rel 0 i.succ from h), ht, ih, state,
        dif_neg h, Category.assoc, Category.assoc, ← closedAct_comp]
      rfl

end Def

variable [SymmetricCategory C] {A : C} [MonObj A] [ComonObj A] [IsFrobeniusObj A] [IsCommMonObj A]
variable {m : ℕ}

/-- Outputs of one component may be split alike. -/
theorem split_congr (U : Invariant m) {i j : Fin m} (hij : U.rel i j) :
    state A U ≫ split A i = state A U ≫ split A j := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    have key {i j : Fin m} (hij : U.tail.rel i j) :
        state A U ≫ split A i.succ = state A U ≫ split A j.succ := by
      by_cases h : ∃ r : Fin m, U.rel 0 r.succ
      · rw [state, dif_pos h, split_succ, split_succ, Category.assoc, Category.assoc,
          split_lift_split, split_lift_split, reassoc_of% (ih U.tail hij)]
      · rw [state, dif_neg h, split_succ, split_succ, Category.assoc, Category.assoc,
          cons_lift_assoc, cons_lift_assoc, reassoc_of% (ih U.tail hij)]
    have key0 {j : Fin m} (hj : U.rel 0 j.succ) :
        state A U ≫ split A (0 : Fin (m + 1)) = state A U ≫ split A j.succ := by
      have h : ∃ r : Fin m, U.rel 0 r.succ := ⟨j, hj⟩
      have hr : U.tail.rel h.choose j := U.rel.trans (U.rel.symm h.choose_spec) hj
      rw [state, dif_pos h, split_zero, split_succ, Category.assoc, Category.assoc,
        split_comulHead, split_lift_split, reassoc_of% (ih U.tail hr)]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact key0 hij
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (key0 (U.rel.symm hij)).symm
      | succ j => exact key hij

/-- The state when the first output shares its component with another. -/
theorem state_succ_of_rel (U : Invariant (m + 1)) {i : Fin m} (h : U.rel 0 i.succ) :
    state A U = state A U.tail ≫ split A i := by
  have hi : ∃ r : Fin m, U.rel 0 r.succ := ⟨i, h⟩
  rw [state, dif_pos hi]
  exact split_congr U.tail (U.rel.trans (U.rel.symm hi.choose_spec) h)

omit [IsFrobeniusObj A] [IsCommMonObj A] in
/-- A new component is a new factor. -/
theorem state_cons (g : ℕ) (U : Invariant m) : state A (U.cons g) = state A U ≫ cons A g m := by
  rw [state_succ_of_not_rel A _ (U.cons_not_rel g)]
  rfl

/-- A new output of a component is a splitting. -/
theorem state_join (i : Fin m) (U : Invariant m) :
    state A (U.join i) = state A U ≫ split A i := by
  rw [state_succ_of_rel _ (U.join_rel i), Invariant.tail_join]

/-- A counit closes the component of an output that is alone and forgets it otherwise. -/
theorem state_counit (U : Invariant (m + 1)) :
    state A U.counit = state A U ≫ counitHead A m := by
  by_cases h : ∃ i : Fin m, U.rel 0 i.succ
  · obtain ⟨i, hi⟩ := h
    rw [Invariant.counit, if_pos ⟨i, hi⟩, state_succ_of_rel U hi, Category.assoc,
      split_counitHead, Category.comp_id]
  · rw [Invariant.counit, if_neg h, state_addClosed, state_succ_of_not_rel A U (not_exists.1 h),
      Category.assoc]
    rfl

/-- The states follow exchanges of the first two outputs. -/
theorem state_comap_swap_zero (U : Invariant (m + 1 + 1)) :
    state A (U.comap (Equiv.swap 0 1)) = state A U ≫ swapHead A m := by
  have hs (x : Fin m) : Equiv.swap (0 : Fin (m + 1 + 1)) 1 x.succ.succ = x.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
  have ht : (U.comap (Equiv.swap 0 1)).tail.tail = U.tail.tail := by
    show U.comap (Equiv.swap 0 1 ∘ Fin.succ ∘ Fin.succ) = U.comap (Fin.succ ∘ Fin.succ)
    exact congrArg U.comap (funext hs)
  by_cases h01 : U.rel 0 1
  · rw [show U.comap (Equiv.swap 0 1) = U from ?_,
      state_succ_of_rel U (i := 0) (by exact h01), Category.assoc, split_zero, comulHead_swapHead]
    refine (Invariant.comap_congr (f' := fun x => x) U fun x => ?_).trans rfl
    induction x using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; exact U.rel.symm h01
    | succ x =>
      induction x using Fin.cases with
      | zero => exact (Equiv.swap_apply_right (0 : Fin (m + 1 + 1)) 1).symm ▸ h01
      | succ x => rw [hs]
  · set V := U.comap (Equiv.swap 0 1)
    have h01' : ¬V.rel 0 1 := fun e => by
      change U.rel (Equiv.swap 0 1 0) (Equiv.swap 0 1 1) at e
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at e
      exact h01 (U.rel.symm e)
    have hV0 (x : Fin m) : V.rel 0 x.succ.succ ↔ U.tail.rel 0 x.succ := by
      show U.rel (Equiv.swap 0 1 0) (Equiv.swap 0 1 x.succ.succ) ↔ U.rel 1 x.succ.succ
      rw [Equiv.swap_apply_left, hs]
    have hV1 (x : Fin m) : V.tail.rel 0 x.succ ↔ U.rel 0 x.succ.succ := by
      show U.rel (Equiv.swap 0 1 1) (Equiv.swap 0 1 x.succ.succ) ↔ U.rel 0 x.succ.succ
      rw [Equiv.swap_apply_right, hs]
    have hg0 : V.genus 0 = U.tail.genus 0 := by
      show U.genus (Equiv.swap 0 1 0) = U.genus 1
      rw [Equiv.swap_apply_left]
    have hg1 : V.tail.genus 0 = U.genus 0 := by
      show U.genus (Equiv.swap 0 1 1) = U.genus 0
      rw [Equiv.swap_apply_right]
    have lone {W : Invariant (m + 1 + 1)} (h : ¬W.rel 0 1)
        (h' : ∀ x : Fin m, ¬W.rel 0 x.succ.succ) (i : Fin (m + 1)) : ¬W.rel 0 i.succ := by
      induction i using Fin.cases with
      | zero => exact h
      | succ x => exact h' x
    by_cases hi : ∃ x : Fin m, U.rel 0 x.succ.succ <;>
      by_cases hj : ∃ x : Fin m, U.tail.rel 0 x.succ
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨j, hj⟩ := hj
      rw [state_succ_of_rel U hi, state_succ_of_rel U.tail hj, state_succ_of_rel V ((hV0 j).2 hj),
        state_succ_of_rel V.tail ((hV1 i).2 hi), ht]
      simp only [split_succ, Category.assoc, split_lift_split]
    · obtain ⟨i, hi⟩ := hi
      rw [state_succ_of_rel U hi, state_succ_of_not_rel A U.tail (not_exists.1 hj),
        state_succ_of_not_rel A V (lone h01' fun x e => hj ⟨x, (hV0 x).1 e⟩),
        state_succ_of_rel V.tail ((hV1 i).2 hi), ht, hg0]
      simp only [split_succ, Category.assoc, swapHead_swapHead, Category.comp_id, cons_lift]
    · obtain ⟨j, hj⟩ := hj
      rw [state_succ_of_not_rel A U (lone h01 fun x e => hi ⟨x, e⟩), state_succ_of_rel U.tail hj,
        state_succ_of_rel V ((hV0 j).2 hj),
        state_succ_of_not_rel A V.tail (fun x e => hi ⟨x, (hV1 x).1 e⟩), ht, hg1]
      simp only [split_succ, Category.assoc, cons_lift_assoc]
    · rw [state_succ_of_not_rel A U (lone h01 fun x e => hi ⟨x, e⟩),
        state_succ_of_not_rel A U.tail (not_exists.1 hj),
        state_succ_of_not_rel A V (lone h01' fun x e => hj ⟨x, (hV0 x).1 e⟩),
        state_succ_of_not_rel A V.tail (fun x e => hi ⟨x, (hV1 x).1 e⟩), ht, hg0, hg1]
      simp only [Category.assoc, cons_swapHead, cons_lift]

/-- The states follow exchanges of neighbouring outputs. -/
theorem state_comap_swap (k : Fin m) (U : Invariant (m + 1)) :
    state A (U.comap (Equiv.swap k.castSucc k.succ)) = state A U ≫ swapAt A k := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    induction k using Fin.cases with
    | zero => exact state_comap_swap_zero U
    | succ k =>
      set σ := Equiv.swap k.succ.castSucc k.succ.succ with hσ
      set τ := Equiv.swap k.castSucc k.succ with hτ
      have hs (x : Fin (m + 1)) : σ x.succ = (τ x).succ := by
        rw [hσ, hτ, Fin.castSucc_succ, Function.Injective.swap_apply (Fin.succ_injective _)]
      have h0 : σ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero _).symm
      have ht : (U.comap σ).tail = U.tail.comap τ := by
        show U.comap (σ ∘ Fin.succ) = U.comap (Fin.succ ∘ τ)
        exact congrArg U.comap (funext hs)
      by_cases h : ∃ i : Fin (m + 1), U.rel 0 i.succ
      · obtain ⟨i, hi⟩ := h
        have hi' : (U.comap σ).rel 0 (τ i).succ := by
          show U.rel (σ 0) (σ (τ i).succ)
          rwa [h0, hs, hτ, Equiv.swap_apply_self]
        rw [state_succ_of_rel U hi, state_succ_of_rel _ hi', ht, hτ, ih, swapAt_succ,
          Category.assoc, Category.assoc, split_swapAt]
      · have hn (i : Fin (m + 1)) : ¬(U.comap σ).rel 0 i.succ := fun e => h ⟨τ i, by
          rw [← hs, ← h0]; exact e⟩
        have hg : (U.comap σ).genus 0 = U.genus 0 := congrArg U.genus h0
        rw [state_succ_of_not_rel A U (not_exists.1 h), state_succ_of_not_rel A _ hn, ht, hg,
          hτ, ih, swapAt_succ, Category.assoc, Category.assoc, cons_lift]

end Canon.FrobeniusWord
