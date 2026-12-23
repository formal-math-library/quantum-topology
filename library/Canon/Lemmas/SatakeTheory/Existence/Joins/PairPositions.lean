import Canon.Lemmas.SatakeTheory.Existence.Joins.PairJoin
import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions

/-!
# The positions of a pair of joined steps

When two of several steps are joined first, the step that results is their join in the given order,
and the others do not see this order.

## Main results

* `SatakeTheory.pairJoin_positionMap_zero`, `SatakeTheory.pairJoin_positionMap`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap)

noncomputable section

namespace SatakeTheory

variable {m : ℕ} {p q : Fin m}

/-- Two different steps. -/
def pairEmbedding (hne : p ≠ q) : Fin 2 ↪ Fin m where
  toFun := ![p, q]
  inj' i i' h := by
    fin_cases i <;> fin_cases i' <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim

/-- The joined steps alone. -/
theorem pairJoin_positionMap_zero (hne : p ≠ q) (s : Equiv.Perm (Fin 2)) :
    pairJoin.{w} hne s ≫ positionMap (pairJoined p q) (0 : Fin (m + 1)) =
      selectSteps (pairEmbedding hne) ≫ joinSteps 1 s := by
  let e := pairEmbedding hne
  have h₀ : ∀ i : Fin 2, pairPosition p q (e i) = 0 := fun i =>
    pairPosition_eq_zero.2 (by fin_cases i; exacts [Or.inl rfl, Or.inr rfl])
  have he : ∀ {a}, pairPosition p q a = 0 → ∃ i, e i = a := fun h => by
    rcases pairPosition_eq_zero.1 h with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hif : ∀ {α : Type} (x : Fin 2 → α) i, (if e i = p then x 0 else x 1) = x i := fun x i => by
    fin_cases i
    exacts [if_pos rfl, if_neg hne.symm]
  refine hom_ext_of_before (funext fun (a : Fin m) => ?_) (fun (a : Fin m) b h h' i => ?_)
    fun b j (a : Fin m) (a' : Fin m) h => ?_
  · change positionIndex (0 : Fin (m + 1)) (pairPosition p q a) =
      ((selectSteps.{w} e).index a).bind fun _ => some (0 : Fin 1)
    by_cases ha : pairPosition p q a = 0
    · obtain ⟨i, rfl⟩ := he ha
      rw [h₀, selectSteps_index.{w} e i]
      rfl
    · rw [positionIndex, if_neg ha, show (selectSteps.{w} e).index a = none from
        dif_neg fun ⟨i, hi⟩ => ha (hi ▸ h₀ i)]
      rfl
  · obtain ⟨i', hi, hi'⟩ := exists_of_comp_eq_some h'
    obtain rfl := eq_of_selectSteps_index hi
    refine (Hom.comp_label (pairJoin hne s) (positionMap (pairJoined p q) (0 : Fin (m + 1)))
      (a := e i') (b := (0 : Fin (m + 1))) (c := b) (congrArg some (h₀ i'))
      (positionIndex_self (0 : Fin (m + 1)) b) i).trans (Eq.trans ?_
      (Hom.comp_label (selectSteps e) (joinSteps 1 s) hi hi' i).symm)
    exact hif (fun i => i) i'
  · obtain ⟨-, -, ⟨x, hx, i, hxa, hxa', -, -, -, hlt⟩ | ⟨_, _, _, _, h⟩⟩ := h
    · obtain rfl : x = (0 : Fin (m + 1)) := eq_of_positionIndex hx
      obtain ⟨i, rfl⟩ := he (Option.some_injective _ hxa)
      obtain ⟨i', rfl⟩ := he (Option.some_injective _ hxa')
      have hlt' : (s i : ℕ) < s i' := by
        have h := hlt
        change (if e i = p then (s 0 : ℕ) else s 1) < (if e i' = p then (s 0 : ℕ) else s 1) at h
        rwa [hif (fun i => (s i : ℕ)), hif (fun i => (s i : ℕ))] at h
      have hm : ∀ i, Meets (selectSteps.{w} e ≫ joinSteps 1 s).index
          (selectSteps.{w} e ≫ joinSteps 1 s).label b j (e i) := fun i =>
        (meets_comp_iff (selectSteps e) (joinSteps 1 s)).2 ⟨rfl, i, selectSteps_index.{w} e i,
          congrArg some (Subsingleton.elim (α := Fin 1) _ _), (0 : Fin 1), trivial⟩
      exact ⟨hm i, hm i', Or.inr ⟨i, i', selectSteps_index.{w} e i, selectSteps_index.{w} e i',
        hlt'⟩⟩
    · exact h.elim

/-- The other steps do not see the order of the joined ones. -/
theorem pairJoin_positionMap (hne : p ≠ q) (s s' : Equiv.Perm (Fin 2)) {b : Fin (m + 1)}
    (hb : b ≠ 0) : pairJoin.{w} hne s ≫ positionMap (pairJoined p q) b =
      pairJoin hne s' ≫ positionMap (pairJoined p q) b := by
  refine hom_ext_of_before rfl (fun (a : Fin m) c h h' i => ?_)
    fun c j (a : Fin m) (a' : Fin m) h => ?_
  · obtain ⟨x, hx, hx'⟩ := exists_of_comp_eq_some h
    exact (Hom.comp_label (pairJoin hne s) (positionMap (pairJoined p q) b) hx hx' i).trans
      (Hom.comp_label (pairJoin hne s') (positionMap (pairJoined p q) b) hx hx' i).symm
  · obtain ⟨-, -, ⟨x, hx, i, hxa, hxa', -, -, -, hlt⟩ | ⟨_, _, _, _, h⟩⟩ := h
    · obtain rfl := eq_of_positionIndex hx
      obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.2 hb
      rw [(pairPosition_eq_succ (Option.some_injective _ hxa)).1,
        (pairPosition_eq_succ (Option.some_injective _ hxa')).1] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact h.elim

end SatakeTheory
