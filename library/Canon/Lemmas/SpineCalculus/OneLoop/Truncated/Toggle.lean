/-
A toggle on the chains of sets of dimensions.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Shapes
import Mathlib.Data.List.OfFn

/-!
# Toggling chains of sets of dimensions

Let `a` be `0` if the largest set of a chain contains it and its least dimension otherwise, and
`G` the smallest set of the chain with `a`.  Unless `G` is `{a}`, putting in or leaving out the set
`G` without `a` just below `G` is an involution of the chains that keeps the largest set.  The
nine chains left over, with the ranks of the others, are found by going through the finitely many
chains.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.Shape.code`: a shape as a list of sets.
* `SpineCalculus.OneLoop.Truncated.IsUpper`, `IsLower`: the two sides of the toggle.
* `SpineCalculus.OneLoop.Truncated.tier`: the ranks.
-/

noncomputable section

open Finset

namespace SpineCalculus.OneLoop.Truncated

/-- The dimension at which a chain toggles. -/
def pivot (l : List (Finset (Fin 4))) : Fin 4 :=
  if 0 ∈ l.headD ∅ then 0 else
    if 1 ∈ l.headD ∅ then 1 else if 2 ∈ l.headD ∅ then 2 else 3

/-- The smallest set of a chain with the pivot. -/
def pivotSet (l : List (Finset (Fin 4))) : Finset (Fin 4) :=
  (l.filter fun D => decide (pivot l ∈ D)).getLastD ∅

/-- The set that is put in or left out. -/
def toggleSet (l : List (Finset (Fin 4))) : Finset (Fin 4) :=
  (pivotSet l).erase (pivot l)

/-- A chain from which the toggle leaves out a set. -/
abbrev IsUpper (l : List (Finset (Fin 4))) : Prop :=
  toggleSet l ≠ ∅ ∧ toggleSet l ∈ l

/-- A chain into which the toggle puts a set. -/
abbrev IsLower (l : List (Finset (Fin 4))) : Prop :=
  toggleSet l ≠ ∅ ∧ toggleSet l ∉ l

/-- The place of the toggled set. -/
def toggleIndex (l : List (Finset (Fin 4))) : ℕ :=
  l.idxOf (toggleSet l)

/-- The chain with the set put in. -/
def insertToggle (l : List (Finset (Fin 4))) : List (Finset (Fin 4)) :=
  l.insertIdx (l.idxOf (pivotSet l) + 1) (toggleSet l)

/-- The rank of the pair of a chain from which a set is left out. -/
def innerTier (l : List (Finset (Fin 4))) : ℕ :=
  if 0 ∈ l.headD ∅ then
    (4 - (l.headD ∅).card) * 10 + (9 - (l.filter fun D => decide (0 ∈ D)).length)
  else if l.headD ∅ = {1, 2, 3} then 204 - (l.filter fun D => decide (1 ∈ D)).length
  else if 1 ∈ l.headD ∅ then 210 else 230

/-- The rank of the pair of a chain that is left over, by its shape. -/
def outerTier (l : List (Finset (Fin 4))) : ℕ :=
  if l = [{2, 3}, {2}] ∨ l = [{2}] then 220
  else if l = [{1}] then 205 else 150

/-- The rank of the pair of a lower chain. -/
def tier (l : List (Finset (Fin 4))) : ℕ :=
  if IsLower l then innerTier (insertToggle l) else outerTier l

/-- The nine chains left over. -/
def leftOver : List (List (Finset (Fin 4))) :=
  [[{3}], [{2}], [{1}], [{2, 3}, {2}], [{1, 2}, {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}],
    [{1, 2, 3}, {1, 2}, {1}], [{1, 2, 3}, {1, 3}, {1}]]

/-- The sets that give vertices, as a list. -/
def dimsList : List (Finset (Fin 4)) :=
  [{1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3},
    {1, 2, 3}, {0, 1, 2, 3}]

/-- The list has all the sets that give vertices. -/
theorem mem_dimsList : ∀ D : Finset (Fin 4), D.Nonempty → D ≠ {0} → D ∈ dimsList := by
  decide +kernel

/-- The chains from a set down, with at most `k` sets. -/
def chainsFrom : ℕ → Finset (Fin 4) → List (List (Finset (Fin 4)))
  | 0, _ => []
  | k + 1, D => [D] :: ((dimsList.filter fun E => decide (E ⊂ D)).flatMap fun E =>
      (chainsFrom k E).map fun l => D :: l)

/-- All chains. -/
def allChains : List (List (Finset (Fin 4))) :=
  dimsList.flatMap (chainsFrom 4)

/-- A descending list of sets that give vertices is among the chains from its head. -/
theorem mem_chainsFrom : ∀ (l : List (Finset (Fin 4))) (D : Finset (Fin 4)) (k : ℕ),
    (D :: l).Pairwise (fun A B => B ⊂ A) → (∀ E ∈ D :: l, E.Nonempty ∧ E ≠ {0}) →
    D.card ≤ k → D :: l ∈ chainsFrom k D
  | [], D, 0, _, hv, hk => absurd (hv D (by simp)).1.card_pos (by omega)
  | [], D, k + 1, _, _, _ => by simp [chainsFrom]
  | E :: l, D, 0, _, hv, hk => absurd (hv D (by simp)).1.card_pos (by omega)
  | E :: l, D, k + 1, hp, hv, hk => by
    rw [List.pairwise_cons] at hp
    have hED : E ⊂ D := hp.1 E (by simp)
    have := Finset.card_lt_card hED
    have ih := mem_chainsFrom l E k hp.2 (fun A hA => hv A (List.mem_cons_of_mem _ hA)) (by omega)
    simp only [chainsFrom, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_map,
      decide_eq_true_eq]
    exact Or.inr ⟨E, ⟨mem_dimsList E (hv E (by simp)).1 (hv E (by simp)).2, hED⟩, E :: l, ih, rfl⟩

/-- The chains are descending lists of sets that give vertices. -/
theorem allChains_valid : ∀ l ∈ allChains,
    l.Pairwise (fun A B => B ⊂ A) ∧ ∀ E ∈ l, E.Nonempty ∧ E ≠ {0} := by
  decide +kernel

/-- Every chain is left over, upper or lower, and just one of these. -/
theorem cases_allChains : ∀ l ∈ allChains,
    (l ∈ leftOver ∧ ¬IsUpper l ∧ ¬IsLower l) ∨
      (l ∉ leftOver ∧ (IsUpper l ∨ IsLower l) ∧ ¬(IsUpper l ∧ IsLower l)) := by
  decide +kernel

/-- The toggle is an involution that keeps the largest set. -/
theorem toggle_allChains : ∀ l ∈ allChains,
    (IsUpper l → 0 < toggleIndex l ∧ toggleIndex l < l.length ∧
      IsLower (l.eraseIdx (toggleIndex l)) ∧ insertToggle (l.eraseIdx (toggleIndex l)) = l) ∧
    (IsLower l → insertToggle l ∈ allChains ∧ IsUpper (insertToggle l) ∧
      (insertToggle l).length = l.length + 1 ∧
      (insertToggle l).eraseIdx (toggleIndex (insertToggle l)) = l) := by
  decide +kernel

/-- Leaving out another set of an upper chain gives no lower chain, or one of higher rank. -/
theorem innerTier_lt : ∀ l ∈ allChains, IsUpper l → ∀ i ∈ List.range l.length,
    i ≠ toggleIndex l →
      (IsLower (l.eraseIdx i) ∨ l.eraseIdx i ∈
        [[({2} : Finset (Fin 4))], [{1}], [{1, 2}, {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]]) →
      innerTier l < tier (l.eraseIdx i) := by
  decide +kernel

/-- The chains left over that are upper lead to lower ones of higher rank. -/
theorem outerTier_lt : ∀ l ∈ leftOver, ∀ i ∈ List.range l.length,
    IsLower (l.eraseIdx i) →
      (l = [{2, 3}, {2}] → 220 < tier (l.eraseIdx i)) ∧
      (l = [{1, 2}, {1}] → 205 < tier (l.eraseIdx i)) ∧
      (l.length = 3 → 150 < tier (l.eraseIdx i)) := by
  decide +kernel

/-- A shape as a list. -/
def Shape.code {n : ℕ} (c : Shape n) : List (Finset (Fin 4)) :=
  List.ofFn fun i => (c.1 i).1

/-- The list of a shape has a set for each place. -/
@[simp]
theorem Shape.length_code {n : ℕ} (c : Shape n) : c.code.length = n + 1 :=
  List.length_ofFn

/-- The list of a shape is a chain. -/
theorem Shape.code_mem {n : ℕ} (c : Shape n) : c.code ∈ allChains := by
  have hp : c.code.Pairwise fun A B => B ⊂ A :=
    List.pairwise_ofFn.2 fun i j hij => c.2 hij
  have hv : ∀ E ∈ c.code, E.Nonempty ∧ E ≠ {0} := by
    simp only [Shape.code, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i => (c.1 i).2
  unfold Shape.code at hp hv ⊢
  rw [List.ofFn_succ] at hp hv ⊢
  exact List.mem_flatMap.2 ⟨_, mem_dimsList _ (c.1 0).2.1 (c.1 0).2.2,
    mem_chainsFrom _ _ 4 hp hv (Finset.card_le_univ _)⟩

/-- The list determines the shape. -/
theorem Shape.code_injective {n : ℕ} : Function.Injective (Shape.code (n := n)) :=
  fun _ _ h => Subtype.ext (funext fun i => Subtype.ext (congrFun (List.ofFn_inj.1 h) i))

/-- Leaving out a set. -/
theorem Shape.code_select_succAbove {n : ℕ} (c : Shape (n + 1)) (i : Fin (n + 2)) :
    (c.select i.succAbove (Fin.strictMono_succAbove i)).code = c.code.eraseIdx i := by
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · rw [Shape.length_code, List.length_eraseIdx_of_lt (by rw [Shape.length_code]; omega),
      Shape.length_code]
    rfl
  simp only [Shape.code, List.getElem_eraseIdx, List.getElem_ofFn, Shape.select,
    Function.comp_apply]
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.1 h)]
    rfl

/-- The shape of a chain. -/
def Shape.ofCode {n : ℕ} (l : List (Finset (Fin 4))) (h : l ∈ allChains)
    (hl : l.length = n + 1) : Shape n :=
  ⟨fun i => ⟨l[i.val]'(by omega), (allChains_valid l h).2 _ (List.getElem_mem _)⟩,
    fun i j hij => List.pairwise_iff_getElem.1 (allChains_valid l h).1 _ _ _ _ hij⟩

/-- Its list is the chain. -/
@[simp]
theorem Shape.code_ofCode {n : ℕ} (l : List (Finset (Fin 4))) (h : l ∈ allChains)
    (hl : l.length = n + 1) : (Shape.ofCode l h hl).code = l :=
  List.ext_getElem (by simp [hl]) fun j h1 h2 => List.getElem_ofFn _

end SpineCalculus.OneLoop.Truncated

end
