import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Table

/-!
# The children at an even depth, one graph at a time

At a new even depth the associativity test on whole states is one equality of two matrices, each
of which depends on the new depth of one of the graphs alone. Computing the matrix once for each
new depth of either graph, in place of once for each pair of them, gives the same children with
much less work for the kernel; a number made of the entries is compared first.

## Main definitions

* `SmallIndexSubfactors.Enumeration.splitChildren`: the children in this order of work.

## Main results

* `SmallIndexSubfactors.Enumeration.children_inter_assocFilters`: they are the children under
  the associativity filters joined with any others.
* `SmallIndexSubfactors.Enumeration.entryCloses_inter_assocFilters`: the test on an entry of a
  table in this order of work.
-/

namespace SmallIndexSubfactors.Enumeration

/-- A number made of the entries of a matrix. -/
def matrixCode (K : List (List ℕ)) : ℕ :=
  K.foldl (fun a row => row.foldl (fun a x => a * 65536 + x + 1) (a * 65536)) 1

/-- The pairs of a first and a second item with equal keys, joined by `f`. -/
def matchByKey {α β γ : Type*} (keyL : α → List (List ℕ)) (keyR : β → List (List ℕ))
    (f : α → β → γ) (L : List α) (R : List β) : List γ :=
  let R' := R.map fun r => (matrixCode (keyR r), keyR r, r)
  L.flatMap fun l =>
    (R'.filter fun p => matrixCode (keyL l) == p.1 && keyL l == p.2.1).map fun p => f l p.2.2

/-- The numbers of paths from the vertices of an odd depth, of rows `rows`, to the units `u` above
and `below` below it, with those to their images under the exchange. -/
noncomputable def pathsAround (rows : List (List ℕ)) (below u : List (List ℕ ⊕ List ℕ × List ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let X := fullRows (u.flatMap unitRows) rows
  (X, X.map (twinList (u ++ below)))

/-- The children under filters `F` whose test on whole states is that of associativity with that
of `N`: at a new even depth the two graphs are joined by the matrices of the associativity
test. -/
noncomputable def splitChildren (k : ℕ) (N : StateFilters) (F : StateFilters)
    (s : List LevelUnits) : List (List LevelUnits) :=
  if s.length % 2 = 0 then children k F s
  else
    let top := levelAt s s.length
    let below := levelAt s (s.length - 1)
    (matchByKey
      (fun l => let P := pathsAround top.leftRows below.leftUnits l; gram P.2 P.1)
      (fun r => let P := pathsAround top.rightRows below.rightUnits r; gram P.1 P.2)
      (fun l r => s ++ [.even l r])
      (orbitChildren k (F.orbitLeft s) (topLeft s))
      (orbitChildren k (F.orbitRight s) (topRight s))).filter N.whole

/-- What the join by keys is. -/
theorem matchByKey_eq {α β γ : Type*} (keyL : α → List (List ℕ)) (keyR : β → List (List ℕ))
    (f : α → β → γ) (test : γ → Bool) (L : List α) (R : List β)
    (h : ∀ a b, test (f a b) = (keyL a == keyR b)) :
    matchByKey keyL keyR f L R = (L.flatMap fun a => R.map (f a)).filter test := by
  have hkey : ∀ a b, (matrixCode (keyL a) == matrixCode (keyR b) && keyL a == keyR b) =
      (keyL a == keyR b) := fun a b => by
    by_cases hab : keyL a = keyR b <;> simp [hab]
  simp only [matchByKey, List.filter_flatMap, List.filter_map, Function.comp_def, h, hkey,
    List.map_map]

/-- The depths of a state are those of a longer one. -/
theorem levelAt_append (s t : List LevelUnits) {j : ℕ} (hj : j ≤ s.length) :
    levelAt (s ++ t) j = levelAt s j := by
  cases j with
  | zero => rfl
  | succ j => exact List.getD_append _ _ _ _ hj

/-- The last depth of a state. -/
theorem levelAt_append_singleton (s : List LevelUnits) (u : LevelUnits) :
    levelAt (s ++ [u]) (s.length + 1) = u := by
  simp [levelAt]

/-- **The same children.** If the whole-state test of `F` is that of associativity with `N`, the
children under `F` are the split ones. -/
theorem children_inter_assocFilters (k : ℕ) (N F : StateFilters)
    (hF : ∀ c, F.whole c = (wholeAssocTest c && N.whole c)) (s : List LevelUnits) :
    children k F s = splitChildren k N F s := by
  rw [splitChildren]
  split
  · rfl
  next he =>
    rw [children, if_neg he, show F.whole = fun c => N.whole c && wholeAssocTest c from
      funext fun c => (hF c).trans (Bool.and_comm _ _), ← List.filter_filter]
    congr 1
    refine (matchByKey_eq _ _ _ _ _ _ fun l r => ?_).symm
    have hlen : (s ++ [LevelUnits.even l r]).length = s.length + 1 := by simp
    simp only [wholeAssocTest, hlen, levelAt_append_singleton, Nat.add_sub_cancel,
      show s.length + 1 - 2 = s.length - 1 by omega, levelAt_append s _ le_rfl,
      levelAt_append s _ (Nat.sub_le _ 1), Nat.succ_ne_zero, if_false,
      show ¬(s.length + 1) % 2 = 1 by omega, pathsAround]
    rfl

/-- The test on an entry of a table with the split children, comparing a child only with the
later entries of the same sizes. -/
theorem entryCloses_of_sameSizes (k : ℕ) (N F : StateFilters)
    (hF : ∀ c, F.whole c = (wholeAssocTest c && N.whole c)) (leaf : List LevelUnits → Bool)
    (later : List (List LevelUnits)) (s : List LevelUnits)
    (h : (leaf s || (splitChildren k N F s).all fun c =>
      leaf c || later.any fun t => sameSizes c t && sameUpTo c t) = true) :
    entryCloses k F leaf later s = true := by
  rw [entryCloses, children_inter_assocFilters k N F hF s]
  simp only [Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp_right fun h c hc => (h c hc).imp_right fun ⟨t, ht, h'⟩ => ⟨t, ht, h'.2⟩

/-- The test on an entry of a table with the split children. -/
theorem entryCloses_inter_assocFilters (k : ℕ) (N F : StateFilters)
    (hF : ∀ c, F.whole c = (wholeAssocTest c && N.whole c)) (leaf : List LevelUnits → Bool)
    (later : List (List LevelUnits)) (s : List LevelUnits) :
    entryCloses k F leaf later s =
      (leaf s || (splitChildren k N F s).all fun c => leaf c || later.any (sameUpTo c)) := by
  rw [entryCloses, children_inter_assocFilters k N F hF s]

end SmallIndexSubfactors.Enumeration
