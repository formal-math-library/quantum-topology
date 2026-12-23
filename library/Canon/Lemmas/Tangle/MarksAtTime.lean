/-
Marks at regular points of a member of a family of tangles with generic heights: one mark on
every component, with prescribed multiplicities, at pairwise different regular levels.
-/
import Canon.Lemmas.Tangle.NodeFinite
import Canon.Lemmas.Tangle.MarkMove

/-!
# Marks at a time with generic heights

Let `G` be a smooth family of tangles whose defects are nondegenerate and whose heights are
generic at the time `e`. The word calculus of `Canon.Lemmas.Tangle.MorseWord` reads a marked
point of a diagram as curls on its strand, provided that the mark sits on a regular level. This
file places marks with prescribed sums on the member `G e`.

Every level of the member carries finitely many points, and a parameter of the open unit
interval is determined by its point. Hence the height along a component takes every value at
finitely many parameters of the open unit interval, and it leaves every finite set of heights
(`TangleB.HasGenericHeights.exists_param_height_notMem`). The levels that are not regular are
finitely many, so one parameter may be chosen on each component, one component after the
other, such that the levels of the chosen points are regular, avoid a given finite set, and are
pairwise different (`TangleB.HasGenericHeights.exists_params`). The mark of the component `κ` at
its parameter gets the multiplicity `n κ`; a point on a regular level is a possible position of
a mark (`TangleB.IsLevelWord.exists_isMarkAt`), and the points at parameters of the open unit
interval lie strictly between the bottom and the top of the box.

## Main result

* `TangleB.HasGenericHeights.exists_marks`: marks with prescribed sums at regular levels, at
  pairwise different heights that avoid a given finite set.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-- The parameters of the open unit interval at which the height along a component of a member
of a smooth family with generic heights lies in a given finite set are finitely many. -/
theorem HasGenericHeights.finite_setOf_comp_height_mem {G : ℝ → TangleB a c} {e : ℝ}
    (hh : HasGenericHeights G e) (hG : IsSmoothFamily G) (κ : Fin a ⊕ Fin c) {B : Set ℝ}
    (hB : B.Finite) :
    {t ∈ Ioo (0 : ℝ) 1 | ((G e).comp κ t).2.2 ∈ B}.Finite := by
  have hfin : (⋃ z ∈ B, {j | j ∈ (G e).jets ∧ j.1.2.2 = z}).Finite :=
    hB.biUnion fun z _ => hh.finite_jets_height_eq hG z
  refine Set.Finite.of_injOn (f := fun t => ((G e).comp κ t, deriv ((G e).comp κ) t)) ?_ ?_ hfin
  · intro t ht
    exact mem_biUnion ht.2 ⟨(G e).comp_mem_jets κ
      (mem_familyDomain_of_mem_Icc κ (Ioo_subset_Icc_self ht.1)), rfl⟩
  · intro t ht t' ht' heq
    exact ((G e).comp_injective ht.1 (Ioo_subset_Icc_self ht'.1) (congrArg Prod.fst heq)).2

/-- The height along a component of a member of a smooth family with generic heights leaves
every finite set of heights at some parameter of the open unit interval. -/
theorem HasGenericHeights.exists_param_height_notMem {G : ℝ → TangleB a c} {e : ℝ}
    (hh : HasGenericHeights G e) (hG : IsSmoothFamily G) (κ : Fin a ⊕ Fin c) {B : Set ℝ}
    (hB : B.Finite) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ((G e).comp κ t).2.2 ∉ B := by
  obtain ⟨t, ht, hn⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite
    (hh.finite_setOf_comp_height_mem hG κ hB)
  exact ⟨t, ht, fun h => hn ⟨ht, h⟩⟩

/-- On a member of a smooth family with generic heights one parameter of the open unit interval
may be chosen on every component, such that the heights of the chosen points avoid a given
finite set and are pairwise different. -/
theorem HasGenericHeights.exists_params {G : ℝ → TangleB a c} {e : ℝ}
    (hh : HasGenericHeights G e) (hG : IsSmoothFamily G) {B : Set ℝ} (hB : B.Finite) :
    ∃ t : Fin a ⊕ Fin c → ℝ, (∀ κ, t κ ∈ Ioo (0 : ℝ) 1 ∧ ((G e).comp κ (t κ)).2.2 ∉ B) ∧
      Function.Injective fun κ => ((G e).comp κ (t κ)).2.2 := by
  have key : ∀ S : Finset (Fin a ⊕ Fin c), ∃ t : Fin a ⊕ Fin c → ℝ,
      (∀ κ ∈ S, t κ ∈ Ioo (0 : ℝ) 1 ∧ ((G e).comp κ (t κ)).2.2 ∉ B) ∧
      ∀ κ ∈ S, ∀ κ' ∈ S, ((G e).comp κ (t κ)).2.2 = ((G e).comp κ' (t κ')).2.2 → κ = κ' := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | insert κ₀ S hκ₀ ih =>
      obtain ⟨t, ht, hinj⟩ := ih
      have hB' : (B ∪ (fun κ => ((G e).comp κ (t κ)).2.2) '' (S : Set (Fin a ⊕ Fin c))).Finite :=
        hB.union (S.finite_toSet.image _)
      obtain ⟨t₀, ht₀, hn⟩ := hh.exists_param_height_notMem hG κ₀ hB'
      have hne : ∀ κ ∈ S, κ ≠ κ₀ := fun κ hκ h => hκ₀ (h ▸ hκ)
      have hup : ∀ κ ∈ S, Function.update t κ₀ t₀ κ = t κ := fun κ hκ =>
        Function.update_of_ne (hne κ hκ) _ _
      have hself : Function.update t κ₀ t₀ κ₀ = t₀ := Function.update_self _ _ _
      have hnew : ∀ κ ∈ S, ((G e).comp κ₀ t₀).2.2 ≠ ((G e).comp κ (t κ)).2.2 := fun κ hκ h =>
        hn (Or.inr ⟨κ, hκ, h.symm⟩)
      refine ⟨Function.update t κ₀ t₀, fun κ hκ => ?_, fun κ hκ κ' hκ' h => ?_⟩
      · rcases Finset.mem_insert.1 hκ with h0 | hS
        · rw [h0, hself]
          exact ⟨ht₀, fun h => hn (Or.inl h)⟩
        · rw [hup κ hS]
          exact ht κ hS
      · rcases Finset.mem_insert.1 hκ with h0 | hS <;>
          rcases Finset.mem_insert.1 hκ' with h0' | hS'
        · rw [h0, h0']
        · rw [h0, hself, hup κ' hS'] at h
          exact absurd h (hnew κ' hS')
        · rw [h0', hself, hup κ hS] at h
          exact absurd h.symm (hnew κ hS)
        · rw [hup κ hS, hup κ' hS'] at h
          exact hinj κ hS κ' hS' h
  obtain ⟨t, ht, hinj⟩ := key Finset.univ
  exact ⟨t, fun κ => ht κ (Finset.mem_univ κ),
    fun κ κ' h => hinj κ (Finset.mem_univ κ) κ' (Finset.mem_univ κ') h⟩

/-- A list with one mark for each member of a list of components without repetition, the mark
of the component `κ'` with the multiplicity `n κ'`: the sum of the multiplicities of its marks
on a component `κ` is `n κ` if `κ` is in the list of components, and `0` otherwise. -/
theorem markSum_map_of_nodup (t : Fin a ⊕ Fin c → ℝ) (n : Fin a ⊕ Fin c → ℤ)
    {l : List (Fin a ⊕ Fin c)} (hl : l.Nodup) (κ : Fin a ⊕ Fin c) :
    (κ ∈ l → markSum (l.map fun κ' => ⟨κ', t κ', n κ'⟩) κ = n κ) ∧
      (κ ∉ l → markSum (l.map fun κ' => ⟨κ', t κ', n κ'⟩) κ = 0) := by
  induction l with
  | nil => simp [markSum]
  | cons k l ih =>
    obtain ⟨hk, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨ih1, ih2⟩ := ih hl'
    unfold markSum at ih1 ih2 ⊢
    by_cases h : k = κ
    · subst h
      simp [ih2 hk]
    · have h' : ¬ κ = k := fun h1 => h h1.symm
      simp only [List.map_cons, List.mem_cons, h', false_or]
      rw [List.filter_cons_of_neg (by simpa using h)]
      exact ⟨ih1, ih2⟩

/-- **Marks at a time with generic heights.**  On a member of a smooth family with nondegenerate
defects and generic heights there are marks with prescribed sums on the components, each at a
regular level strictly between the bottom and the top of the box, where it is read as curls, at
pairwise different heights that avoid a given finite set. -/
theorem HasGenericHeights.exists_marks {G : ℝ → TangleB a c} {e : ℝ}
    (hh : HasGenericHeights G e) (hG : IsSmoothFamily G) (hd : HasNondegenerateDefects G e)
    (n : Fin a ⊕ Fin c → ℤ) {F : Set ℝ} (hF : F.Finite) :
    ∃ M : List (Mark a c), M.Nodup ∧
      (∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp) ∧ (∀ κ, markSum M κ = n κ) ∧
      (∀ m ∈ M, m.height (G e) ∉ F ∧ 0 < m.height (G e) ∧ m.height (G e) < (G e).height ∧
        ∃ ws, (G e).IsMarkAt 0 (G e).width (m.height (G e)) m ws) ∧
      ∀ m ∈ M, ∀ m' ∈ M, m.height (G e) = m'.height (G e) → m = m' := by
  obtain ⟨t, ht, hinj⟩ := hh.exists_params hG (hF.union (hh.finite_setOf_not_isLevelWord hG hd))
  have hdom : ∀ κ, t κ ∈ familyDomain (a := a) (c := c) κ := fun κ =>
    mem_familyDomain_of_mem_Icc κ (Ioo_subset_Icc_self (ht κ).1)
  have hf : Function.Injective fun κ => (⟨κ, t κ, n κ⟩ : Mark a c) := fun κ κ' h =>
    congrArg Mark.comp h
  refine ⟨(Finset.univ : Finset (Fin a ⊕ Fin c)).toList.map fun κ => ⟨κ, t κ, n κ⟩,
    (Finset.nodup_toList _).map hf, fun m hm => ?_, fun κ => (markSum_map_of_nodup t n
      (Finset.nodup_toList _) κ).1 (Finset.mem_toList.2 (Finset.mem_univ κ)),
    fun m hm => ?_, fun m hm m' hm' h => ?_⟩
  · obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hm
    exact hdom κ
  · obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hm
    have hbox := (G e).comp_mem_openBox κ (ht κ).1
    obtain ⟨l, hl⟩ : ∃ l, (G e).IsLevelWord 0 (G e).width ((G e).comp κ (t κ)).2.2 l :=
      not_not.1 fun h => (ht κ).2 (Or.inr h)
    exact ⟨fun h => (ht κ).2 (Or.inl h), hbox.2.2.2.2.1, hbox.2.2.2.2.2,
      hl.exists_isMarkAt (m := ⟨κ, t κ, n κ⟩) (hdom κ) rfl hbox.1 hbox.2.1⟩
  · obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hm
    obtain ⟨κ', -, rfl⟩ := List.mem_map.1 hm'
    have hκ : κ = κ' := hinj h
    rw [hκ]

end TangleB
