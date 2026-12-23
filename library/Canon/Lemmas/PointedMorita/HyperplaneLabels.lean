import Canon.Lemmas.PointedMorita.AlignedFamily

/-!
# Intervals with given labels

Hyperplanes cut a line into pieces.  The label of an end of an interval says in which piece the end
lies, so an interval has given labels if its ends lie in the right pieces.  Finitely many ends that
have to lie between given numbers can be chosen at once, in a given order.

## Main results

* `FactorizationHomology.startLabel_eq_of`, `FactorizationHomology.stopLabel_eq_of`
* `FactorizationHomology.exists_between_finsets`
-/

namespace FactorizationHomology

/-- A set of indices that contains with an index all smaller ones is determined by its number. -/
theorem mem_iff_lt_card {m : ℕ} {S : Finset (Fin m)} (hS : IsLowerSet (S : Set (Fin m)))
    (i : Fin m) : i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have := Finset.card_le_card fun j (hj : j ∈ Finset.Iic i) => hS (Finset.mem_Iic.1 hj) hi
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra h
    have := Finset.card_le_card fun j hj =>
      Finset.mem_Iio.2 (not_le.1 fun hij : i ≤ j => h (hS hij hj))
    rw [Fin.card_Iio] at this
    omega

section Labels

variable {m : ℕ} {s : Fin m → ℝ} (hs : Monotone s) {x : ℝ} {k : Fin (m + 1)}

include hs

theorem le_iff_lt_startLabel (x : ℝ) (i : Fin m) : s i ≤ x ↔ i.val < startLabel s x := by
  refine (Finset.mem_filter_univ (p := fun i => s i ≤ x) i).symm.trans
    (mem_iff_lt_card (fun i j hji hi => ?_) i)
  rw [Finset.mem_coe, Finset.mem_filter_univ] at hi ⊢
  exact (hs hji).trans hi

theorem lt_iff_lt_stopLabel (x : ℝ) (i : Fin m) : s i < x ↔ i.val < stopLabel s x := by
  refine (Finset.mem_filter_univ (p := fun i => s i < x) i).symm.trans
    (mem_iff_lt_card (fun i j hji hi => ?_) i)
  rw [Finset.mem_coe, Finset.mem_filter_univ] at hi ⊢
  exact (hs hji).trans_lt hi

/-- An interval that starts between two hyperplanes has this place as its first label. -/
theorem startLabel_eq_of (h₁ : ∀ i : Fin m, i.val < k → s i ≤ x)
    (h₂ : ∀ i : Fin m, k ≤ i.val → x < s i) : startLabel s x = k := by
  refine Fin.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
  · have hk : k.val < m := by omega
    exact (h₂ ⟨k, hk⟩ le_rfl).not_ge ((le_iff_lt_startLabel hs x ⟨k, hk⟩).2 h)
  · have hk : (startLabel s x).val < m := by omega
    exact lt_irrefl _ ((le_iff_lt_startLabel hs x ⟨_, hk⟩).1 (h₁ ⟨_, hk⟩ h))

/-- An interval that stops between two hyperplanes has this place as its last label. -/
theorem stopLabel_eq_of (h₁ : ∀ i : Fin m, i.val < k → s i < x)
    (h₂ : ∀ i : Fin m, k ≤ i.val → x ≤ s i) : stopLabel s x = k := by
  refine Fin.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
  · have hk : k.val < m := by omega
    exact (h₂ ⟨k, hk⟩ le_rfl).not_gt ((lt_iff_lt_stopLabel hs x ⟨k, hk⟩).2 h)
  · have hk : (stopLabel s x).val < m := by omega
    exact lt_irrefl _ ((lt_iff_lt_stopLabel hs x ⟨_, hk⟩).1 (h₁ ⟨_, hk⟩ h))

end Labels

/-- Finitely many numbers can be chosen in a given order between given bounds that grow with this
order. -/
theorem exists_between_finsets {X α : Type*} [Finite X] [LinearOrder α] (ρ : X → α)
    (L U : X → Finset ℝ) (hL : ∀ x y, ρ x ≤ ρ y → L x ⊆ L y) (hU : ∀ x y, ρ x ≤ ρ y → U y ⊆ U x)
    (h : ∀ x, ∀ l ∈ L x, ∀ u ∈ U x, l < u) :
    ∃ g : X → ℝ, (∀ x, (∀ l ∈ L x, l < g x) ∧ ∀ u ∈ U x, g x < u) ∧
      ∀ x y, (ρ x = ρ y → g x = g y) ∧ (ρ x < ρ y → g x < g y) := by
  have := Fintype.ofFinite X
  have hfin : (⋃ x, (↑(L x ∪ U x) : Set ℝ)).Finite :=
    Set.finite_iUnion fun x => Finset.finite_toSet _
  obtain ⟨l₀, hl₀⟩ := hfin.bddBelow
  obtain ⟨u₀, hu₀⟩ := hfin.bddAbove
  have hl (x r) (hr : r ∈ L x ∪ U x) : min l₀ u₀ - 1 < r :=
    (sub_one_lt _).trans_le ((min_le_left _ _).trans (hl₀ (Set.mem_iUnion.2 ⟨x, hr⟩)))
  have hu (x r) (hr : r ∈ L x ∪ U x) : r < max l₀ u₀ + 1 :=
    ((hu₀ (Set.mem_iUnion.2 ⟨x, hr⟩)).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  let A x := (insert (min l₀ u₀ - 1) (L x)).max' (Finset.insert_nonempty _ _)
  let B x := (insert (max l₀ u₀ + 1) (U x)).min' (Finset.insert_nonempty _ _)
  have hA {x y} (hxy : ρ x ≤ ρ y) : A x ≤ A y :=
    Finset.max'_subset _ (Finset.insert_subset_insert _ (hL x y hxy))
  have hB {x y} (hxy : ρ x ≤ ρ y) : B x ≤ B y :=
    Finset.min'_subset _ (Finset.insert_subset_insert _ (hU x y hxy))
  have hAB x : A x < B x := by
    refine (Finset.max'_lt_iff _ _).2 fun l hl' => (Finset.lt_min'_iff _ _).2 fun u hu' => ?_
    rcases Finset.mem_insert.1 hl' with rfl | hl' <;> rcases Finset.mem_insert.1 hu' with rfl | hu'
    · linarith [min_le_max (a := l₀) (b := u₀)]
    · exact hl x u (Finset.mem_union_right _ hu')
    · exact hu x l (Finset.mem_union_left _ hl')
    · exact h x l hl' u hu'
  let r x := (Finset.univ.filter fun z => ρ z < ρ x).card
  let t x : ℝ := (r x + 1) / (Fintype.card X + 2)
  have ht x : 0 < t x ∧ t x < 1 := by
    have : r x ≤ Fintype.card X := Finset.card_filter_le _ _
    refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
    exact_mod_cast (by omega : r x + 1 < Fintype.card X + 2)
  let g x := (1 - t x) * A x + t x * B x
  have hg x : A x < g x ∧ g x < B x := by
    have := hAB x
    have := ht x
    constructor <;> simp only [g] <;> nlinarith
  refine ⟨g, fun x => ⟨fun l hl => ?_, fun u hu => ?_⟩, fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · exact (Finset.le_max' _ _ (Finset.mem_insert_of_mem hl)).trans_lt (hg x).1
  · exact (hg x).2.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem hu))
  · have h₁ : A x = A y := le_antisymm (hA hxy.le) (hA hxy.ge)
    have h₂ : B x = B y := le_antisymm (hB hxy.le) (hB hxy.ge)
    simp only [g, t, r, h₁, h₂, hxy]
  · have h₁ := hA hxy.le
    have h₂ := hB hxy.le
    have h₃ : t x < t y := by
      refine (div_lt_div_iff_of_pos_right (by positivity)).2 ?_
      exact_mod_cast Nat.succ_lt_succ (Finset.card_lt_card (Finset.ssubset_iff_of_subset
        (Finset.monotone_filter_right _ fun z _ (hz : ρ z < ρ x) => hz.trans hxy) |>.2
          ⟨x, (Finset.mem_filter_univ x).2 hxy, fun h => ((Finset.mem_filter_univ x).1 h).false⟩))
    have := ht x
    have := ht y
    have := hAB y
    simp only [g]
    nlinarith

end FactorizationHomology
