import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Weights of nested sets

Non-negative weights on a finite set give a weight to each of its subsets: the size of the subset
times the gap between the least weight inside and the largest outside. The subsets with positive
weight are nested. If the four largest weights decrease along a list and the others vanish, they
are initial segments of the list, with weight their size times the drop at their end; so they are
the coordinates of a point of a simplex in its first barycentric subdivision.

## Main results

* `Canon.nestedWeight_prefix`, `Canon.exists_prefix_of_nestedWeight_pos`
* `Canon.exists_sorted`, `Canon.exists_prefix_eq`
-/

noncomputable section

open Finset

namespace Canon

variable {α : Type*} [DecidableEq α] {V s t : Finset α} {b : α → ℝ}

/-- The weight of a set: its size times the gap between the least of the weights on it and the
largest of zero and the weights outside it. -/
def nestedWeight (V : Finset α) (b : α → ℝ) (s : Finset α) : ℝ :=
  if h : s.Nonempty then s.card * max 0 (s.inf' h b - (V \ s).fold max 0 b) else 0

theorem nestedWeight_nonneg : 0 ≤ nestedWeight V b s := by
  unfold nestedWeight
  split_ifs <;> positivity

/-- A set has positive weight when it is non-empty and every weight on it is positive and larger
than every weight outside. -/
theorem nestedWeight_pos_iff :
    0 < nestedWeight V b s ↔ s.Nonempty ∧ ∀ v ∈ s, 0 < b v ∧ ∀ u ∈ V \ s, b u < b v := by
  unfold nestedWeight
  split_ifs with h
  · have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 h.card_pos
    simp only [mul_pos_iff_of_pos_left hc, lt_max_iff, lt_irrefl, false_or, sub_pos, lt_inf'_iff,
      fold_max_lt, h, true_and]
  · simp [h]

/-- Two sets of positive weight are nested. -/
theorem subset_or_subset_of_nestedWeight_pos (hs : s ⊆ V) (ht : t ⊆ V)
    (hs' : 0 < nestedWeight V b s) (ht' : 0 < nestedWeight V b t) : s ⊆ t ∨ t ⊆ s := by
  by_contra! h
  obtain ⟨⟨x, hxs, hxt⟩, ⟨y, hyt, hys⟩⟩ := And.intro (not_subset.1 h.1) (not_subset.1 h.2)
  exact lt_asymm (((nestedWeight_pos_iff.1 hs').2 x hxs).2 y (mem_sdiff.2 ⟨ht hyt, hys⟩))
    (((nestedWeight_pos_iff.1 ht').2 y hyt).2 x (mem_sdiff.2 ⟨hs hxs, hxt⟩))

theorem continuous_fold_max {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous fun x ↦ S.fold max 0 (f · x) := by
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | insert a S ha ih =>
    simp only [fold_insert ha]
    exact (hf a (mem_insert_self a S)).max (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- The weight of a set depends continuously on the weights. -/
theorem continuous_nestedWeight {X : Type*} [TopologicalSpace X] {f : α → X → ℝ}
    (hf : ∀ v, Continuous (f v)) : Continuous fun x ↦ nestedWeight V (f · x) s := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simpa [nestedWeight] using continuous_const
  · simp only [nestedWeight, dif_pos h]
    exact continuous_const.mul (continuous_const.max
      ((Continuous.finset_inf'_apply h fun i _ ↦ hf i).sub
        (continuous_fold_max _ fun i _ ↦ hf i)))

/-- The first `j + 1` members of a list. -/
def listPrefix {n : ℕ} (p : Fin n → α) (j : Fin n) : Finset α :=
  (Iic j).image p

variable {n : ℕ} {p : Fin n → α} {j : Fin n}

theorem apply_mem_listPrefix (hp : Function.Injective p) {i : Fin n} :
    p i ∈ listPrefix p j ↔ i ≤ j := by
  simp [listPrefix, hp.eq_iff]

theorem self_mem_listPrefix : p j ∈ listPrefix p j :=
  mem_image_of_mem p (mem_Iic.2 le_rfl)

theorem listPrefix_subset : listPrefix p j ⊆ univ.image p :=
  image_subset_image (subset_univ _)

theorem card_listPrefix (hp : Function.Injective p) : (listPrefix p j).card = j + 1 := by
  rw [listPrefix, card_image_of_injective _ hp, Fin.card_Iic]

theorem listPrefix_injective (hp : Function.Injective p) : Function.Injective (listPrefix p) :=
  fun i k h ↦ Fin.ext <| by
    have := congrArg Finset.card h
    rw [card_listPrefix hp, card_listPrefix hp] at this
    omega

variable (hp : Function.Injective p) (hpV : ∀ i, p i ∈ V)
include hp hpV

/-- Along a list of decreasing weights which carries all of them, an initial segment has as
weight its size times the drop at its end. -/
theorem nestedWeight_prefix (hb : Antitone (b ∘ p)) (hb0 : ∀ i, 0 ≤ b (p i))
    (hoff : ∀ v ∈ V, v ∉ univ.image p → b v = 0) (j : Fin n) :
    nestedWeight V b (listPrefix p j) =
      (j + 1 : ℕ) * (b (p j) - (Fin.snoc (α := fun _ ↦ ℝ) (b ∘ p) 0) j.succ) := by
  have hne : (listPrefix p j).Nonempty := ⟨_, self_mem_listPrefix⟩
  have hmin : (listPrefix p j).inf' hne b = b (p j) :=
    le_antisymm (inf'_le b self_mem_listPrefix) <| le_inf' _ _ fun v hv ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      exact hb (mem_Iic.1 hi)
  set c := (Fin.snoc (α := fun _ ↦ ℝ) (b ∘ p) 0) j.succ with hc
  have hc' : (∀ h : (j : ℕ) + 1 < n, c = b (p ⟨j + 1, h⟩)) ∧ (¬(j : ℕ) + 1 < n → c = 0) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [hc, Fin.snoc, h]⟩
    simp [hc, Fin.snoc, h]
    rfl
  have hc0 : 0 ≤ c ∧ c ≤ b (p j) := by
    by_cases h : (j : ℕ) + 1 < n
    · rw [hc'.1 h]
      exact ⟨hb0 _, hb (Fin.mk_le_mk.2 (Nat.le_succ _) : j ≤ ⟨j + 1, h⟩)⟩
    · rw [hc'.2 h]
      exact ⟨le_rfl, hb0 _⟩
  have hmax : (V \ listPrefix p j).fold max 0 b = c := by
    refine le_antisymm (fold_max_le _ |>.2 ⟨hc0.1, fun v hv ↦ ?_⟩) ?_
    · obtain ⟨hvV, hvp⟩ := mem_sdiff.1 hv
      by_cases hv' : v ∈ univ.image p
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hv'
        have hji : j < i := not_le.1 fun h ↦ hvp ((apply_mem_listPrefix hp).2 h)
        have h : (j : ℕ) + 1 < n := lt_of_le_of_lt hji i.2
        rw [hc'.1 h]
        exact hb (show (⟨j + 1, h⟩ : Fin n) ≤ i from hji)
      · rw [hoff v hvV hv']
        exact hc0.1
    · by_cases h : (j : ℕ) + 1 < n
      · rw [hc'.1 h]
        refine le_fold_max _ |>.2 (Or.inr ⟨_, mem_sdiff.2 ⟨hpV _, ?_⟩, le_rfl⟩)
        rw [apply_mem_listPrefix hp, Fin.le_def]
        simp
      · rw [hc'.2 h]
        exact le_fold_max _ |>.2 (Or.inl le_rfl)
  rw [nestedWeight, dif_pos hne, hmin, hmax, max_eq_right (sub_nonneg.2 hc0.2),
    card_listPrefix hp]

omit hpV in
/-- A set on which a function is larger than on the rest of a list along which it decreases is
an initial segment of the list. -/
theorem exists_prefix_eq {β : Type*} [Preorder β] {f : α → β} (hs : s ⊆ univ.image p)
    (hne : s.Nonempty) (hf : Antitone (f ∘ p))
    (hlt : ∀ v ∈ s, ∀ u ∈ univ.image p \ s, f u < f v) : ∃ j, s = listPrefix p j := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨i, -, rfl⟩ := mem_image.1 (hs hv)
  set I := univ.filter fun i ↦ p i ∈ s with hI
  have hIne : I.Nonempty := ⟨i, by simpa [hI] using hv⟩
  refine ⟨I.max' hIne, Finset.Subset.antisymm (fun u hu ↦ ?_) fun u hu ↦ ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 (hs hu)
    exact (apply_mem_listPrefix hp).2 (le_max' _ _ (by simpa [hI] using hu))
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
    by_contra hks
    have hm : p (I.max' hIne) ∈ s := by simpa [hI] using max'_mem I hIne
    exact (hlt _ hm (p k) (mem_sdiff.2 ⟨by simp, hks⟩)).not_ge (hf (mem_Iic.1 hk))

/-- The only sets of positive weight are the initial segments of such a list. -/
theorem exists_prefix_of_nestedWeight_pos (hb : Antitone (b ∘ p))
    (hoff : ∀ v ∈ V, v ∉ univ.image p → b v = 0) (hs : s ⊆ V)
    (hpos : 0 < nestedWeight V b s) : ∃ j, s = listPrefix p j := by
  obtain ⟨hne, hlt⟩ := nestedWeight_pos_iff.1 hpos
  refine exists_prefix_eq hp (fun v hv ↦ ?_) hne hb fun v hv u hu ↦ ?_
  · by_contra h
    exact (hlt v hv).1.ne' (hoff v (hs hv) h)
  · obtain ⟨hu, hus⟩ := mem_sdiff.1 hu
    obtain ⟨i, -, rfl⟩ := mem_image.1 hu
    exact (hlt v hv).2 _ (mem_sdiff.2 ⟨hpV i, hus⟩)

omit hp hpV in
/-- The members of a finite set can be listed along decreasing values of a function. -/
theorem exists_sorted {β : Type*} [LinearOrder β] (hn : s.card = n) (f : α → β) :
    ∃ q : Fin n → α, Function.Injective q ∧ univ.image q = s ∧ Antitone (f ∘ q) := by
  let e : Fin n → α := fun i ↦ (s.equivFinOfCardEq hn).symm i
  have he : Function.Injective e := Subtype.val_injective.comp (Equiv.injective _)
  let g : Fin n → βᵒᵈ := OrderDual.toDual ∘ f ∘ e
  have hinj : Function.Injective (e ∘ Tuple.sort g) := he.comp (Equiv.injective _)
  refine ⟨e ∘ Tuple.sort g, hinj, eq_of_subset_of_card_le ?_ ?_,
    fun i k h ↦ Tuple.monotone_sort g h⟩
  · rw [image_subset_iff]
    exact fun i _ ↦ ((s.equivFinOfCardEq hn).symm _).2
  · rw [hn, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

end Canon
