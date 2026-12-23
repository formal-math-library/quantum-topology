import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Module.Rat

/-!
# Sums over paths, cycles and partitions

For a square array `B` of elements of a commutative ring, indexed by a type `α`:
`pathSum B V u v` is the sum over all orderings `w₁, …, wₙ` of the finite set `V` of the
products `B u w₁ * B w₁ w₂ * ⋯ * B wₙ v`; `cycSum B S` is the sum over the cyclic orders of
`S` of the products of the entries along the cycle; `partSum w U` is the sum over the
partitions of `U` into blocks of the products of the weights `w` of the blocks; and
`cycleSum x B U` is the sum over the permutations of `U` of the products, over the cycles, of
`x` of the length of the cycle times the product of the entries of `B` along the cycle.

## Main results

* `WKnot.pathSum_of_nonempty`, `WKnot.pathSum_eq_sum_last`: the first and the last step of a path.
* `WKnot.pathSum_insert`: cutting the paths at a point.
* `WKnot.cycSum_eq_pathSum`: any point of a cycle may be taken as its base point.
* `WKnot.partSum_eq_sum`: the block of any chosen point.
* `WKnot.partSum_union`, `WKnot.cycleSum_union`: the sums are multiplicative over two sets that
  do not interact.
* `WKnot.cycleSum_eq_sum`: the cycle of any chosen point.
* `WKnot.cycleSum_eq_prod_of_rank`: an array that is triangular for some ranking of the points
  has no cycles through two or more points.
-/

namespace WKnot

open Finset

variable {α β A A' : Type*} [DecidableEq α] [DecidableEq β] [CommRing A] [CommRing A']

/-- The sum over all orderings `w₁, …, wₙ` of `V` of `B u w₁ * B w₁ w₂ * ⋯ * B wₙ v`. -/
def pathSum (B : α → α → A) (V : Finset α) (u v : α) : A :=
  if V = ∅ then B u v else ∑ w ∈ V.attach, B u w.1 * pathSum B (V.erase w.1) w.1 v
termination_by V.card
decreasing_by exact card_erase_lt_of_mem w.2

/-- The sum over the cyclic orders of `S` of the products of the entries of `B` along the
cycle; for a set with one element `m` it is `B m m`, and for the empty set it is `0`. -/
noncomputable def cycSum (B : α → α → A) (S : Finset α) : A :=
  if h : S.Nonempty then pathSum B (S.erase h.choose) h.choose h.choose else 0

/-- The sum over the partitions of `U` into nonempty blocks of the products of the weights of
the blocks. -/
noncomputable def partSum (w : Finset α → A) (U : Finset α) : A :=
  if h : U.Nonempty then
    ∑ S ∈ (U.erase h.choose).powerset.attach,
      w (insert h.choose S.1) * partSum w (U \ insert h.choose S.1)
  else 1
termination_by U.card
decreasing_by
  refine card_lt_card ⟨sdiff_subset, fun hsub => ?_⟩
  have hmem : h.choose ∈ U \ insert h.choose S.1 := hsub h.choose_spec
  simp at hmem

/-- The sum over the permutations of `U` of the products over the cycles of the permutation:
a cycle through the set `S` contributes `x S.card` times the product of the entries of `B`
along the cycle. -/
noncomputable def cycleSum (x : ℕ → A) (B : α → α → A) (U : Finset α) : A :=
  partSum (fun S => x S.card * cycSum B S) U


/-! ### Sums over subsets -/

/-- Summing over the subsets of `V` and then over the points of the subset is summing over the
points `w` of `V` and then over the subsets `insert w S` with `S ⊆ V.erase w`. -/
theorem sum_powerset_sum_mem (V : Finset α) (g : Finset α → α → A) :
    ∑ S ∈ V.powerset, ∑ w ∈ S, g S w =
      ∑ w ∈ V, ∑ S ∈ (V.erase w).powerset, g (insert w S) w := by
  have h1 : ∀ S ∈ V.powerset, ∑ w ∈ S, g S w = ∑ w ∈ V, if w ∈ S then g S w else 0 := by
    intro S hS
    rw [sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hS)]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have e : V.powerset = (insert w (V.erase w)).powerset := by rw [insert_erase hw]
  rw [e, sum_powerset_insert (notMem_erase w V)]
  have h2 : ∑ S ∈ (V.erase w).powerset, (if w ∈ S then g S w else 0) = 0 :=
    sum_eq_zero fun S hS => if_neg fun hwS => notMem_erase w V (mem_powerset.mp hS hwS)
  rw [h2, zero_add]
  exact sum_congr rfl fun S _ => if_pos (mem_insert_self w S)

/-- Summing over the ordered pairs of disjoint subsets of `T` in the two possible orders. -/
theorem sum_powerset_sum_powerset_sdiff (T : Finset α) (g : Finset α → Finset α → A) :
    ∑ S ∈ T.powerset, ∑ S' ∈ (T \ S).powerset, g S S' =
      ∑ S' ∈ T.powerset, ∑ S ∈ (T \ S').powerset, g S S' := by
  refine sum_comm' fun S S' => ?_
  simp only [mem_powerset, subset_sdiff]
  exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩

/-- Summing over the subsets of `T` or over their complements in `T`. -/
theorem sum_powerset_sdiff (T : Finset α) (g : Finset α → A) :
    ∑ S ∈ T.powerset, g (T \ S) = ∑ S ∈ T.powerset, g S := by
  refine sum_nbij' (fun S => T \ S) (fun S => T \ S) ?_ ?_ ?_ ?_ ?_
  · exact fun S _ => mem_powerset.mpr sdiff_subset
  · exact fun S _ => mem_powerset.mpr sdiff_subset
  · exact fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · exact fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · exact fun S _ => rfl

/-! ### Paths -/

/-- With no point in between, the path sum is the entry. -/
theorem pathSum_empty (B : α → α → A) (u v : α) : pathSum B ∅ u v = B u v := by
  rw [pathSum, if_pos rfl]

/-- The first step of a path. -/
theorem pathSum_of_nonempty (B : α → α → A) {V : Finset α} (hV : V.Nonempty) (u v : α) :
    pathSum B V u v = ∑ w ∈ V, B u w * pathSum B (V.erase w) w v := by
  rw [pathSum, if_neg hV.ne_empty]
  exact sum_attach V fun w => B u w * pathSum B (V.erase w) w v

/-- The path sum through one point. -/
theorem pathSum_singleton (B : α → α → A) (w u v : α) :
    pathSum B {w} u v = B u w * B w v := by
  rw [pathSum_of_nonempty B (singleton_nonempty w), sum_singleton, erase_singleton,
    pathSum_empty]

/-- The last step of a path. -/
theorem pathSum_eq_sum_last (B : α → α → A) {V : Finset α} (hV : V.Nonempty) (u v : α) :
    pathSum B V u v = ∑ w ∈ V, pathSum B (V.erase w) u w * B w v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    have h1 : ∀ w ∈ V, B u w * pathSum B (V.erase w) w v =
        (if V.erase w = ∅ then B u w * B w v else 0) +
          ∑ z ∈ V.erase w, B u w * pathSum B ((V.erase w).erase z) w z * B z v := by
      intro w hw
      rcases (V.erase w).eq_empty_or_nonempty with he | hne
      · rw [if_pos he, he, sum_empty, add_zero, pathSum_empty]
      · rw [if_neg hne.ne_empty, zero_add, ih (V.erase w) (erase_ssubset hw) hne, mul_sum]
        exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
    have h2 : ∀ z ∈ V, pathSum B (V.erase z) u z * B z v =
        (if V.erase z = ∅ then B u z * B z v else 0) +
          ∑ w ∈ V.erase z, B u w * pathSum B ((V.erase z).erase w) w z * B z v := by
      intro z _
      rcases (V.erase z).eq_empty_or_nonempty with he | hne
      · rw [if_pos he, he, sum_empty, add_zero, pathSum_empty]
      · rw [if_neg hne.ne_empty, zero_add, pathSum_of_nonempty B hne, sum_mul]
    have h3 : ∑ w ∈ V, ∑ z ∈ V.erase w, B u w * pathSum B ((V.erase w).erase z) w z * B z v =
        ∑ z ∈ V, ∑ w ∈ V.erase z, B u w * pathSum B ((V.erase w).erase z) w z * B z v :=
      sum_comm' fun w z => by
        simp only [mem_erase]
        exact ⟨fun ⟨hw, hne, hz⟩ => ⟨⟨hne.symm, hw⟩, hz⟩, fun ⟨⟨hne, hw⟩, hz⟩ => ⟨hw, hne.symm, hz⟩⟩
    rw [pathSum_of_nonempty B hV, sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib,
      sum_add_distrib, h3]
    congr 1
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by rw [erase_right_comm]

/-- A path sum only depends on the entries in the rows of `u` and `V` and the columns of `V`
and `v`. -/
theorem pathSum_congr {B B' : α → α → A} {V : Finset α} {u v : α}
    (h : ∀ i ∈ insert u V, ∀ j ∈ insert v V, B i j = B' i j) :
    pathSum B V u v = pathSum B' V u v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · rw [pathSum_empty, pathSum_empty]
      exact h u (mem_insert_self u ∅) v (mem_insert_self v ∅)
    · rw [pathSum_of_nonempty B hV, pathSum_of_nonempty B' hV]
      refine sum_congr rfl fun w hw => ?_
      rw [h u (mem_insert_self u V) w (mem_insert_of_mem hw),
        ih (V.erase w) (erase_ssubset hw) fun i hi j hj => h i ?_ j ?_]
      · rw [insert_erase hw] at hi
        exact mem_insert_of_mem hi
      · exact insert_subset_insert v (erase_subset w V) hj

/-- A path sum through points different from its two ends, with different ends if there is no
point in between, does not depend on the diagonal entries. -/
theorem pathSum_congr_of_ne {B B' : α → α → A} {V : Finset α} {u v : α} (hu : u ∉ V)
    (hv : v ∉ V) (huv : V = ∅ → u ≠ v)
    (h : ∀ i ∈ insert u V, ∀ j ∈ insert v V, i ≠ j → B i j = B' i j) :
    pathSum B V u v = pathSum B' V u v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · rw [pathSum_empty, pathSum_empty]
      exact h u (mem_insert_self u ∅) v (mem_insert_self v ∅) (huv rfl)
    · rw [pathSum_of_nonempty B hV, pathSum_of_nonempty B' hV]
      refine sum_congr rfl fun w hw => ?_
      have huw : u ≠ w := fun e => hu (e ▸ hw)
      have hwv : w ≠ v := fun e => hv (e ▸ hw)
      rw [h u (mem_insert_self u V) w (mem_insert_of_mem hw) huw,
        ih (V.erase w) (erase_ssubset hw) (notMem_erase w V)
          (fun hv' => hv (mem_of_mem_erase hv')) (fun _ => hwv) fun i hi j hj => h i ?_ j ?_]
      · rw [insert_erase hw] at hi
        exact mem_insert_of_mem hi
      · exact insert_subset_insert v (erase_subset w V) hj

/-- The image of a set under a map that is injective on it, without one point. -/
theorem image_erase_of_injOn {f : α → β} {V : Finset α} (hf : Set.InjOn f V) {w : α}
    (hw : w ∈ V) : (V.image f).erase (f w) = (V.erase w).image f := by
  ext b
  simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨hb, a, ha, rfl⟩
    exact ⟨a, ⟨fun e => hb (e ▸ rfl), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
    exact ⟨fun e => hne (hf ha hw e), a, ha, rfl⟩

/-- Path sums are carried along a map that is injective on the points in between. -/
theorem pathSum_image {f : α → β} {V : Finset α} (hf : Set.InjOn f V) (B : β → β → A)
    (u v : α) :
    pathSum B (V.image f) (f u) (f v) = pathSum (fun i j => B (f i) (f j)) V u v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · rw [image_empty, pathSum_empty, pathSum_empty]
    · rw [pathSum_of_nonempty B (hV.image f), pathSum_of_nonempty _ hV, sum_image hf]
      refine sum_congr rfl fun w hw => ?_
      rw [image_erase_of_injOn hf hw,
        ih (V.erase w) (erase_ssubset hw) (hf.mono (coe_subset.mpr (erase_subset w V)))]

/-- A ring homomorphism carries path sums to path sums. -/
theorem map_pathSum (f : A →+* A') (B : α → α → A) (V : Finset α) (u v : α) :
    f (pathSum B V u v) = pathSum (fun i j => f (B i j)) V u v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · rw [pathSum_empty, pathSum_empty]
    · rw [pathSum_of_nonempty B hV, pathSum_of_nonempty _ hV, map_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [map_mul, ih (V.erase w) (erase_ssubset hw)]

/-- Cutting the paths from `u` to `v` through `insert m V` at the point `m`. -/
theorem pathSum_insert (B : α → α → A) {V : Finset α} {m : α} (hm : m ∉ V) (u v : α) :
    pathSum B (insert m V) u v =
      ∑ S ∈ V.powerset, pathSum B S u m * pathSum B (V \ S) m v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    -- the first step of the paths on the right
    have h1 : ∀ S ∈ V.powerset, pathSum B S u m * pathSum B (V \ S) m v =
        (if S = ∅ then B u m * pathSum B V m v else 0) +
          ∑ w ∈ S, B u w * pathSum B (S.erase w) w m * pathSum B (V \ S) m v := by
      intro S _
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [if_pos rfl, sum_empty, add_zero, pathSum_empty, sdiff_empty]
      · rw [if_neg hS.ne_empty, zero_add, pathSum_of_nonempty B hS, sum_mul]
    rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq' V.powerset ∅,
      if_pos (empty_mem_powerset V), sum_powerset_sum_mem,
      pathSum_of_nonempty B (insert_nonempty m V), sum_insert hm, erase_insert hm]
    congr 1
    refine sum_congr rfl fun w hw => ?_
    have hwm : w ≠ m := fun e => hm (e ▸ hw)
    rw [erase_insert_of_ne (Ne.symm hwm), ih (V.erase w) (erase_ssubset hw)
      (fun h => hm (mem_of_mem_erase h)), mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hwS : w ∉ S := fun h => notMem_erase w V (mem_powerset.mp hS h)
    rw [erase_insert hwS, mul_assoc]
    congr 3
    ext a
    simp only [mem_sdiff, mem_erase, mem_insert]
    tauto

/-- A path sum vanishes if no entry leads from the rows of `U₁` to the columns of `U₂` and
the path starts in `U₁` and ends in `U₂`. -/
theorem pathSum_eq_zero_of_block {B : α → α → A} {U₁ U₂ : Finset α}
    (h : ∀ i ∈ U₁, ∀ j ∈ U₂, B i j = 0) {V : Finset α} (hV : V ⊆ U₁ ∪ U₂) {u v : α}
    (hu : u ∈ U₁) (hv : v ∈ U₂) : pathSum B V u v = 0 := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · rw [pathSum_empty]
      exact h u hu v hv
    · rw [pathSum_of_nonempty B hne]
      refine sum_eq_zero fun w hw => ?_
      by_cases hw₂ : w ∈ U₂
      · rw [h u hu w hw₂, zero_mul]
      · have hw₁ : w ∈ U₁ := (mem_union.mp (hV hw)).resolve_right hw₂
        rw [ih (V.erase w) (erase_ssubset hw) ((erase_subset w V).trans hV) hw₁, mul_zero]

/-! ### Cycles -/

/-- The cycle sum of the empty set is `0`. -/
theorem cycSum_empty (B : α → α → A) : cycSum B ∅ = 0 := by
  rw [cycSum, dif_neg Finset.not_nonempty_empty]

/-- The closed paths through all the points of `S` may be based at any point of `S`. -/
theorem pathSum_erase_eq (B : α → α → A) {S : Finset α} {m m' : α} (hm : m ∈ S) (hm' : m' ∈ S) :
    pathSum B (S.erase m) m m = pathSum B (S.erase m') m' m' := by
  by_cases hne : m = m'
  · rw [hne]
  have h1 : S.erase m = insert m' ((S.erase m).erase m') :=
    (insert_erase (mem_erase.mpr ⟨Ne.symm hne, hm'⟩)).symm
  have h2 : S.erase m' = insert m ((S.erase m).erase m') := by
    rw [erase_right_comm]
    exact (insert_erase (mem_erase.mpr ⟨hne, hm⟩)).symm
  have hmT : m ∉ (S.erase m).erase m' := fun h => notMem_erase m S (mem_of_mem_erase h)
  rw [h1, h2, pathSum_insert B (notMem_erase m' _), pathSum_insert B hmT,
    ← sum_powerset_sdiff ((S.erase m).erase m') fun S' =>
      pathSum B S' m' m * pathSum B ((S.erase m).erase m' \ S') m m']
  refine sum_congr rfl fun S' hS' => ?_
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS'), mul_comm]

/-- Any point of a cycle may be taken as its base point. -/
theorem cycSum_eq_pathSum (B : α → α → A) {S : Finset α} {m : α} (hm : m ∈ S) :
    cycSum B S = pathSum B (S.erase m) m m := by
  have hS : S.Nonempty := ⟨m, hm⟩
  rw [cycSum, dif_pos hS]
  exact pathSum_erase_eq B hS.choose_spec hm

/-- The cycle sum of one point is the diagonal entry. -/
theorem cycSum_singleton (B : α → α → A) (m : α) : cycSum B {m} = B m m := by
  rw [cycSum_eq_pathSum B (mem_singleton_self m), erase_singleton, pathSum_empty]

/-- A cycle sum only depends on the entries with both indices in the set. -/
theorem cycSum_congr {B B' : α → α → A} {S : Finset α}
    (h : ∀ i ∈ S, ∀ j ∈ S, B i j = B' i j) : cycSum B S = cycSum B' S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · rw [cycSum_empty, cycSum_empty]
  · rw [cycSum_eq_pathSum B hm, cycSum_eq_pathSum B' hm]
    refine pathSum_congr fun i hi j hj => h i ?_ j ?_
    · rwa [insert_erase hm] at hi
    · rwa [insert_erase hm] at hj

/-- A cycle sum over at least two points does not depend on the diagonal entries. -/
theorem cycSum_congr_of_one_lt {B B' : α → α → A} {S : Finset α} (hS : 1 < S.card)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B i j = B' i j) : cycSum B S = cycSum B' S := by
  obtain ⟨m, hm⟩ : S.Nonempty := card_pos.mp (by omega)
  rw [cycSum_eq_pathSum B hm, cycSum_eq_pathSum B' hm]
  refine pathSum_congr_of_ne (notMem_erase m S) (notMem_erase m S) (fun he => ?_)
    fun i hi j hj => h i ?_ j ?_
  · have hc := card_erase_of_mem hm
    rw [he, card_empty] at hc
    omega
  · rwa [insert_erase hm] at hi
  · rwa [insert_erase hm] at hj

/-- Cycle sums are carried along a map that is injective on the set. -/
theorem cycSum_image {f : α → β} {S : Finset α} (hf : Set.InjOn f S) (B : β → β → A) :
    cycSum B (S.image f) = cycSum (fun i j => B (f i) (f j)) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · rw [image_empty, cycSum_empty, cycSum_empty]
  · rw [cycSum_eq_pathSum B (mem_image_of_mem f hm), cycSum_eq_pathSum _ hm,
      image_erase_of_injOn hf hm,
      pathSum_image (hf.mono (coe_subset.mpr (erase_subset m S)))]

/-- A ring homomorphism carries cycle sums to cycle sums. -/
theorem map_cycSum (f : A →+* A') (B : α → α → A) (S : Finset α) :
    f (cycSum B S) = cycSum (fun i j => f (B i j)) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · rw [cycSum_empty, cycSum_empty, map_zero]
  · rw [cycSum_eq_pathSum B hm, cycSum_eq_pathSum _ hm, map_pathSum]

/-- A cycle sum vanishes if the cycle meets two sets and no entry leads from the first to
the second. -/
theorem cycSum_eq_zero_of_block {B : α → α → A} {U₁ U₂ : Finset α}
    (h : ∀ i ∈ U₁, ∀ j ∈ U₂, B i j = 0) {S : Finset α} (hS : S ⊆ U₁ ∪ U₂)
    (h₁ : (S ∩ U₁).Nonempty) (h₂ : (S ∩ U₂).Nonempty) : cycSum B S = 0 := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  rw [mem_inter] at ha₁ ha₂
  rw [cycSum_eq_pathSum B ha₁.1]
  by_cases hne : a₂ = a₁
  · exact pathSum_eq_zero_of_block h ((erase_subset a₁ S).trans hS) ha₁.2 (hne ▸ ha₂.2)
  · rw [← insert_erase (mem_erase.mpr ⟨hne, ha₂.1⟩), pathSum_insert B (notMem_erase a₂ _)]
    refine sum_eq_zero fun S' hS' => ?_
    rw [pathSum_eq_zero_of_block h ?_ ha₁.2 ha₂.2, zero_mul]
    exact (mem_powerset.mp hS').trans (((erase_subset _ _).trans (erase_subset _ _)).trans hS)

/-! ### Partitions -/

/-- The empty set has one partition, the empty one, of weight `1`. -/
theorem partSum_empty (w : Finset α → A) : partSum w ∅ = 1 := by
  rw [partSum, dif_neg Finset.not_nonempty_empty]

/-- The sum over the partitions of `U`, by the block of the point chosen in the definition. -/
theorem partSum_eq_sum_choose (w : Finset α → A) {U : Finset α} (h : U.Nonempty) :
    partSum w U = ∑ S ∈ (U.erase h.choose).powerset,
      w (insert h.choose S) * partSum w (U \ insert h.choose S) := by
  rw [partSum, dif_pos h]
  exact sum_attach _ fun S => w (insert h.choose S) * partSum w (U \ insert h.choose S)

/-- Removing a block that contains a point of `U` makes `U` smaller. -/
theorem sdiff_insert_ssubset {U : Finset α} {u : α} (hu : u ∈ U) (S : Finset α) :
    U \ insert u S ⊂ U :=
  ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hu)).2 (mem_insert_self u S)⟩

/-- The sum over the blocks of a point `m`, expanded once more at a second point `u`: either
the two points lie in two blocks, or they lie in one block. -/
theorem sum_partSum_eq_add (w : Finset α → A) {U : Finset α} {m u : α} (hm : m ∈ U)
    (hu : u ∈ U) (hne : m ≠ u)
    (ih : ∀ U' ⊂ U, ∀ u' ∈ U', partSum w U' =
      ∑ S ∈ (U'.erase u').powerset, w (insert u' S) * partSum w (U' \ insert u' S)) :
    ∑ S ∈ (U.erase m).powerset, w (insert m S) * partSum w (U \ insert m S) =
      ∑ S ∈ ((U.erase m).erase u).powerset, ∑ S' ∈ ((U.erase m).erase u \ S).powerset,
        w (insert m S) * w (insert u S') * partSum w ((U.erase m).erase u \ (S ∪ S')) +
      ∑ S ∈ ((U.erase m).erase u).powerset,
        w (insert m (insert u S)) * partSum w (U \ insert m (insert u S)) := by
  have hu' : u ∈ U.erase m := mem_erase.mpr ⟨Ne.symm hne, hu⟩
  have e : (U.erase m).powerset = (insert u ((U.erase m).erase u)).powerset := by
    rw [insert_erase hu']
  rw [e, sum_powerset_insert (notMem_erase u _)]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hST := mem_powerset.mp hS
  have huU' : u ∈ U \ insert m S := by
    rw [mem_sdiff, mem_insert]
    exact ⟨hu, fun h => h.elim (fun h => hne h.symm) fun h => notMem_erase u _ (hST h)⟩
  have e2 : (U \ insert m S).erase u = (U.erase m).erase u \ S := by
    ext a
    simp only [mem_sdiff, mem_erase, mem_insert]
    tauto
  rw [ih _ (sdiff_insert_ssubset hm S) u huU', mul_sum, e2]
  refine sum_congr rfl fun S' _ => ?_
  rw [mul_assoc]
  congr 3
  ext a
  simp only [mem_sdiff, mem_erase, mem_insert, mem_union]
  tauto

/-- The block of any chosen point: the sum over the partitions of `U` is the sum over the
blocks `insert u S` that contain `u` of the weight of the block times the sum over the
partitions of the rest. -/
theorem partSum_eq_sum (w : Finset α → A) {U : Finset α} {u : α} (hu : u ∈ U) :
    partSum w U = ∑ S ∈ (U.erase u).powerset, w (insert u S) * partSum w (U \ insert u S) := by
  induction U using Finset.strongInduction generalizing u with
  | H U ih =>
    have hU : U.Nonempty := ⟨u, hu⟩
    rw [partSum_eq_sum_choose w hU]
    by_cases hne : hU.choose = u
    · rw [hne]
    · rw [sum_partSum_eq_add w hU.choose_spec hu hne fun U' hU' u' hu' => ih U' hU' hu',
        sum_partSum_eq_add w hu hU.choose_spec (Ne.symm hne) fun U' hU' u' hu' => ih U' hU' hu',
        erase_right_comm (a := u)]
      congr 1
      · refine (sum_powerset_sum_powerset_sdiff _ _).trans ?_
        refine sum_congr rfl fun S' _ => sum_congr rfl fun S _ => ?_
        rw [mul_comm (w _) (w _), union_comm]
      · exact sum_congr rfl fun S _ => by rw [insert_comm]

/-- A set with one point has one partition. -/
theorem partSum_singleton (w : Finset α → A) (u : α) : partSum w {u} = w {u} := by
  rw [partSum_eq_sum w (mem_singleton_self u), erase_singleton, powerset_empty, sum_singleton,
    insert_empty_eq, Finset.sdiff_self, partSum_empty, mul_one]

/-- A sum over partitions only depends on the weights of the nonempty subsets. -/
theorem partSum_congr {w w' : Finset α → A} {U : Finset α}
    (h : ∀ S ⊆ U, S.Nonempty → w S = w' S) : partSum w U = partSum w' U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [partSum_empty, partSum_empty]
    · rw [partSum_eq_sum w hu, partSum_eq_sum w' hu]
      refine sum_congr rfl fun S hS => ?_
      have hsub : insert u S ⊆ U :=
        insert_subset hu ((mem_powerset.mp hS).trans (erase_subset u U))
      rw [h _ hsub (insert_nonempty u S), ih (U \ insert u S) (sdiff_insert_ssubset hu S)
        fun S' hS' hne => h S' (hS'.trans sdiff_subset) hne]

/-- Sums over partitions are carried along a map that is injective on the set. -/
theorem partSum_image {f : α → β} {U : Finset α} (hf : Set.InjOn f U) (w : Finset β → A) :
    partSum w (U.image f) = partSum (fun S => w (S.image f)) U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [image_empty, partSum_empty, partSum_empty]
    · rw [partSum_eq_sum w (mem_image_of_mem f hu), partSum_eq_sum _ hu,
        image_erase_of_injOn hf hu, powerset_image,
        sum_image (image_injOn_powerset_of_injOn (hf.mono (coe_subset.mpr (erase_subset u U))))]
      refine sum_congr rfl fun S hS => ?_
      have hSU : insert u S ⊆ U :=
        insert_subset hu ((mem_powerset.mp hS).trans (erase_subset u U))
      rw [← image_insert, ← Finset.image_sdiff_of_injOn hf hSU,
        ih _ (sdiff_insert_ssubset hu S) (hf.mono (coe_subset.mpr sdiff_subset))]

/-- A ring homomorphism carries sums over partitions to sums over partitions. -/
theorem map_partSum (f : A →+* A') (w : Finset α → A) (U : Finset α) :
    f (partSum w U) = partSum (fun S => f (w S)) U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [partSum_empty, partSum_empty, map_one]
    · rw [partSum_eq_sum w hu, partSum_eq_sum _ hu, map_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [map_mul, ih _ (sdiff_insert_ssubset hu S)]

/-- If every block that meets both `U₁` and `U₂` has weight `0`, the sum over the partitions
of `U₁ ∪ U₂` is the product of the sums over the partitions of `U₁` and of `U₂`. -/
theorem partSum_union {w : Finset α → A} {U₁ U₂ : Finset α} (hd : Disjoint U₁ U₂)
    (h : ∀ S ⊆ U₁ ∪ U₂, (S ∩ U₁).Nonempty → (S ∩ U₂).Nonempty → w S = 0) :
    partSum w (U₁ ∪ U₂) = partSum w U₁ * partSum w U₂ := by
  induction U₁ using Finset.strongInduction with
  | H U₁ ih =>
    rcases U₁.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [empty_union, partSum_empty, one_mul]
    · have hsub : (U₁.erase u).powerset ⊆ ((U₁ ∪ U₂).erase u).powerset :=
        powerset_mono.mpr (erase_subset_erase u subset_union_left)
      rw [partSum_eq_sum w (mem_union_left U₂ hu), partSum_eq_sum w hu, sum_mul,
        ← sum_subset hsub]
      · refine sum_congr rfl fun S hS => ?_
        have hS₁ : insert u S ⊆ U₁ :=
          insert_subset hu ((mem_powerset.mp hS).trans (erase_subset u U₁))
        have e : (U₁ ∪ U₂) \ insert u S = (U₁ \ insert u S) ∪ U₂ := by
          rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (hd.symm.mono_right hS₁)]
        rw [e, ih _ (sdiff_insert_ssubset hu S) (hd.mono_left sdiff_subset)
          fun S' hS' h₁ h₂ => h S' (hS'.trans (union_subset_union_left sdiff_subset))
            (h₁.mono (inter_subset_inter_left sdiff_subset)) h₂, mul_assoc]
      · intro S hS hS'
        have hSU := mem_powerset.mp hS
        obtain ⟨a, haS, ha⟩ := not_subset.mp fun hsub' => hS' (mem_powerset.mpr hsub')
        have ha' := mem_erase.mp (hSU haS)
        have ha₂ : a ∈ U₂ :=
          (mem_union.mp ha'.2).resolve_left fun ha₁ => ha (mem_erase.mpr ⟨ha'.1, ha₁⟩)
        rw [h (insert u S) (insert_subset (mem_union_left U₂ hu) (hSU.trans (erase_subset _ _)))
          ⟨u, mem_inter.mpr ⟨mem_insert_self u S, hu⟩⟩
          ⟨a, mem_inter.mpr ⟨mem_insert_of_mem haS, ha₂⟩⟩, zero_mul]

/-- If all blocks with at least two points have weight `0`, only the partition into points
is left. -/
theorem partSum_eq_prod {w : Finset α → A} {U : Finset α}
    (h : ∀ S ⊆ U, 1 < S.card → w S = 0) : partSum w U = ∏ u ∈ U, w {u} := by
  induction U using Finset.induction_on with
  | empty => rw [partSum_empty, prod_empty]
  | insert a U ha ih =>
    rw [partSum_eq_sum w (mem_insert_self a U), erase_insert ha, prod_insert ha,
      sum_eq_single ∅]
    · rw [insert_empty_eq, ← erase_eq, erase_insert ha,
        ih fun S hS => h S (hS.trans (subset_insert a U))]
    · intro S hS hne
      have haS : a ∉ S := fun haS => ha (mem_powerset.mp hS haS)
      rw [h (insert a S) (insert_subset_insert a (mem_powerset.mp hS)) ?_, zero_mul]
      rw [card_insert_of_notMem haS]
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      omega
    · exact fun h' => absurd (empty_mem_powerset U) h'

/-! ### Permutations -/

/-- The empty set has one permutation, of weight `1`. -/
theorem cycleSum_empty (x : ℕ → A) (B : α → α → A) : cycleSum x B ∅ = 1 :=
  partSum_empty _

/-- The sum over the permutations of a single point. -/
theorem cycleSum_singleton (x : ℕ → A) (B : α → α → A) (u : α) :
    cycleSum x B {u} = x 1 * B u u := by
  rw [cycleSum, partSum_singleton, card_singleton, cycSum_singleton]

/-- The cycle of any chosen point. -/
theorem cycleSum_eq_sum (x : ℕ → A) (B : α → α → A) {U : Finset α} {u : α} (hu : u ∈ U) :
    cycleSum x B U = ∑ S ∈ (U.erase u).powerset,
      x (S.card + 1) * pathSum B S u u * cycleSum x B (U \ insert u S) := by
  rw [cycleSum, partSum_eq_sum _ hu]
  refine sum_congr rfl fun S hS => ?_
  have huS : u ∉ S := fun h => notMem_erase u U (mem_powerset.mp hS h)
  rw [card_insert_of_notMem huS, cycSum_eq_pathSum B (mem_insert_self u S), erase_insert huS]
  rfl

/-- A sum over permutations only depends on the entries with both indices in the set. -/
theorem cycleSum_congr {x : ℕ → A} {B B' : α → α → A} {U : Finset α}
    (h : ∀ i ∈ U, ∀ j ∈ U, B i j = B' i j) : cycleSum x B U = cycleSum x B' U :=
  partSum_congr fun S hS _ => by
    rw [cycSum_congr fun i hi j hj => h i (hS hi) j (hS hj)]

/-- Sums over permutations are carried along a map that is injective on the set. -/
theorem cycleSum_image {f : α → β} {U : Finset α} (hf : Set.InjOn f U) (x : ℕ → A)
    (B : β → β → A) :
    cycleSum x B (U.image f) = cycleSum x (fun i j => B (f i) (f j)) U := by
  rw [cycleSum, cycleSum, partSum_image hf]
  refine partSum_congr fun S hS _ => ?_
  have hfS : Set.InjOn f S := hf.mono (coe_subset.mpr hS)
  rw [card_image_of_injOn hfS, cycSum_image hfS]

/-- A ring homomorphism carries sums over permutations to sums over permutations. -/
theorem map_cycleSum (f : A →+* A') (x : ℕ → A) (B : α → α → A) (U : Finset α) :
    f (cycleSum x B U) = cycleSum (fun n => f (x n)) (fun i j => f (B i j)) U := by
  rw [cycleSum, cycleSum, map_partSum]
  refine partSum_congr fun S _ _ => ?_
  rw [map_mul, map_cycSum]

/-- If no entry leads from `U₁` to `U₂`, every cycle stays in one of the two sets, and the
sum over the permutations of `U₁ ∪ U₂` is the product of the sums for `U₁` and for `U₂`. -/
theorem cycleSum_union (x : ℕ → A) {B : α → α → A} {U₁ U₂ : Finset α} (hd : Disjoint U₁ U₂)
    (h : ∀ i ∈ U₁, ∀ j ∈ U₂, B i j = 0) :
    cycleSum x B (U₁ ∪ U₂) = cycleSum x B U₁ * cycleSum x B U₂ :=
  partSum_union hd fun S hS h₁ h₂ => by
    rw [cycSum_eq_zero_of_block h hS h₁ h₂, mul_zero]

/-- If no entry leads from a point to a point that is not smaller, for some ranking `r` of
the points, there are no cycles through two or more points. -/
theorem cycleSum_eq_prod_of_rank (x : ℕ → A) {B : α → α → A} {U : Finset α} (r : α → ℕ)
    (h : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → r i ≤ r j → B i j = 0) :
    cycleSum x B U = ∏ u ∈ U, (x 1 * B u u) := by
  rw [cycleSum, partSum_eq_prod]
  · refine prod_congr rfl fun u _ => ?_
    rw [card_singleton, cycSum_singleton]
  · intro S hS hcard
    obtain ⟨m, hm, hmin⟩ := exists_min_image S r (card_pos.mp (by omega))
    have hne : (S.erase m).Nonempty := by
      rw [← card_pos, card_erase_of_mem hm]
      omega
    have h0 : ∀ w ∈ S.erase m, B m w * pathSum B ((S.erase m).erase w) w m = 0 := by
      intro w hw
      rw [h m (hS hm) w (hS (mem_of_mem_erase hw)) (ne_of_mem_erase hw).symm
        (hmin w (mem_of_mem_erase hw)), zero_mul]
    rw [cycSum_eq_pathSum B hm, pathSum_of_nonempty B hne, sum_eq_zero h0, mul_zero]

end WKnot
