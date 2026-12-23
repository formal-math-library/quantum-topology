import Canon.Lemmas.WKnot.CycleSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sliding a head in a sum over permutations

The identity between sums over permutations that lies behind the 6T relation for the
weights of arrow diagrams.

## Main results

* `WKnot.pathSum_congr_of_nonempty`: a path sum through a nonempty set does not depend on the
  entry that leads from its first point directly to its last point.
* `WKnot.pathSum_congr_last`: the last point of a path may be replaced together with the
  column of the last step.
* `WKnot.pathSum_insert_sub`: the difference of the sums over the closed paths through a point
  `a`, for two arrays that differ only in the entries `(c, a)` and `(a, c)`.
* `WKnot.cycleSum_headSlide`: two pairs of arrays with the same difference of their sums over
  permutations.
-/

namespace WKnot

open Finset

variable {α A : Type*} [DecidableEq α] [CommRing A]

/-- A path sum through a nonempty set does not depend on the entry that leads from the first
point directly to the last point: it is enough that the two arrays agree in the entries whose
row or column belongs to the set. -/
theorem pathSum_congr_of_nonempty {B B' : α → α → A} {V : Finset α} (hV : V.Nonempty) {u v : α}
    (h : ∀ i ∈ insert u V, ∀ j ∈ insert v V, i ∈ V ∨ j ∈ V → B i j = B' i j) :
    pathSum B V u v = pathSum B' V u v := by
  rw [pathSum_of_nonempty B hV, pathSum_of_nonempty B' hV]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [h u (mem_insert_self u V) w (mem_insert_of_mem hw) (Or.inr hw)]
  congr 1
  refine pathSum_congr fun i hi j hj => ?_
  have hi' : i ∈ V := by
    rcases mem_insert.1 hi with rfl | hi
    · exact hw
    · exact mem_of_mem_erase hi
  have hj' : j ∈ insert v V := by
    rcases mem_insert.1 hj with rfl | hj
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_of_mem_erase hj)
  exact h i (mem_insert_of_mem hi') j hj' (Or.inl hi')

/-- The last point of a path may be replaced together with the column of the last step: if the
arrays `B` and `B'` agree in the columns of `T`, and the column of `v` in `B` is the column of
`v'` in `B'`, the paths from `u` through `T` to `v` in `B` and to `v'` in `B'` have the same
sum. -/
theorem pathSum_congr_last {B B' : α → α → A} {T : Finset α} {u v v' : α}
    (h : ∀ i ∈ insert u T, ∀ j ∈ T, B i j = B' i j) (hv : ∀ i ∈ insert u T, B i v = B' i v') :
    pathSum B T u v = pathSum B' T u v' := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [pathSum_empty, pathSum_empty]
    exact hv u (mem_insert_self _ _)
  · rw [pathSum_eq_sum_last B hT, pathSum_eq_sum_last B' hT]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hv z (mem_insert_of_mem hz)]
    congr 1
    refine pathSum_congr fun i hi j hj => ?_
    have hi' : i ∈ insert u T := by
      rcases mem_insert.1 hi with rfl | hi
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_of_mem_erase hi)
    have hj' : j ∈ T := by
      rcases mem_insert.1 hj with rfl | hj
      · exact hz
      · exact mem_of_mem_erase hj
    exact h i hi' j hj'

/-- The difference of the sums over the closed paths at `c` through `insert a V`, for two arrays
that agree except in the entries `(c, a)` and `(a, c)`: cutting the paths at `a`, only the paths
that go from `c` directly to `a`, or from `a` directly to `c`, contribute. -/
theorem pathSum_insert_sub {B B' : α → α → A} {U V : Finset α} {a c : α} (hac : a ≠ c)
    (hVU : V ⊆ U) (haU : a ∈ U) (hcU : c ∈ U) (haV : a ∉ V) (hcV : c ∉ V)
    (h : ∀ i ∈ U, ∀ j ∈ U, ¬ (i = c ∧ j = a) → ¬ (i = a ∧ j = c) → B i j = B' i j) :
    pathSum B (insert a V) c c - pathSum B' (insert a V) c c =
      (B c a - B' c a) * pathSum B V a c + pathSum B' V c a * (B a c - B' a c) := by
  rw [pathSum_insert B haV, pathSum_insert B' haV, ← Finset.sum_sub_distrib]
  have hP : ∀ S ∈ V.powerset, S ≠ ∅ → pathSum B S c a = pathSum B' S c a := by
    intro S hS hne
    have hSV := mem_powerset.1 hS
    refine pathSum_congr_of_nonempty (nonempty_iff_ne_empty.2 hne) fun i hi j hj hij => ?_
    have hiU : i ∈ U := by
      rcases mem_insert.1 hi with rfl | hi
      · exact hcU
      · exact hVU (hSV hi)
    have hjU : j ∈ U := by
      rcases mem_insert.1 hj with rfl | hj
      · exact haU
      · exact hVU (hSV hj)
    refine h i hiU j hjU ?_ ?_
    · rintro ⟨rfl, rfl⟩
      rcases hij with h1 | h1
      · exact hcV (hSV h1)
      · exact haV (hSV h1)
    · rintro ⟨rfl, rfl⟩
      rcases mem_insert.1 hi with h1 | h1
      · exact hac h1
      · exact haV (hSV h1)
  have hR : ∀ S ∈ V.powerset, S ≠ V → pathSum B (V \ S) a c = pathSum B' (V \ S) a c := by
    intro S hS hne
    have hSV := mem_powerset.1 hS
    have hne' : (V \ S).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      exact fun hVS => hne (Subset.antisymm hSV hVS)
    have hsub : V \ S ⊆ V := sdiff_subset
    refine pathSum_congr_of_nonempty hne' fun i hi j hj hij => ?_
    have hiU : i ∈ U := by
      rcases mem_insert.1 hi with rfl | hi
      · exact haU
      · exact hVU (hsub hi)
    have hjU : j ∈ U := by
      rcases mem_insert.1 hj with rfl | hj
      · exact hcU
      · exact hVU (hsub hj)
    refine h i hiU j hjU ?_ ?_
    · rintro ⟨rfl, rfl⟩
      rcases mem_insert.1 hi with h1 | h1
      · exact hac h1.symm
      · exact hcV (hsub h1)
    · rintro ⟨rfl, rfl⟩
      rcases hij with h1 | h1
      · exact haV (hsub h1)
      · exact hcV (hsub h1)
  have hsplit : ∀ S ∈ V.powerset,
      pathSum B S c a * pathSum B (V \ S) a c - pathSum B' S c a * pathSum B' (V \ S) a c =
        (pathSum B S c a - pathSum B' S c a) * pathSum B (V \ S) a c +
          pathSum B' S c a * (pathSum B (V \ S) a c - pathSum B' (V \ S) a c) :=
    fun S _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single ∅]
    · rw [pathSum_empty, pathSum_empty, sdiff_empty]
    · intro S hS hne
      rw [hP S hS hne, sub_self, zero_mul]
    · intro h0
      exact absurd (empty_mem_powerset V) h0
  · rw [Finset.sum_eq_single V]
    · rw [Finset.sdiff_self, pathSum_empty, pathSum_empty]
    · intro S hS hne
      rw [hR S hS hne, sub_self, mul_zero]
    · intro h0
      exact absurd (mem_powerset_self V) h0

/-- Two pairs of arrays with the same difference of their sums over permutations. The first
pair differs only in the entry `(c, a)`, by `1`; the second pair differs only in the entries
`(c, a)` and `(a, c)`, by `1` and `-1`. Away from `a` and `c` all four agree; in the second
pair the row of `a` is the sum of the rows of `a` and `c` of the first, the row of `c` is
the row of `c`, and the columns of `a` and `c` are both the column of `c`. -/
theorem cycleSum_headSlide (x : ℕ → A) {B₁ B₁' B₂ B₂' : α → α → A} {U : Finset α} {a c : α}
    (ha : a ∈ U) (hc : c ∈ U) (hac : a ≠ c)
    (h₁ : ∀ i ∈ U, ∀ j ∈ U, ¬ (i = c ∧ j = a) → B₁ i j = B₁' i j)
    (h₁ca : B₁ c a = B₁' c a + 1)
    (h₂ : ∀ i ∈ U, ∀ j ∈ U, ¬ (i = c ∧ j = a) → ¬ (i = a ∧ j = c) → B₂ i j = B₂' i j)
    (h₂ca : B₂ c a = B₂' c a + 1) (h₂ac : B₂ a c = B₂' a c - 1)
    (hR : ∀ i ∈ U, ∀ j ∈ U, i ≠ a → i ≠ c → j ≠ a → j ≠ c → B₂ i j = B₁ i j)
    (hrowa : ∀ j ∈ U, j ≠ a → j ≠ c → B₂ a j = B₁ a j + B₁ c j)
    (hrowc : ∀ j ∈ U, j ≠ a → j ≠ c → B₂ c j = B₁ c j)
    (hcola : ∀ i ∈ U, i ≠ a → i ≠ c → B₂ i a = B₁ i c)
    (hcolc : ∀ i ∈ U, i ≠ a → i ≠ c → B₂ i c = B₁ i c)
    (hac' : B₁ a c = B₂ c a * B₂ a c - B₂' c a * B₂' a c) :
    cycleSum x B₁ U - cycleSum x B₁' U = cycleSum x B₂ U - cycleSum x B₂' U := by
  have haUc : a ∈ U.erase c := mem_erase.2 ⟨hac, ha⟩
  have hins : U.erase c = insert a ((U.erase c).erase a) := (insert_erase haUc).symm
  have haW : a ∉ (U.erase c).erase a := notMem_erase a _
  have hW : ∀ i ∈ (U.erase c).erase a, i ∈ U ∧ i ≠ a ∧ i ≠ c := fun i hi =>
    ⟨mem_of_mem_erase (mem_of_mem_erase hi), (mem_erase.1 hi).1,
      (mem_erase.1 (mem_of_mem_erase hi)).1⟩
  generalize (U.erase c).erase a = W at hins haW hW
  have hcW : c ∉ W := fun h => (hW c h).2.2 rfl
  -- the cycle of `c` contains `a` or not
  have hexp : ∀ B : α → α → A, cycleSum x B U =
      ∑ V ∈ W.powerset, x (V.card + 1) * pathSum B V c c * cycleSum x B (U \ insert c V) +
        ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B (insert a V) c c *
          cycleSum x B (U \ insert c (insert a V)) := fun B => by
    rw [cycleSum_eq_sum x B hc, hins, Finset.sum_powerset_insert haW]
  -- membership facts for the sets that occur
  have hmemV : ∀ V ∈ W.powerset, ∀ i ∈ insert c V, i ∈ U ∧ i ≠ a := fun V hV i hi => by
    rcases mem_insert.1 hi with rfl | hi
    · exact ⟨hc, fun h => hac h.symm⟩
    · exact ⟨(hW i (mem_powerset.1 hV hi)).1, (hW i (mem_powerset.1 hV hi)).2.1⟩
  have hmemC : ∀ V : Finset α, ∀ i ∈ U \ insert c V, i ∈ U ∧ i ≠ c := fun V i hi =>
    ⟨(mem_sdiff.1 hi).1, fun h => (mem_sdiff.1 hi).2 (h ▸ mem_insert_self _ _)⟩
  have hmemC' : ∀ V : Finset α, ∀ i ∈ U \ insert c (insert a V), i ∈ U ∧ i ≠ a ∧ i ≠ c :=
    fun V i hi =>
      ⟨(mem_sdiff.1 hi).1,
        fun h => (mem_sdiff.1 hi).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _)),
        fun h => (mem_sdiff.1 hi).2 (h ▸ mem_insert_self _ _)⟩
  -- the terms in which the cycle of `c` does not contain `a` agree
  have hF₁ : ∑ V ∈ W.powerset, x (V.card + 1) * pathSum B₁ V c c *
        cycleSum x B₁ (U \ insert c V) =
      ∑ V ∈ W.powerset, x (V.card + 1) * pathSum B₁' V c c *
        cycleSum x B₁' (U \ insert c V) := by
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [pathSum_congr (B := B₁) (B' := B₁') fun i hi j hj =>
        h₁ i (hmemV V hV i hi).1 j (hmemV V hV j hj).1 fun hij => (hmemV V hV j hj).2 hij.2,
      cycleSum_congr (B := B₁) (B' := B₁') fun i hi j hj =>
        h₁ i (hmemC V i hi).1 j (hmemC V j hj).1 fun hij => (hmemC V i hi).2 hij.1]
  have hF₂ : ∑ V ∈ W.powerset, x (V.card + 1) * pathSum B₂ V c c *
        cycleSum x B₂ (U \ insert c V) =
      ∑ V ∈ W.powerset, x (V.card + 1) * pathSum B₂' V c c *
        cycleSum x B₂' (U \ insert c V) := by
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [pathSum_congr (B := B₂) (B' := B₂') fun i hi j hj =>
        h₂ i (hmemV V hV i hi).1 j (hmemV V hV j hj).1 (fun hij => (hmemV V hV j hj).2 hij.2)
          fun hij => (hmemV V hV i hi).2 hij.1,
      cycleSum_congr (B := B₂) (B' := B₂') fun i hi j hj =>
        h₂ i (hmemC V i hi).1 j (hmemC V j hj).1 (fun hij => (hmemC V i hi).2 hij.1)
          fun hij => (hmemC V j hj).2 hij.2]
  -- the terms in which the cycle of `c` contains `a`
  have hG₁ : ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B₁ (insert a V) c c *
        cycleSum x B₁ (U \ insert c (insert a V)) -
      ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B₁' (insert a V) c c *
        cycleSum x B₁' (U \ insert c (insert a V)) =
      ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B₁ V a c *
        cycleSum x B₁ (U \ insert c (insert a V)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVW := mem_powerset.1 hV
    have hcut := pathSum_insert_sub (B := B₁) (B' := B₁') hac (fun i hi => (hW i (hVW hi)).1)
      ha hc (fun h => haW (hVW h)) (fun h => hcW (hVW h))
      fun i hi j hj hij _ => h₁ i hi j hj hij
    have hC : cycleSum x B₁' (U \ insert c (insert a V)) =
        cycleSum x B₁ (U \ insert c (insert a V)) :=
      cycleSum_congr fun i hi j hj =>
        (h₁ i (hmemC' V i hi).1 j (hmemC' V j hj).1 fun hij => (hmemC' V i hi).2.2 hij.1).symm
    have hac₁ : B₁ a c = B₁' a c := h₁ a ha c hc fun hij => hac hij.1
    rw [hC]
    linear_combination x ((insert a V).card + 1) * cycleSum x B₁ (U \ insert c (insert a V)) *
      hcut + x ((insert a V).card + 1) * cycleSum x B₁ (U \ insert c (insert a V)) *
      pathSum B₁ V a c * h₁ca + x ((insert a V).card + 1) *
      cycleSum x B₁ (U \ insert c (insert a V)) * pathSum B₁' V c a * hac₁
  have hstar : ∀ V ∈ W.powerset, pathSum B₂ V a c - pathSum B₂' V c a = pathSum B₁ V a c := by
    intro V hV
    have hVW := mem_powerset.1 hV
    rcases V.eq_empty_or_nonempty with rfl | hne
    · rw [pathSum_empty, pathSum_empty, pathSum_empty]
      linear_combination (-1 : A) * hac' - B₂ a c * h₂ca - B₂' c a * h₂ac
    · have e1 : pathSum B₂' V c a = pathSum B₂ V c a := by
        refine pathSum_congr_of_nonempty hne fun i hi j hj hij => ?_
        have hiU : i ∈ U := by
          rcases mem_insert.1 hi with rfl | hi
          · exact hc
          · exact (hW i (hVW hi)).1
        have hjU : j ∈ U := by
          rcases mem_insert.1 hj with rfl | hj
          · exact ha
          · exact (hW j (hVW hj)).1
        refine (h₂ i hiU j hjU ?_ ?_).symm
        · rintro ⟨rfl, rfl⟩
          rcases hij with h1 | h1
          · exact hcW (hVW h1)
          · exact haW (hVW h1)
        · rintro ⟨rfl, rfl⟩
          rcases mem_insert.1 hi with h1 | h1
          · exact hac h1
          · exact haW (hVW h1)
      rw [e1, pathSum_of_nonempty B₂ hne a c, pathSum_of_nonempty B₂ hne c a,
        pathSum_of_nonempty B₁ hne a c, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨hwU, hwa, hwc⟩ := hW w (hVW hw)
      have hin : ∀ i ∈ insert w (V.erase w), i ∈ U ∧ i ≠ a ∧ i ≠ c := fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        · exact ⟨hwU, hwa, hwc⟩
        · exact hW i (hVW (mem_of_mem_erase hi))
      have e2 : pathSum B₂ (V.erase w) w c = pathSum B₁ (V.erase w) w c := by
        refine pathSum_congr fun i hi j hj => ?_
        obtain ⟨hiU, hia, hic⟩ := hin i hi
        rcases mem_insert.1 hj with rfl | hj
        · exact hcolc i hiU hia hic
        · obtain ⟨hjU, hja, hjc⟩ := hW j (hVW (mem_of_mem_erase hj))
          exact hR i hiU j hjU hia hic hja hjc
      have e3 : pathSum B₂ (V.erase w) w a = pathSum B₁ (V.erase w) w c := by
        refine pathSum_congr_last (fun i hi j hj => ?_) fun i hi => ?_
        · obtain ⟨hiU, hia, hic⟩ := hin i hi
          obtain ⟨hjU, hja, hjc⟩ := hW j (hVW (mem_of_mem_erase hj))
          exact hR i hiU j hjU hia hic hja hjc
        · obtain ⟨hiU, hia, hic⟩ := hin i hi
          exact hcola i hiU hia hic
      rw [e2, e3, hrowa w hwU hwa hwc, hrowc w hwU hwa hwc]
      ring
  have hG₂ : ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B₂ (insert a V) c c *
        cycleSum x B₂ (U \ insert c (insert a V)) -
      ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B₂' (insert a V) c c *
        cycleSum x B₂' (U \ insert c (insert a V)) =
      ∑ V ∈ W.powerset, x ((insert a V).card + 1) * pathSum B₁ V a c *
        cycleSum x B₁ (U \ insert c (insert a V)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVW := mem_powerset.1 hV
    have hcut := pathSum_insert_sub (B := B₂) (B' := B₂') hac (fun i hi => (hW i (hVW hi)).1)
      ha hc (fun h => haW (hVW h)) (fun h => hcW (hVW h)) h₂
    have hC : cycleSum x B₂' (U \ insert c (insert a V)) =
        cycleSum x B₂ (U \ insert c (insert a V)) :=
      cycleSum_congr fun i hi j hj =>
        (h₂ i (hmemC' V i hi).1 j (hmemC' V j hj).1 (fun hij => (hmemC' V i hi).2.2 hij.1)
          fun hij => (hmemC' V i hi).2.1 hij.1).symm
    have hC' : cycleSum x B₂ (U \ insert c (insert a V)) =
        cycleSum x B₁ (U \ insert c (insert a V)) :=
      cycleSum_congr fun i hi j hj =>
        hR i (hmemC' V i hi).1 j (hmemC' V j hj).1 (hmemC' V i hi).2.1 (hmemC' V i hi).2.2
          (hmemC' V j hj).2.1 (hmemC' V j hj).2.2
    rw [hC, hC']
    linear_combination x ((insert a V).card + 1) * cycleSum x B₁ (U \ insert c (insert a V)) *
      hcut + x ((insert a V).card + 1) * cycleSum x B₁ (U \ insert c (insert a V)) *
      pathSum B₂ V a c * h₂ca + x ((insert a V).card + 1) *
      cycleSum x B₁ (U \ insert c (insert a V)) * pathSum B₂' V c a * h₂ac +
      x ((insert a V).card + 1) * cycleSum x B₁ (U \ insert c (insert a V)) * hstar V hV
  rw [hexp B₁, hexp B₁', hexp B₂, hexp B₂']
  linear_combination hF₁ + hG₁ - hF₂ - hG₂

end WKnot
