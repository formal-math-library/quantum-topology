/-
Weights on a finite forest with negative total.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# A deepest negative subtree of a weighted forest

A finite set with a parent for some of its elements, the parent always of smaller depth, is a
forest.  If the total of a weight is negative, some element has a negative total on its subtree
and none of its descendants has.  Its own weight is then negative, and so is the total on every
part of its subtree that contains it and is closed under parents.

In the repair of the admissibility gap of Juhász, *Holomorphic discs and sutured manifolds*,
Proposition 9.18, the elements are the pieces of a level surface and the weights are the defects
of a generator.

## Main results

* `Sutured.NotTaut.sum_subtree`: a subtree is its root and the subtrees of the children.
* `Sutured.NotTaut.exists_deepest_neg`: the deepest element with negative total on its subtree.
* `Sutured.NotTaut.exists_pivot`: every rooted part of that subtree has negative total.
-/

open Finset

noncomputable section

namespace Sutured.NotTaut

variable {ι : Type*} [Fintype ι] (parent : ι → Option ι)

open scoped Classical in
/-- The elements from which the parents lead to `r`. -/
def subtree (r : ι) : Finset ι :=
  univ.filter fun i => Relation.ReflTransGen (fun a b => parent a = some b) i r

open scoped Classical in
/-- The elements with parent `r`. -/
def children (r : ι) : Finset ι :=
  univ.filter fun i => parent i = some r

variable {parent}

theorem mem_subtree {i r : ι} :
    i ∈ subtree parent r ↔ Relation.ReflTransGen (fun a b => parent a = some b) i r := by
  simp [subtree]

theorem mem_children {i r : ι} : i ∈ children parent r ↔ parent i = some r := by
  simp [children]

theorem self_mem_subtree (r : ι) : r ∈ subtree parent r :=
  mem_subtree.2 Relation.ReflTransGen.refl

variable {depth : ι → ℕ}

/-- The depth does not decrease away from the root of a subtree. -/
theorem depth_le_of_mem_subtree (hdepth : ∀ i j, parent i = some j → depth j < depth i) {i r : ι}
    (h : i ∈ subtree parent r) : depth r ≤ depth i := by
  rw [mem_subtree] at h
  induction h with
  | refl => rfl
  | tail _ hb ih => exact (hdepth _ _ hb).le.trans ih

/-- The parents of an element form a chain. -/
theorem subtree_comparable {i a b : ι} (ha : i ∈ subtree parent a) (hb : i ∈ subtree parent b) :
    a ∈ subtree parent b ∨ b ∈ subtree parent a := by
  rw [mem_subtree] at ha hb
  simp only [mem_subtree]
  induction ha with
  | refl => exact Or.inl hb
  | @tail u v _ huv ih =>
    rcases ih with h | h
    · rcases h.cases_head with h' | ⟨w, hw, h'⟩
      · subst h'
        exact Or.inr (Relation.ReflTransGen.single huv)
      · obtain rfl : v = w := Option.some_injective _ (huv.symm.trans hw)
        exact Or.inl h'
    · exact Or.inr (h.tail huv)

/-- The subtrees of two children of one element are disjoint. -/
theorem disjoint_subtree_children (hdepth : ∀ i j, parent i = some j → depth j < depth i) {r : ι} :
    (children parent r : Set ι).PairwiseDisjoint (subtree parent) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_children] at ha hb
  refine Finset.disjoint_left.2 fun i hia hib => ?_
  rcases subtree_comparable hia hib with h | h
  · rcases (mem_subtree.1 h).cases_head with h' | ⟨w, hw, h'⟩
    · exact hab h'
    · obtain rfl : r = w := Option.some_injective _ (ha.symm.trans hw)
      exact (hdepth _ _ hb).not_ge (depth_le_of_mem_subtree hdepth (mem_subtree.2 h'))
  · rcases (mem_subtree.1 h).cases_head with h' | ⟨w, hw, h'⟩
    · exact hab h'.symm
    · obtain rfl : r = w := Option.some_injective _ (hb.symm.trans hw)
      exact (hdepth _ _ ha).not_ge (depth_le_of_mem_subtree hdepth (mem_subtree.2 h'))

variable {R : Type*} [AddCommMonoid R]

/-- **A subtree** is its root and the subtrees of the children. -/
theorem sum_subtree (hdepth : ∀ i j, parent i = some j → depth j < depth i) (δ : ι → R) (r : ι) :
    ∑ i ∈ subtree parent r, δ i =
      δ r + ∑ c ∈ children parent r, ∑ i ∈ subtree parent c, δ i := by
  classical
  have hnot : r ∉ (children parent r).biUnion (subtree parent) := by
    intro h
    obtain ⟨c, hc, hrc⟩ := mem_biUnion.1 h
    exact (hdepth _ _ (mem_children.1 hc)).not_ge (depth_le_of_mem_subtree hdepth hrc)
  have hsplit : subtree parent r = insert r ((children parent r).biUnion (subtree parent)) := by
    ext i
    simp only [mem_insert, mem_biUnion, mem_children, mem_subtree]
    constructor
    · intro h
      rcases h.cases_tail with h' | ⟨c, hc, hcr⟩
      · exact Or.inl h'.symm
      · exact Or.inr ⟨c, hcr, hc⟩
    · rintro (rfl | ⟨c, hcr, hc⟩)
      · exact Relation.ReflTransGen.refl
      · exact hc.tail hcr
  rw [hsplit, sum_insert hnot, sum_biUnion (disjoint_subtree_children hdepth)]

open scoped Classical in
/-- The subtrees of the roots partition the forest. -/
theorem sum_subtree_roots (hdepth : ∀ i j, parent i = some j → depth j < depth i) (δ : ι → R) :
    ∑ r ∈ univ.filter (fun r => parent r = none), ∑ i ∈ subtree parent r, δ i = ∑ i, δ i := by
  rw [← sum_biUnion]
  · refine sum_congr (eq_univ_of_forall fun i => ?_) fun _ _ => rfl
    induction h : depth i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      cases hp : parent i with
      | none => exact mem_biUnion.2 ⟨i, by simp [hp], self_mem_subtree i⟩
      | some j =>
        obtain ⟨r, hr, hjr⟩ := mem_biUnion.1 (ih _ (h ▸ hdepth i j hp) j rfl)
        exact mem_biUnion.2
          ⟨r, hr, mem_subtree.2 (Relation.ReflTransGen.head hp (mem_subtree.1 hjr))⟩
  · intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    refine Finset.disjoint_left.2 fun i hia hib => ?_
    rcases subtree_comparable hia hib with h | h
    · rcases (mem_subtree.1 h).cases_head with h' | ⟨w, hw, -⟩
      · exact hab h'
      · simp [ha] at hw
    · rcases (mem_subtree.1 h).cases_head with h' | ⟨w, hw, -⟩
      · exact hab h'.symm
      · simp [hb] at hw

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {δ : ι → R}

/-- **The deepest negative subtree.**  With negative total, some element has negative weight and
negative total on its subtree, and no element below it has a negative total. -/
theorem exists_deepest_neg (hdepth : ∀ i j, parent i = some j → depth j < depth i)
    (hneg : ∑ i, δ i < 0) :
    ∃ r, δ r < 0 ∧ ∑ i ∈ subtree parent r, δ i < 0 ∧
      ∀ i ∈ subtree parent r, i ≠ r → 0 ≤ ∑ j ∈ subtree parent i, δ j := by
  classical
  have hex : (univ.filter fun r => ∑ i ∈ subtree parent r, δ i < 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    rw [← sum_subtree_roots hdepth] at hneg
    exact hneg.not_ge (sum_nonneg fun r _ => not_lt.1 (h (mem_univ r)))
  obtain ⟨r, hr, hmax⟩ := exists_max_image _ depth hex
  rw [mem_filter] at hr
  have hbelow : ∀ i ∈ subtree parent r, i ≠ r → 0 ≤ ∑ j ∈ subtree parent i, δ j := by
    intro i hi hne
    by_contra h
    rcases (mem_subtree.1 hi).cases_head with h' | ⟨w, hw, h'⟩
    · exact hne h'
    · have h1 := (depth_le_of_mem_subtree hdepth (mem_subtree.2 h')).trans_lt (hdepth _ _ hw)
      exact h1.not_ge (hmax i (mem_filter.2 ⟨mem_univ i, not_le.1 h⟩))
  have hchild : 0 ≤ ∑ c ∈ children parent r, ∑ i ∈ subtree parent c, δ i :=
    sum_nonneg fun c hc => hbelow c
      (mem_subtree.2 (Relation.ReflTransGen.single (mem_children.1 hc)))
      fun he => (hdepth _ _ (mem_children.1 hc)).ne (he ▸ rfl)
  have hδ : δ r < 0 := by
    have h := hr.2
    rw [sum_subtree hdepth] at h
    linarith
  exact ⟨r, hδ, hr.2, hbelow⟩

/-- Coefficients that do not increase away from the root of a subtree pair with the weights to
at most the coefficient of the root times the total, if the totals below are non-negative. -/
theorem sum_mul_le (hdepth : ∀ i j, parent i = some j → depth j < depth i) {r : ι}
    (hbelow : ∀ i ∈ subtree parent r, i ≠ r → 0 ≤ ∑ j ∈ subtree parent i, δ j) {a : ι → R}
    (hmono : ∀ i ∈ subtree parent r, i ≠ r → ∀ j, parent i = some j → a i ≤ a j) :
    ∑ i ∈ subtree parent r, a i * δ i ≤ a r * ∑ i ∈ subtree parent r, δ i := by
  induction h : (subtree parent r).card using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rw [sum_subtree hdepth, sum_subtree hdepth δ, mul_add, mul_sum]
    gcongr 1
    refine sum_le_sum fun c hc => ?_
    have hcr := mem_children.1 hc
    have hsub : subtree parent c ⊆ subtree parent r := fun i hi =>
      mem_subtree.2 ((mem_subtree.1 hi).tail hcr)
    have hr : r ∉ subtree parent c := fun hm =>
      (hdepth _ _ hcr).not_ge (depth_le_of_mem_subtree hdepth hm)
    have hne : c ≠ r := fun he => hr (he ▸ self_mem_subtree c)
    have hstep := ih _ (h ▸ card_lt_card ⟨hsub, fun hs => hr (hs (self_mem_subtree r))⟩)
      (r := c) (fun i hi _ => hbelow i (hsub hi) fun he => hr (he ▸ hi))
      (fun i hi _ => hmono i (hsub hi) fun he => hr (he ▸ hi)) rfl
    exact hstep.trans (mul_le_mul_of_nonneg_right (hmono c (hsub (self_mem_subtree c)) hne r hcr)
      (hbelow c (hsub (self_mem_subtree c)) hne))

omit depth in
/-- **The pivot.**  If a weight has negative total, some element of negative weight has negative
total, after adding a non-positive number to each weight, on every set that contains it and
contains the parent of each of its other elements. -/
theorem exists_pivot (hwf : WellFounded fun p i => parent i = some p) {χ : ι → R}
    (hχ : ∀ i, χ i ≤ 0) (hneg : ∑ i, δ i < 0) :
    ∃ r, δ r < 0 ∧ ∀ T : Finset ι, r ∈ T → (∀ i ∈ T, i ≠ r → ∃ p ∈ T, parent i = some p) →
      ∑ i ∈ T, (χ i + δ i) < 0 := by
  classical
  have hdepth : ∀ i j, parent i = some j →
      (univ.filter fun k => Relation.TransGen (fun p q => parent q = some p) k j).card <
        (univ.filter fun k => Relation.TransGen (fun p q => parent q = some p) k i).card := by
    refine fun i j hij => card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact hk.tail hij
    · exact hwf.transGen.irrefl.irrefl j
        (mem_filter.1 (h (mem_filter.2 ⟨mem_univ j, Relation.TransGen.single hij⟩))).2
  obtain ⟨r, hr, htot, hbelow⟩ := exists_deepest_neg hdepth hneg
  refine ⟨r, hr, fun T hrT hT => ?_⟩
  have hsub : T ⊆ subtree parent r := fun i hi => by
    induction i using hwf.induction with
    | h i ih =>
      obtain rfl | hne := eq_or_ne i r
      · exact self_mem_subtree i
      · obtain ⟨p, hp, hip⟩ := hT i hi hne
        exact mem_subtree.2 (Relation.ReflTransGen.head hip (mem_subtree.1 (ih p hip hp)))
  have hle := sum_mul_le hdepth hbelow (a := fun i => if i ∈ T then 1 else 0) fun i _ hne j hj => by
    by_cases hi : i ∈ T
    · obtain ⟨p, hp, hip⟩ := hT i hi hne
      obtain rfl : p = j := Option.some_injective _ (hip.symm.trans hj)
      simp [hi, hp]
    · simp only [hi, if_false]
      split_ifs <;> norm_num
  simp only [hrT, if_true, one_mul, ite_mul, zero_mul, sum_ite_mem,
    inter_eq_right.2 hsub] at hle
  rw [sum_add_distrib]
  linarith [sum_nonpos fun i (_ : i ∈ T) => hχ i]

end Ordered

end Sutured.NotTaut

end
