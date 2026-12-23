import Canon.Lemmas.WFoam.Symbol.Kept
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Alternating sums over the subsets of a finite set

For a function `F` on finite sets of numbers with values in a module, `WFoamB.altSum R F U` is
the sum of the values `F S` over the subsets `S` of `U`, with the sign `(-1) ^ (|U| - |S|)`.
A resolution of an arrow diagram is such a sum, `F S` being the foam in which the arrows in `S`
are crossings. The rules are: a new element takes the difference
(`WFoamB.altSum_insert`), a function is the sum of its alternating sums
(`WFoamB.eq_sum_altSum`), the alternating sum of a product is the product of the alternating
sums (`WFoamB.altSum_pair`), and when every element of `U` is replaced by a block of elements,
only sums over at least `|U|` elements occur (`WFoamB.altSum_biUnion_mem`).
-/

namespace WFoamB

variable (R : Type*) [CommRing R] {V W X : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup X] [Module R X]

/-- The sum of the values of `F` on the subsets `S` of `U`, with sign `(-1) ^ (|U| - |S|)`. -/
def altSum (F : Finset ℕ → V) (U : Finset ℕ) : V :=
  ∑ S ∈ U.powerset, (-1 : R) ^ (U.card - S.card) • F S

/-- The alternating sum over the empty set is the value there. -/
@[simp] theorem altSum_empty (F : Finset ℕ → V) : altSum R F ∅ = F ∅ := by
  simp [altSum]

/-- A new element takes the difference. -/
theorem altSum_insert (F : Finset ℕ → V) {c : ℕ} {U : Finset ℕ} (hc : c ∉ U) :
    altSum R F (insert c U) = altSum R (fun S => F (insert c S)) U - altSum R F U := by
  unfold altSum
  rw [Finset.sum_powerset_insert hc, Finset.card_insert_of_notMem hc, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hle := Finset.card_le_card (Finset.mem_powerset.1 hS)
    rw [show U.card + 1 - S.card = U.card - S.card + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.card_insert_of_notMem fun h => hc (Finset.mem_powerset.1 hS h),
      Nat.add_sub_add_right]

variable {R}

/-- The alternating sum depends on the values on the subsets only. -/
theorem altSum_congr {F G : Finset ℕ → V} {U : Finset ℕ} (h : ∀ S ⊆ U, F S = G S) :
    altSum R F U = altSum R G U :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.1 hS)]

/-- Linear maps commute with alternating sums. -/
theorem map_altSum (f : V →ₗ[R] W) (F : Finset ℕ → V) (U : Finset ℕ) :
    f (altSum R F U) = altSum R (fun S => f (F S)) U := by
  simp [altSum, map_sum, map_smul]

/-- Alternating sums respect differences. -/
theorem altSum_sub (F G : Finset ℕ → V) (U : Finset ℕ) :
    altSum R (fun S => F S - G S) U = altSum R F U - altSum R G U := by
  simp [altSum, smul_sub, Finset.sum_sub_distrib]

/-- An element that changes nothing makes the alternating sum vanish. -/
theorem altSum_eq_zero {F : Finset ℕ → V} {c : ℕ} {U : Finset ℕ} (hc : c ∈ U)
    (h : ∀ S ⊆ U.erase c, F (insert c S) = F S) : altSum R F U = 0 := by
  rw [← Finset.insert_erase hc, altSum_insert R F (Finset.notMem_erase c U), altSum_congr h,
    sub_self]

/-- When two new elements together change no value, the alternating sum over both is minus the sum
of the alternating sums over one of them. -/
theorem altSum_insert_insert_eq {F : Finset ℕ → V} {a b : ℕ} {U : Finset ℕ} (hab : a ≠ b)
    (ha : a ∉ U) (hb : b ∉ U) (h : ∀ S ⊆ U, F (insert a (insert b S)) = F S) :
    altSum R F (insert a (insert b U)) =
      -(altSum R F (insert a U) + altSum R F (insert b U)) := by
  rw [altSum_insert R F (by simp [hab, ha]), altSum_insert R _ hb, altSum_congr h,
    altSum_insert R F ha, altSum_insert R F hb]
  abel

/-- The alternating sum over an image is the alternating sum of the values on the images. -/
theorem altSum_image {e : ℕ → ℕ} (F : Finset ℕ → V) {U : Finset ℕ} (he : Set.InjOn e ↑U) :
    altSum R F (U.image e) = altSum R (fun S => F (S.image e)) U := by
  induction U using Finset.induction_on generalizing F with
  | empty => simp
  | insert c U hc ih =>
    have he' : Set.InjOn e ↑U := he.mono (Finset.coe_subset.2 (Finset.subset_insert c U))
    have hc' : e c ∉ U.image e := by
      intro h
      obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 h
      exact hc (he (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self c U) hxc ▸ hx)
    rw [Finset.image_insert, altSum_insert R F hc', altSum_insert R _ hc, ih _ he', ih _ he']
    simp only [Finset.image_insert]

/-- A function is the sum of its alternating sums over the subsets. -/
theorem eq_sum_altSum (F : Finset ℕ → V) (U : Finset ℕ) :
    F U = ∑ T ∈ U.powerset, altSum R F T := by
  induction U using Finset.induction_on generalizing F with
  | empty => simp
  | insert c U hc ih =>
    rw [Finset.sum_powerset_insert hc, ← Finset.sum_add_distrib]
    refine (ih fun S => F (insert c S)).trans (Finset.sum_congr rfl fun T hT => ?_)
    rw [altSum_insert R F fun h => hc (Finset.mem_powerset.1 hT h), add_sub_cancel]

/-- The alternating sum of the values on the sets with `B` added is the sum of the alternating
sums over the sets with a part of `B` added. -/
theorem altSum_union (F : Finset ℕ → V) {U B : Finset ℕ} (h : Disjoint U B) :
    altSum R (fun S => F (S ∪ B)) U = ∑ W ∈ B.powerset, altSum R F (U ∪ W) := by
  induction B using Finset.induction_on generalizing F with
  | empty => simp
  | insert b B hb ih =>
    rw [Finset.disjoint_insert_right] at h
    rw [Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib]
    simp only [Finset.union_insert]
    refine (ih (fun S => F (insert b S)) h.2).trans (Finset.sum_congr rfl fun W hW => ?_)
    rw [altSum_insert R F, add_sub_cancel]
    exact fun hb' => (Finset.mem_union.1 hb').elim h.1
      fun hb'' => hb (Finset.mem_powerset.1 hW hb'')

/-- When every element is replaced by a block of elements, the blocks being disjoint, the
alternating sum is a combination of alternating sums over at least as many elements. -/
theorem altSum_biUnion_mem (B : ℕ → Finset ℕ) (F : Finset ℕ → V) {U : Finset ℕ}
    (hB : (↑U : Set ℕ).PairwiseDisjoint B) :
    altSum R (fun S => F (S.biUnion B)) U ∈ Submodule.span R
      {x | ∃ T ⊆ U.biUnion B, U.card ≤ T.card ∧ altSum R F T = x} := by
  induction U using Finset.induction_on generalizing F with
  | empty =>
    exact Submodule.subset_span ⟨∅, Finset.empty_subset _, le_rfl, by simp⟩
  | insert c U hc ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hB
    have h1 : altSum R (fun S => F (S.biUnion B)) (insert c U) =
        altSum R (fun S => (fun T => F (T ∪ B c) - F T) (S.biUnion B)) U := by
      rw [altSum_insert R _ hc, altSum_sub (fun S => F (S.biUnion B ∪ B c))]
      simp only [Finset.biUnion_insert, Finset.union_comm (B c)]
    rw [h1]
    refine (Submodule.span_le.2 ?_) (ih (fun T => F (T ∪ B c) - F T) hB.1)
    rintro _ ⟨T, hT, hTc, rfl⟩
    have hd : Disjoint T (B c) := by
      refine Finset.disjoint_of_subset_left hT
        ((Finset.disjoint_biUnion_left _ _ _).2 fun x hx => ?_)
      exact (hB.2 x hx fun h => hc (h ▸ hx)).symm
    rw [altSum_sub, altSum_union F hd,
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (B c)), Finset.union_empty,
      add_sub_cancel_left]
    refine Submodule.sum_mem _ fun W hW => Submodule.subset_span ⟨T ∪ W, ?_, ?_, rfl⟩
    · obtain ⟨-, hW'⟩ := Finset.mem_erase.1 hW
      rw [Finset.biUnion_insert, Finset.union_comm (B c)]
      exact Finset.union_subset_union hT (Finset.mem_powerset.1 hW')
    · obtain ⟨hW0, hW'⟩ := Finset.mem_erase.1 hW
      rw [Finset.card_insert_of_notMem hc, Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_right (Finset.mem_powerset.1 hW') hd)]
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hW0)
      omega

/-- An element above those shifted into the second set is shifted to the top. -/
theorem shiftedSet_insert_add (S : Finset ℕ) (p q : ℕ) :
    shiftedSet (insert (p + q) S) p = insert q (shiftedSet S p) := by
  ext k
  simp [mem_shiftedSet]

/-- The alternating sum of a product of a function of the numbers below `p` and a function of
the numbers from `p` on is the product of the alternating sums. -/
theorem altSum_pair (B : V →ₗ[R] W →ₗ[R] X) {f : Finset ℕ → V} (g : Finset ℕ → W) {p : ℕ}
    (hf : ∀ S c, p ≤ c → f (insert c S) = f S) (q : ℕ) :
    altSum R (fun S => B (f S) (g (shiftedSet S p))) (Finset.range (p + q)) =
      B (altSum R f (Finset.range p)) (altSum R g (Finset.range q)) := by
  induction q generalizing g with
  | zero =>
    rw [Finset.range_zero, altSum_empty, Nat.add_zero]
    refine Eq.trans (altSum_congr fun S hS => ?_) (map_altSum (B.flip (g ∅)) f _).symm
    rw [LinearMap.flip_apply, show shiftedSet S p = ∅ from Finset.eq_empty_of_forall_notMem
      fun k hk => by
        have := Finset.mem_range.1 (hS (mem_shiftedSet.1 hk))
        omega]
  | succ q ih =>
    rw [← Nat.add_assoc, Finset.range_add_one, altSum_insert R _ Finset.notMem_range_self,
      Finset.range_add_one (n := q), altSum_insert R g Finset.notMem_range_self, map_sub,
      ← ih g, ← ih fun S => g (insert q S)]
    refine congrArg (· - _) (altSum_congr fun S _ => ?_)
    rw [hf S (p + q) (Nat.le_add_right p q), shiftedSet_insert_add]

end WFoamB
