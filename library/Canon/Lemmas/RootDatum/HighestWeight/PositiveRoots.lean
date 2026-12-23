import Canon.LinearAlgebra.RootSystem.Parity
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.GroupTheory.Perm.Sign

/-!
# Positive roots of a reduced root datum

Facts about a base of a reduced root datum that the theory of highest weights uses: a simple
reflection permutes the other positive roots, so the sum `2ρ` of the positive roots has value
`2` on every simple coroot, and some product of simple reflections makes all positive roots
negative.

## Main results

* `RootPairing.Base.coroot'_twoRho`: `⟨2ρ, αᵢ^∨⟩ = 2`.
* `RootPairing.Base.exists_list_neg_root_mem_closure`: a product of simple reflections maps
  every simple root into the negative cone.
-/

noncomputable section

open Function Finset

namespace RootPairing.Base

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  [P.IsReduced] (b : P.Base)

omit [Fintype ι] [P.IsReduced] in
/-- A root of a datum is not the negative of a simple root if it is positive. -/
theorem ne_reflectionPerm_self {i j : ι} (hj : b.IsPos j) (hi : i ∈ b.support) :
    j ≠ P.reflectionPerm i i := by
  rintro rfl
  exact (IsPos.neg_iff_not b i).1 hj (b.isPos_of_mem_support hi)

open Classical in
/-- A simple reflection permutes the positive roots other than its own root. -/
theorem reflectionPerm_mem_pos_erase {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ (univ.filter b.IsPos).erase i) :
    P.reflectionPerm i j ∈ (univ.filter b.IsPos).erase i := by
  simp only [mem_erase, mem_filter, mem_univ, true_and] at hj ⊢
  refine ⟨fun h => b.ne_reflectionPerm_self hj.2 hi ?_, hj.2.reflectionPerm hi hj.1⟩
  rw [← P.reflectionPerm_self i j, h]

open Classical in
/-- The simple reflection `sᵢ` maps `2ρ` to `2ρ - 2αᵢ`. -/
theorem reflection_twoRho {i : ι} (hi : i ∈ b.support) :
    P.reflection i b.twoRho = b.twoRho - (2 : ℤ) • P.root i := by
  have hmem : i ∈ univ.filter b.IsPos := by simp [b.isPos_of_mem_support hi]
  have hsum : ∑ j ∈ (univ.filter b.IsPos).erase i, P.root (P.reflectionPerm i j) =
      ∑ j ∈ (univ.filter b.IsPos).erase i, P.root j :=
    Finset.sum_nbij' (P.reflectionPerm i) (P.reflectionPerm i)
      (fun j hj => b.reflectionPerm_mem_pos_erase hi hj)
      (fun j hj => b.reflectionPerm_mem_pos_erase hi hj)
      (fun j _ => P.reflectionPerm_self i j) (fun j _ => P.reflectionPerm_self i j)
      (fun j _ => rfl)
  simp only [twoRho]
  rw [← Finset.add_sum_erase _ _ hmem, map_add, map_sum, P.reflection_apply_self]
  simp only [← root_reflectionPerm, hsum]
  module

/-- The sum of the positive roots has value `2` on each simple coroot. -/
theorem coroot'_twoRho {i : ι} (hi : i ∈ b.support) : P.coroot' i b.twoRho = 2 := by
  have h := b.reflection_twoRho hi
  rw [reflection_apply, sub_right_inj] at h
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  exact smul_left_injective ℤ (P.ne_zero i) h

omit [P.IsReduced] in
/-- A positive root lies in the cone of the simple roots. -/
theorem root_mem_closure_of_isPos {j : ι} (hj : b.IsPos j) :
    P.root j ∈ AddSubmonoid.closure (P.root '' b.support) := by
  refine IsPos.induction_on_add (p := fun j => P.root j ∈ AddSubmonoid.closure _) hj
    (fun i hi => AddSubmonoid.subset_closure ⟨i, hi, rfl⟩) fun i j k hk hp hj' => ?_
  rw [hk]
  exact add_mem hp (AddSubmonoid.subset_closure ⟨j, hj', rfl⟩)

open Classical in
/-- Among the products of simple reflections one makes the most positive roots negative; it
makes every simple root negative, for otherwise one more reflection would do better. -/
theorem exists_list_forall_not_isPos :
    ∃ l : List b.support, ∀ i ∈ b.support,
      ¬ b.IsPos ((l.map fun j : b.support => P.reflectionPerm (j : ι)).prod i) := by
  let N : List b.support → ℕ := fun l =>
    #{j | b.IsPos j ∧ ¬ b.IsPos ((l.map fun j : b.support => P.reflectionPerm (j : ι)).prod j)}
  obtain ⟨m, ⟨l, hl⟩, hmax⟩ : ∃ m ∈ Set.range N, ∀ m' ∈ Set.range N, m' ≤ m := by
    have hfin : (Set.range N).Finite := (Set.finite_Iic (Fintype.card ι)).subset
      (by rintro _ ⟨l, rfl⟩; exact card_le_univ _)
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (Set.range N) id hfin (Set.range_nonempty N)
    exact ⟨m, hm, hmax⟩
  refine ⟨l, fun i hi hpos => ?_⟩
  have hlt : N l < N (l ++ [⟨i, hi⟩]) := by
    simp only [N, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_singleton, Equiv.Perm.mul_apply]
    refine lt_of_lt_of_le (b := #(insert i
      (({j | b.IsPos j ∧ ¬ b.IsPos ((l.map fun j : b.support => P.reflectionPerm (j : ι)).prod j)} :
        Finset ι).image (P.reflectionPerm i)))) ?_ ?_
    · rw [card_insert_of_notMem, card_image_of_injective _ (P.reflectionPerm i).injective]
      · exact Nat.lt_succ_self _
      · simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro j hj h
        refine b.ne_reflectionPerm_self hj.1 hi ?_
        rw [← P.reflectionPerm_self i j, h]
    · refine card_le_card fun j hj => ?_
      simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and] at hj ⊢
      rcases hj with rfl | ⟨j', hj', rfl⟩
      · refine ⟨b.isPos_of_mem_support hi, ?_⟩
        intro hneg
        have key : ∀ (g : List b.support) (x : ι),
            (g.map fun j : b.support => P.reflectionPerm (j : ι)).prod (P.reflectionPerm x x) =
              P.reflectionPerm ((g.map fun j : b.support => P.reflectionPerm (j : ι)).prod x)
                ((g.map fun j : b.support => P.reflectionPerm (j : ι)).prod x) := by
          intro g x
          induction g with
          | nil => simp
          | cons a g ih =>
            simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
            refine P.root.injective ?_
            simp only [root_reflectionPerm, reflection_apply_self, map_neg]
            rw [← root_reflectionPerm, reflection_apply_self, root_reflectionPerm]
        rw [key] at hneg
        exact (IsPos.neg_iff_not b _).1 hneg hpos
      · have hne : j' ≠ i := fun h => hj'.2 (h ▸ hpos)
        exact ⟨hj'.1.reflectionPerm hi hne, by rw [P.reflectionPerm_self]; exact hj'.2⟩
  exact (hmax _ ⟨_, rfl⟩).not_gt (hl ▸ hlt)

/-- Some product of simple reflections maps every simple root to minus a sum of simple roots. -/
theorem exists_list_neg_root_mem_closure :
    ∃ l : List b.support, ∀ i ∈ b.support,
      -(l.map fun j : b.support => P.reflection (j : ι)).prod (P.root i) ∈
        AddSubmonoid.closure (P.root '' b.support) := by
  obtain ⟨l, hl⟩ := b.exists_list_forall_not_isPos
  refine ⟨l, fun i hi => ?_⟩
  have key : ∀ g : List b.support, (g.map fun j : b.support => P.reflection (j : ι)).prod
      (P.root i) = P.root ((g.map fun j : b.support => P.reflectionPerm (j : ι)).prod i) := by
    intro g
    induction g with
    | nil => simp
    | cons a g ih =>
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, LinearEquiv.mul_apply, ih,
        root_reflectionPerm]
  rw [key]
  have := (IsPos.neg_iff_not b _).2 (hl i hi)
  simpa [root_reflectionPerm, reflection_apply_self] using b.root_mem_closure_of_isPos this

/-- The height of a weight measured by the sum of the positive coroots is `2` on simple roots. -/
theorem toLinearMap_root_twoRho_flip {i : ι} (hi : i ∈ b.support) :
    P.toLinearMap (P.root i) b.flip.twoRho = 2 := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have : IsAddTorsionFree Y := .of_isTorsionFree ℤ Y
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : P.flip.IsReduced := RootPairing.instFlipIsReduced P
  exact coroot'_twoRho (P := P.flip) b.flip (i := i) hi

end RootPairing.Base
