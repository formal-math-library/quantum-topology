import Canon.Lemmas.WKnot.CycleSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Sums over permutations with variables of square zero

Generating functions `∑ V, (∏ i ∈ V, y i) * g V` over the subsets of a finite set, for
elements `y i` of square zero of a commutative ring: their products, the logarithmic
derivative of the generating function of the sums over permutations, and the determinant
`det (1 - B * diagonal y)` as such a generating function.

## Main results

* `WKnot.card_smul_partSum`: the number of points times the sum over the partitions.
* `WKnot.sum_prod_mul_sum_prod`: the product of two generating functions.
* `WKnot.sum_card_smul_prod_mul_cycleSum`: the logarithmic derivative of the generating
  function of the sums over permutations.
* `WKnot.det_one_sub_mul_diagonal`: the determinant `det (1 - B * diagonal y)` is the
  generating function of the sums over permutations with the weight `-1` for every cycle.

The determinant is computed by switching on the variables one at a time: the generating
function `G` of the path sums satisfies `(1 - B * diagonal y) * G = B`
(`WKnot.sum_prod_mul_pathSum_eq`), so that switching on `y u` multiplies the matrix by a
matrix that differs from `1` in the column of `u` only, of determinant `1 - y u * G u u`
(`WKnot.det_one_sub_mul_diagonal_insert`); the generating function of the sums over
permutations is multiplied by the same factor (`WKnot.sum_prod_mul_cycleSum_insert`).
-/

namespace WKnot

open Finset

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- The number of points times the sum over the partitions: every partition is counted once
for each of its points, that is once for each block with the multiplicity of its size. -/
theorem card_smul_partSum (w : Finset α → R) (U : Finset α) :
    U.card • partSum w U = ∑ S ∈ U.powerset, S.card • (w S * partSum w (U \ S)) := by
  have h1 : U.card • partSum w U = ∑ u ∈ U, ∑ S ∈ (U.erase u).powerset,
      w (insert u S) * partSum w (U \ insert u S) := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu => partSum_eq_sum w hu
  rw [h1, ← sum_powerset_sum_mem U (fun S _ => w S * partSum w (U \ S))]
  exact Finset.sum_congr rfl fun S _ => by rw [Finset.sum_const]

/-- Multiplying the rows of an array by factors multiplies a path sum by the factors of the
starting point and of the points in between. -/
theorem pathSum_mul_left (r : α → R) (B : α → α → R) (V : Finset α) (u v : α) :
    pathSum (fun i j => r i * B i j) V u v = r u * (∏ i ∈ V, r i) * pathSum B V u v := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · simp [pathSum_empty]
    · rw [pathSum_of_nonempty _ hV, pathSum_of_nonempty _ hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [ih _ (erase_ssubset hw), ← Finset.mul_prod_erase V r hw]
      ring

/-- Multiplying the rows of an array by factors multiplies a cycle sum by their product. -/
theorem cycSum_mul_left (r : α → R) (B : α → α → R) (S : Finset α) :
    cycSum (fun i j => r i * B i j) S = (∏ i ∈ S, r i) * cycSum B S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · simp [cycSum_empty]
  · rw [cycSum_eq_pathSum _ hm, cycSum_eq_pathSum _ hm, pathSum_mul_left,
      Finset.mul_prod_erase S r hm]

/-- A product of variables of square zero over two sets that meet vanishes. -/
theorem prod_mul_prod_eq_zero_of_not_disjoint {y : α → R} (hy : ∀ i, y i * y i = 0)
    {S V : Finset α} (h : ¬ Disjoint S V) : (∏ i ∈ S, y i) * (∏ i ∈ V, y i) = 0 := by
  obtain ⟨i, hiS, hiV⟩ := Finset.not_disjoint_iff.1 h
  rw [← Finset.mul_prod_erase S y hiS, ← Finset.mul_prod_erase V y hiV,
    mul_mul_mul_comm, hy, zero_mul]

/-- Exchange of a sum over the subsets of the subsets with a sum over the pairs of disjoint
subsets. -/
theorem sum_powerset_sum_powerset_union (U : Finset α) (F : Finset α → Finset α → R) :
    ∑ W ∈ U.powerset, ∑ S ∈ W.powerset, F W S =
      ∑ S ∈ U.powerset, ∑ V ∈ (U \ S).powerset, F (S ∪ V) S := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨W, S⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨S, V⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨W, S⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨S, V⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have hd : Disjoint S V := (disjoint_sdiff.mono_right h.2)
    simp [union_sdiff_cancel_left hd]
  · rintro ⟨W, S⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_of_subset h.2]

/-- The product of two generating functions in variables of square zero. -/
theorem sum_prod_mul_sum_prod {y : α → R} (hy : ∀ i, y i * y i = 0) (U : Finset α)
    (f g : Finset α → R) :
    (∑ S ∈ U.powerset, (∏ i ∈ S, y i) * f S) * (∑ V ∈ U.powerset, (∏ i ∈ V, y i) * g V) =
      ∑ W ∈ U.powerset, (∏ i ∈ W, y i) * ∑ S ∈ W.powerset, f S * g (W \ S) := by
  have key : ∀ S ∈ U.powerset,
      ((∏ i ∈ S, y i) * f S) * (∑ V ∈ U.powerset, (∏ i ∈ V, y i) * g V) =
        ∑ V ∈ (U \ S).powerset, (∏ i ∈ S ∪ V, y i) * (f S * g ((S ∪ V) \ S)) := by
    intro S hS
    have hfil : (U \ S).powerset = U.powerset.filter (Disjoint S) := by
      ext V
      simp only [mem_powerset, mem_filter, subset_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
    rw [Finset.mul_sum, hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ => ?_
    split_ifs with hd
    · rw [Finset.prod_union hd, union_sdiff_cancel_left hd]
      ring
    · rw [mul_mul_mul_comm, prod_mul_prod_eq_zero_of_not_disjoint hy hd, zero_mul]
  rw [Finset.sum_mul, Finset.sum_congr rfl key]
  simp_rw [Finset.mul_sum]
  exact (sum_powerset_sum_powerset_union U
    (fun W S => (∏ i ∈ W, y i) * (f S * g (W \ S)))).symm

/-- The logarithmic derivative of the generating function of the sums over permutations is
the generating function of the cycle sums. -/
theorem sum_card_smul_prod_mul_cycleSum {y : α → R} (hy : ∀ i, y i * y i = 0) (x : ℕ → R)
    (B : α → α → R) (U : Finset α) :
    ∑ V ∈ U.powerset, V.card • ((∏ i ∈ V, y i) * cycleSum x B V) =
      (∑ S ∈ U.powerset, S.card • ((∏ i ∈ S, y i) * (x S.card * cycSum B S))) *
        ∑ V ∈ U.powerset, (∏ i ∈ V, y i) * cycleSum x B V := by
  have h1 : ∀ V ∈ U.powerset, V.card • ((∏ i ∈ V, y i) * cycleSum x B V) =
      (∏ i ∈ V, y i) * ∑ S ∈ V.powerset,
        (S.card • (x S.card * cycSum B S)) * cycleSum x B (V \ S) := by
    intro V _
    rw [← mul_smul_comm]
    congr 1
    unfold cycleSum
    rw [card_smul_partSum]
    exact Finset.sum_congr rfl fun S _ => (smul_mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl h1, ← sum_prod_mul_sum_prod hy U
    (fun S => S.card • (x S.card * cycSum B S)) (cycleSum x B)]
  congr 1
  exact Finset.sum_congr rfl fun S _ => mul_smul_comm _ _ _

/-- The generating function of the path sums in variables of square zero satisfies the
equation of a resolvent: a path is a single step or a first step followed by a path. -/
theorem sum_prod_mul_pathSum_eq {y : α → R} (hy : ∀ i, y i * y i = 0) (B : α → α → R)
    (T : Finset α) (a b : α) :
    ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum B S a b =
      B a b + ∑ w ∈ T, B a w * (y w * ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum B S w b) := by
  have h1 : ∀ w ∈ T, B a w * (y w * ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum B S w b) =
      ∑ S ∈ (T.erase w).powerset,
        B a w * ((∏ i ∈ insert w S, y i) * pathSum B ((insert w S).erase w) w b) := by
    intro w hw
    have hw' : w ∉ T.erase w := notMem_erase w T
    conv_lhs => rw [← insert_erase hw, Finset.sum_powerset_insert hw']
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hz : ∑ S ∈ (T.erase w).powerset,
        B a w * (y w * ((∏ i ∈ insert w S, y i) * pathSum B (insert w S) w b)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hwS : w ∉ S := fun h => hw' (mem_powerset.1 hS h)
      rw [Finset.prod_insert hwS, ← mul_assoc (y w), ← mul_assoc (y w), hy]
      ring
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hwS : w ∉ S := fun h => hw' (mem_powerset.1 hS h)
    rw [Finset.prod_insert hwS, erase_insert hwS]
    ring
  rw [Finset.sum_congr rfl h1, ← sum_powerset_sum_mem T
    (fun S w => B a w * ((∏ i ∈ S, y i) * pathSum B (S.erase w) w b))]
  have h2 : ∀ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum B S a b =
      (if S = ∅ then B a b else 0) +
        ∑ w ∈ S, B a w * ((∏ i ∈ S, y i) * pathSum B (S.erase w) w b) := by
    intro S _
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [pathSum_empty]
    · rw [if_neg hS.ne_empty, zero_add, pathSum_of_nonempty B hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' T.powerset ∅,
    if_pos (empty_mem_powerset T)]

/-- The generating function of the sums over permutations with weight `-1` for every cycle,
when a point `u` is added: the cycle through `u` is split off. -/
theorem sum_prod_mul_cycleSum_insert {y : α → R} (hy : ∀ i, y i * y i = 0) (B : α → α → R)
    {T : Finset α} {u : α} (hu : u ∉ T) :
    ∑ V ∈ (insert u T).powerset, (∏ i ∈ V, y i) * cycleSum (fun _ => -1) B V =
      (∑ V ∈ T.powerset, (∏ i ∈ V, y i) * cycleSum (fun _ => -1) B V) *
        (1 - y u * ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum B S u u) := by
  have h1 : ∀ V ∈ T.powerset, (∏ i ∈ insert u V, y i) * cycleSum (fun _ => -1) B (insert u V) =
      -(y u * ((∏ i ∈ V, y i) *
        ∑ S ∈ V.powerset, pathSum B S u u * cycleSum (fun _ => -1) B (V \ S))) := by
    intro V hV
    have huV : u ∉ V := fun h => hu (mem_powerset.1 hV h)
    rw [Finset.prod_insert huV, cycleSum_eq_sum _ _ (mem_insert_self u V), erase_insert huV,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [insert_sdiff_of_mem _ (mem_insert_self u S), sdiff_insert_of_notMem huV]
    ring
  rw [Finset.sum_powerset_insert hu, Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← sum_prod_mul_sum_prod hy T (fun S => pathSum B S u u)]
  ring

/-- The determinant `det (1 - B * diagonal y)` when one more variable of square zero is
switched on. -/
theorem det_one_sub_mul_diagonal_insert [Fintype α] {y : α → R} (hy : ∀ i, y i * y i = 0)
    (B : Matrix α α R) {T : Finset α} {u : α} (hu : u ∉ T) :
    (1 - B * Matrix.diagonal fun i => if i ∈ insert u T then y i else 0).det =
      (1 - B * Matrix.diagonal fun i => if i ∈ T then y i else 0).det *
        (1 - y u * ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum (fun i j => B i j) S u u) := by
  set G : Matrix α α R :=
    Matrix.of fun a b => ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * pathSum (fun i j => B i j) S a b
    with hG
  have hres : (1 - B * Matrix.diagonal fun i => if i ∈ T then y i else 0) * G = B := by
    ext a b
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∀ w, (B * Matrix.diagonal fun i => if i ∈ T then y i else 0) a w * G w b =
        if w ∈ T then B a w * (y w * G w b) else 0 := by
      intro w
      rw [Matrix.mul_diagonal]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 := sum_prod_mul_pathSum_eq hy (fun i j => B i j) T a b
    simp only [hG, Matrix.of_apply]
    rw [h2]
    ring
  have hdiag : (Matrix.diagonal fun i => if i ∈ insert u T then y i else 0) =
      (Matrix.diagonal fun i => if i ∈ T then y i else 0) + y u • Matrix.single u u (1 : R) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hau : a = u
      · subst hau
        simp [hu]
      · simp [hau, Ne.symm hau]
    · have hne : ¬(u = a ∧ u = b) := fun h => hab (h.1.symm.trans h.2)
      simp [hab, hne]
  have hfac : (1 - B * Matrix.diagonal fun i => if i ∈ insert u T then y i else 0) =
      (1 - B * Matrix.diagonal fun i => if i ∈ T then y i else 0) *
        (1 + Matrix.replicateCol Unit (fun a => -(y u * G a u)) *
          Matrix.replicateRow Unit (Pi.single u (1 : R))) := by
    have hcr : Matrix.replicateCol Unit (fun a => -(y u * G a u)) *
        Matrix.replicateRow Unit (Pi.single u (1 : R)) = -(y u • (G * Matrix.single u u 1)) := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Matrix.neg_apply, Matrix.smul_apply]
      by_cases hb : b = u
      · subst hb
        rw [Matrix.mul_single_apply_same]
        simp
      · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
        simp [hb]
    rw [hcr, hdiag, Matrix.mul_add B, Matrix.mul_add (1 - B * _), Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hres]
    abel
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp [hG, sub_eq_add_neg]

/-- For variables `y i` of square zero, the determinant `det (1 - B * diagonal y)` is the
generating function of the sums over permutations in which every cycle has the weight
`-1`. -/
theorem det_one_sub_mul_diagonal [Fintype α] {y : α → R} (hy : ∀ i, y i * y i = 0)
    (B : Matrix α α R) :
    (1 - B * Matrix.diagonal y).det =
      ∑ V ∈ (univ : Finset α).powerset,
        (∏ i ∈ V, y i) * cycleSum (fun _ => -1) (fun i j => B i j) V := by
  have key : ∀ T : Finset α, (1 - B * Matrix.diagonal fun i => if i ∈ T then y i else 0).det =
      ∑ V ∈ T.powerset, (∏ i ∈ V, y i) * cycleSum (fun _ => -1) (fun i j => B i j) V := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [cycleSum_empty]
    | insert u T hu ih =>
      rw [det_one_sub_mul_diagonal_insert hy B hu, ih, sum_prod_mul_cycleSum_insert hy _ hu]
  simpa using key univ

end WKnot
