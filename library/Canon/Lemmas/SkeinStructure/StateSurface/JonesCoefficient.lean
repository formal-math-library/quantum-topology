/-
The two lowest coefficients of the Jones polynomial of an A-adequate diagram.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.SubgraphBoundary
import Canon.Lemmas.SkeinStructure.StateSurface.CircleGraph
import Canon.Lemmas.SkeinStructure.StateSurface.ParallelCrossings
import Canon.Lemmas.TuraevGenus.JonesSpan
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Sum

/-!
# The penultimate coefficient of an A-adequate diagram

For a connected `A`-adequate diagram with `v` circles in its all-`A` state and `e'` edges in its
reduced state graph, the Jones polynomial in `T = t^(1/2)` has lowest coefficient `±1`, and two
steps higher the coefficient `±(v - 1 - e')`.

* `SkeinStructure.StateGraph.exists_jones_coefficients`: these two coefficients.
* `SkeinStructure.StateGraph.connected_reducedStateGraph`: the simple graph of the reduced state
  graph is connected.
* `SkeinStructure.StateGraph.abs_coeff_jones_add_two`: `|β'| = 1 + e' - v`.
* `SkeinStructure.StateGraph.coeff_jones_add_two_eq_zero_iff`: `β' = 0` exactly for a tree.
-/

noncomputable section

open Diagram LinkPoly LaurentPolynomial

namespace SkeinStructure.StateGraph

/-- The value `-T - T⁻¹` of one circle. -/
def circleValue : ℤ[T;T⁻¹] := -T 1 - T (-1)

/-- The coefficients of a product with `-T - T⁻¹`. -/
theorem coeff_circleValue_mul (f : ℤ[T;T⁻¹]) (j : ℤ) :
    (circleValue * f).coeff j = -f.coeff (j - 1) - f.coeff (j + 1) := by
  rw [circleValue, sub_mul, neg_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
    Finsupp.sub_apply, Finsupp.neg_apply, StateSum.coeff_T_mul, StateSum.coeff_T_mul,
    sub_neg_eq_add]

/-- The bottom of `(-T - T⁻¹) ^ n`. -/
theorem coeff_circleValue_pow (n : ℕ) :
    (∀ j : ℤ, j < -n → (circleValue ^ n).coeff j = 0) ∧
      (circleValue ^ n).coeff (-n) = (-1) ^ n ∧
      (circleValue ^ n).coeff (-n + 2) = (-1) ^ n * n := by
  induction n with
  | zero =>
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rw [pow_zero, ← T_zero, T_apply, if_neg (by omega)]
    · rw [pow_zero, ← T_zero, T_apply, if_pos (by simp)]; simp
    · rw [pow_zero, ← T_zero, T_apply, if_neg (by simp)]; simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rw [pow_succ', coeff_circleValue_mul, h0 _ (by push_cast at hj; omega),
        h0 _ (by push_cast at hj; omega)]
      simp
    · rw [pow_succ', coeff_circleValue_mul, h0 _ (by push_cast; omega),
        show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring, h1, pow_succ]
      ring
    · rw [pow_succ', coeff_circleValue_mul,
        show -((n + 1 : ℕ) : ℤ) + 2 - 1 = -n by push_cast; ring,
        show -((n + 1 : ℕ) : ℤ) + 2 + 1 = -(n : ℤ) + 2 by push_cast; ring, h1, h2, pow_succ]
      push_cast
      ring

variable {D : PD}

/-- A signed count of the non-empty sets of parallel crossings. -/
theorem sum_parallel (D : PD) :
    ∑ S ∈ (Finset.univ : Finset (Finset D.Crossing)).filter (fun S => S.Nonempty ∧
        ∀ a ∈ S, ∀ b ∈ S, linkEnds D a = linkEnds D b), (-1 : ℤ) ^ S.card =
      -((Finset.univ.image (linkEnds D)).card : ℤ) := by
  set fibre := fun q => Finset.univ.filter fun c => linkEnds D c = q
  have hset : (Finset.univ : Finset (Finset D.Crossing)).filter (fun S => S.Nonempty ∧
      ∀ a ∈ S, ∀ b ∈ S, linkEnds D a = linkEnds D b) =
      (Finset.univ.image (linkEnds D)).biUnion fun q => (fibre q).powerset.erase ∅ := by
    ext S
    simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Finset.mem_powerset, Finset.subset_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩
      exact ⟨linkEnds D a, ⟨a, rfl⟩, Finset.nonempty_iff_ne_empty.1 ⟨a, ha⟩,
        fun b hb => h b hb a ha⟩
    · rintro ⟨q, -, hne, h⟩
      exact ⟨Finset.nonempty_iff_ne_empty.2 hne, fun a ha b hb => (h ha).trans (h hb).symm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ.image (linkEnds D) : Set _)
      fun q => (fibre q).powerset.erase ∅ := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.2 fun S hp hq => ?_
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have h1 : linkEnds D a = p := (Finset.mem_filter.1 (Finset.mem_powerset.1 hp ha)).2
    have h2 : linkEnds D a = q := (Finset.mem_filter.1
      (Finset.mem_powerset.1 (Finset.mem_erase.1 hq).2 ha)).2
    exact hpq (h1.symm.trans h2)
  rw [hset, Finset.sum_biUnion hdisj, Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
  · simp
  · intro q hq
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hq
    rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _),
      Finset.sum_powerset_neg_one_pow_card_of_nonempty ⟨c, by simp [fibre, hc]⟩]
    simp

/-- The term of the state with switched set `S`, at and below the degree two above the least. -/
theorem coeff_term (hA : D.IsAAdequate) (hv : ∀ s : D.State, 1 ≤ D.numCircles s)
    (S : Finset D.Crossing) (j : ℤ) (hj : j ≤ 3 - (D.numCircles fun _ => false : ℕ)) :
    (T (S.card : ℤ) * circleValue ^ (D.numCircles (stateOf D S) - 1)).coeff j =
      if S = ∅ then (circleValue ^ ((D.numCircles fun _ => false) - 1)).coeff j
      else if j = 3 - (D.numCircles fun _ => false : ℕ) ∧
          ∀ a ∈ S, ∀ b ∈ S, linkEnds D a = linkEnds D b then
        (-1) ^ ((D.numCircles fun _ => false) - 1) * (-1) ^ S.card
      else 0 := by
  rw [StateSum.coeff_T_mul]
  split_ifs with hS hP
  · subst hS
    rw [stateOf_empty, Finset.card_empty, Nat.cast_zero, sub_zero]
  · obtain ⟨hj', hP⟩ := hP
    have h1 := numCircles_add_two_of_parallel hA (Finset.nonempty_iff_ne_empty.2 hS) hP
    have h2 := hv (stateOf D S)
    have h3 := hv fun _ => false
    rw [show j - (S.card : ℤ) = -((D.numCircles (stateOf D S) - 1 : ℕ) : ℤ) by omega,
      (coeff_circleValue_pow _).2.1, ← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  · refine (coeff_circleValue_pow _).1 _ ?_
    have h2 := hv (stateOf D S)
    have h3 := hv fun _ => false
    by_cases hpar : ∀ a ∈ S, ∀ b ∈ S, linkEnds D a = linkEnds D b
    · have h1 := numCircles_add_two_of_parallel hA (Finset.nonempty_iff_ne_empty.2 hS) hpar
      have : j ≠ 3 - (D.numCircles fun _ => false : ℕ) := fun h => hP ⟨h, hpar⟩
      omega
    · push Not at hpar
      obtain ⟨a, ha, b, hb, hab⟩ := hpar
      have h1 := numCircles_add_four_le_of_not_parallel hA ha hb hab
      omega

/-- **The two lowest coefficients.** -/
theorem exists_jones_coefficients (o : D.Orientation) (hc : D.IsConnected) (hA : D.IsAAdequate) :
    ∃ ε k : ℤ, (ε = 1 ∨ ε = -1) ∧ IsLeast {j | (jones D o).coeff j ≠ 0} k ∧
      (jones D o).coeff k = ε ∧
      (jones D o).coeff (k + 2) = ε * ((D.numCircles fun _ => false : ℕ) - 1 -
        ((D.reducedStateGraph fun _ : Fin D.numCrossings => false).edgeSet.ncard : ℤ)) := by
  have hv := one_le_numCircles D hc.crossing_or_loop
  have hv0 := hv fun _ => false
  set v := D.numCircles fun _ => false with hvdef
  set e : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
    2 * (Finset.univ.filter fun c => D.sign o c = -1).card
  have hjones : jones D o = C ((-1) ^ D.numCrossings) * (T e *
      ∑ S : Finset D.Crossing, T (S.card : ℤ) * circleValue ^
        (D.numCircles (stateOf D S) - 1)) := by
    rw [jones, jonesAt, inv_unit_T, IsUnit.unit_spec, ← (stateEquiv D).sum_comp]
    simp only [stateEquiv, Equiv.coe_fn_mk, T_pow, map_pow, map_neg, map_one, circleValue, e]
    rw [mul_assoc, mul_assoc, ← mul_assoc (T _), ← T_add]
    push_cast
    congr 2
    · ring_nf
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show stateOf D (Finset.univ.filter fun c => s c = true) = s from
      (stateEquiv D).left_inv s]
    simp
  have hcoeff : ∀ j, (jones D o).coeff j = (-1) ^ D.numCrossings * ∑ S : Finset D.Crossing,
      (T (S.card : ℤ) * circleValue ^ (D.numCircles (stateOf D S) - 1)).coeff (j - e) := by
    intro j
    rw [hjones, show C ((-1 : ℤ) ^ D.numCrossings) = (T 0 : ℤ[T;T⁻¹]) * C ((-1) ^ D.numCrossings)
      by rw [T_zero, one_mul], mul_assoc, StateSum.coeff_T_mul, sub_zero,
      ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, StateSum.coeff_T_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ i : ℤ, i ≤ 3 - (v : ℤ) → ∑ S : Finset D.Crossing,
      (T (S.card : ℤ) * circleValue ^ (D.numCircles (stateOf D S) - 1)).coeff i =
        (circleValue ^ (v - 1)).coeff i + if i = 3 - (v : ℤ) then (-1) ^ (v - 1) *
          -((Finset.univ.image (linkEnds D)).card : ℤ) else 0 := by
    intro i hi
    rw [Finset.sum_congr rfl fun S _ => coeff_term hA hv S i hi,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), if_pos rfl]
    congr 1
    split_ifs with h
    · rw [← sum_parallel, Finset.mul_sum, Finset.sum_filter, ← Finset.add_sum_erase Finset.univ
        (fun S : Finset D.Crossing => if S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S,
          linkEnds D a = linkEnds D b then (-1) ^ (v - 1) * (-1 : ℤ) ^ S.card else 0)
        (Finset.mem_univ ∅), if_neg (by simp), zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne := (Finset.mem_erase.1 hS).1
      simp only [h, ← hvdef, true_and, Finset.nonempty_iff_ne_empty, ne_eq, hne,
        not_false_eq_true, if_false]
    · refine Finset.sum_eq_zero fun S hS => ?_
      rw [if_neg (Finset.mem_erase.1 hS).1, if_neg (fun h' => h h'.1)]
  obtain ⟨h0, h1, h2⟩ := coeff_circleValue_pow (v - 1)
  have hlow : (jones D o).coeff (e + 1 - v) = (-1) ^ D.numCrossings * (-1) ^ (v - 1) := by
    rw [hcoeff, hterm _ (by omega), if_neg (by omega),
      show e + 1 - (v : ℤ) - e = -((v - 1 : ℕ) : ℤ) by omega, h1, add_zero]
  refine ⟨(-1) ^ D.numCrossings * (-1) ^ (v - 1), e + 1 - v, ?_, ⟨?_, ?_⟩, hlow, ?_⟩
  · rw [← pow_add]; exact neg_one_pow_eq_or ℤ _
  · simp [hlow]
  · intro j hj
    by_contra h
    apply hj
    rw [hcoeff, hterm _ (by omega), if_neg (by omega), h0 _ (by omega)]
    simp
  · rw [hcoeff, hterm _ (by omega), if_pos (by omega),
      show e + 1 - (v : ℤ) + 2 - e = -((v - 1 : ℕ) : ℤ) + 2 by omega, h2,
      ncard_edgeSet_reducedStateGraph D, Nat.cast_sub hv0]
    push_cast
    ring

/-- **The reduced state graph of a connected diagram is connected**, as a simple graph of its
circles. -/
theorem connected_reducedStateGraph (hc : D.IsConnected) (hA : D.IsAAdequate) :
    (circleGraph D fun _ : Fin D.numCrossings => false).Connected := by
  set G := circleGraph D fun _ : Fin D.numCrossings => false
  set q := D.dartCircle fun _ : Fin D.numCrossings => false
  have hcross : ∀ d : D.Dart, G.Reachable (q (d.1, 0)) (q d) := by
    intro d
    have hadj : G.Reachable (q (d.1, 0)) (q (d.1, 2)) :=
      SimpleGraph.Adj.reachable (G := G)
        ⟨D.isAAdequate_iff_dartCircle_ne.1 hA d.1, d.1, rfl⟩
    rcases Sym2.eq_iff.1 (D.sym2_dartCircle_smooth_true d) with ⟨h, -⟩ | ⟨h, -⟩
    · exact (show q d = q (d.1, 0) from h) ▸ SimpleGraph.Reachable.refl _
    · exact (show q d = q (d.1, 2) from h) ▸ hadj
  rcases hc with ⟨h0, h1⟩ | ⟨hloop, hconn⟩
  · have : IsEmpty D.Dart := ⟨fun d => absurd d.1.isLt (by simp [h0])⟩
    refine (SimpleGraph.connected_iff G).2
      ⟨fun x y => ?_, ⟨D.loopCircle _ ⟨0, by omega⟩⟩⟩
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ x with ⟨d, -⟩ | ⟨l, rfl⟩
    · exact isEmptyElim d
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ y with ⟨d, -⟩ | ⟨l', rfl⟩
    · exact isEmptyElim d
    rw [show l = l' from Fin.ext (by omega)]
  · obtain ⟨c₀⟩ := hconn.nonempty
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨q (c₀, 0), fun x => ?_⟩
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ x with ⟨d, rfl⟩ | ⟨l, -⟩
    swap
    · exact absurd l.isLt (by omega)
    refine SimpleGraph.Reachable.trans ?_ (hcross d)
    have hstep : ∀ a b i, (D.edge (a, i)).1 = b → G.Reachable (q (a, 0)) (q (b, 0)) := by
      intro a b i hi
      refine (hcross (a, i)).trans ?_
      have h' := (hcross (D.edge (a, i))).symm
      rw [show q (D.edge (a, i)) = q (a, i) from D.dartCircle_edge _ _, hi] at h'
      exact h'
    have key : ∀ {a b} (_ : SimpleGraph.Walk (SimpleGraph.fromRel fun c c' : D.Crossing =>
        ∃ i, (D.edge (c, i)).1 = c') a b), G.Reachable (q (a, 0)) (q (b, 0)) := by
      intro a b p
      induction p with
      | nil => exact .refl _
      | cons h p ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact hstep _ _ i hi
        · exact (hstep _ _ i hi).symm
    exact (hconn.preconnected c₀ d.1).elim key

/-- **The absolute value of the penultimate coefficient** is `1 - χ(G'_A)`. -/
theorem abs_coeff_jones_add_two (o : D.Orientation) (hc : D.IsConnected) (hA : D.IsAAdequate)
    {k : ℤ} (hk : IsLeast {j | (jones D o).coeff j ≠ 0} k) :
    |(jones D o).coeff (k + 2)| =
      1 + ((D.reducedStateGraph fun _ : Fin D.numCrossings => false).edgeSet.ncard : ℤ) -
        Nat.card (D.Circle fun _ : Fin D.numCrossings => false) := by
  obtain ⟨ε, k', hε, hk', -, h2⟩ := exists_jones_coefficients o hc hA
  obtain rfl := hk.unique hk'
  have := loopless_reducedStateGraph (D.isAAdequate_iff_dartCircle_ne.1 hA)
  have h := (connected_reducedStateGraph hc hA).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, ← edgeSet_reducedStateGraph_eq] at h
  have hn : Nat.card (D.Circle fun _ : Fin D.numCrossings => false) =
      D.numCircles fun _ : D.Crossing => false := D.natCard_circle_eq_numCircles _
  rw [h2, abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul,
    abs_of_nonpos (by omega)]
  omega

/-- **The penultimate coefficient vanishes exactly for a tree.** -/
theorem coeff_jones_add_two_eq_zero_iff (o : D.Orientation) (hc : D.IsConnected)
    (hA : D.IsAAdequate) {k : ℤ} (hk : IsLeast {j | (jones D o).coeff j ≠ 0} k) :
    (jones D o).coeff (k + 2) = 0 ↔
      (circleGraph D fun _ : Fin D.numCrossings => false).IsTree := by
  have := loopless_reducedStateGraph (D.isAAdequate_iff_dartCircle_ne.1 hA)
  rw [← abs_eq_zero, abs_coeff_jones_add_two o hc hA hk,
    SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq,
    ← edgeSet_reducedStateGraph_eq]
  constructor
  · exact fun h => ⟨connected_reducedStateGraph hc hA, by omega⟩
  · intro h; omega

end SkeinStructure.StateGraph
