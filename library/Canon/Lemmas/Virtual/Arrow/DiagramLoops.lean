/-
The arrow numbers of the loops of a state of an oriented virtual diagram, from the loop sums.
-/
import Canon.Virtual.ArrowPolynomial
import Canon.Lemmas.Virtual.Arrow.CuspReduced
import Canon.Lemmas.Virtual.Arrow.CuspWeights
import Canon.Lemmas.Virtual.Arrow.CuspSide
import Canon.Lemmas.Virtual.Arrow.LoopDegree
import Canon.Lemmas.Virtual.Arrow.SmoothSplice

/-!
# Loops of a state of an oriented virtual diagram

With the weight read off from the orientation, the arrow number of a loop of a state is half the
absolute sum of the weights along it.  So the `k`-degree of the arrow polynomial is bounded by a
quarter of the loop sums, and so by the number of virtual crossings.

## Main results

* `Virtual.OrientedDiagram.stateSplice`: a state gives weighted splices.
* `Virtual.OrientedDiagram.two_mul_arrowNumber_cuspSides`: the arrow number of a loop.
* `Virtual.OrientedDiagram.loopSums_eq_arrowNumbers`: the loop sums of a state.
* `Virtual.OrientedDiagram.C_pow_numCircles_mul_stateValue`: the term of a state.
* `Virtual.OrientedDiagram.kDegree_arrowPolynomial_le`: the degree from the loop sums.
* `Virtual.OrientedDiagram.kDegree_arrowPolynomial_le_numVirtual`: at most the virtual crossings.
-/

open Diagram Finset LaurentPolynomial

namespace Virtual.OrientedDiagram

variable (X : OrientedDiagram)

/-- The pairing of a state is the smoothing at classical crossings and straight at virtual ones. -/
theorem smoothPerm_cases (s : X.State) :
    (∀ d : X.code.Dart, d.1 ∈ univ.filter (fun c => X.isVirtual c = true) →
        X.smoothPerm s d = X.code.opp d) ∧
      ∀ d : X.code.Dart, d.1 ∉ univ.filter (fun c => X.isVirtual c = true) →
        X.smoothPerm s d = X.code.smooth
          (fun c => if h : X.isVirtual c = false then s ⟨c, h⟩ else false) d := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · exact dif_neg (by simp [(mem_filter.1 hd).2])
  · have h : X.isVirtual d.1 = false := by simpa using hd
    refine (dif_pos h : X.smooth s d = _).trans ?_
    simp only [PD.smooth, dif_pos h]

/-- The smoothings of a state with their cusp weights satisfy the hypotheses of the bounds. -/
theorem stateSplice (s : X.State) :
    Arrow.StateSplice X.orientation (univ.filter fun c => X.isVirtual c = true) (X.smoothPerm s)
      (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s)) :=
  Arrow.stateSplice_smooth X.orientation _ _ _ (X.smooth_involutive s) (X.smoothPerm_cases s).1
    (X.smoothPerm_cases s).2

/-- The weight met after the arc from `z`, as a cusp word reads it: a cusp where the two darts of
the splice agree in direction, on the left where the splice turns counterclockwise. -/
theorem smoothWeight_spec (s : X.State) (e : X.code.Dart) :
    (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) e).natAbs ≤ 1 ∧
      (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) e ≠ 0 ↔
        X.orientation.out (X.smooth s e) = X.orientation.out e) ∧
      (X.orientation.out (X.smooth s e) = X.orientation.out e →
        (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) e =
            CuspWord.sideValue (!X.orientation.out e) ↔
          X.smooth s e = X.code.rot e)) := by
  obtain ⟨c, i⟩ := e
  show (if X.orientation.out (X.smooth s (c, i)) = X.orientation.out (c, i) then _ else (0 : ℤ)).natAbs
      ≤ 1 ∧ ((if X.orientation.out (X.smooth s (c, i)) = X.orientation.out (c, i) then _ else 0) ≠ 0 ↔
        _) ∧ (_ → ((if X.orientation.out (X.smooth s (c, i)) = X.orientation.out (c, i) then _ else 0)
          = _ ↔ _))
  by_cases h : X.orientation.out (X.smooth s (c, i)) = X.orientation.out (c, i)
  swap
  · simp [h]
  simp only [if_pos h]
  have hcl : X.isVirtual c = false := by
    by_contra hv
    rw [show X.smooth s (c, i) = X.code.opp (c, i) from dif_neg hv, X.orientation.out_opp] at h
    exact Bool.not_ne_self _ h
  have hsm : X.smooth s (c, i) = (c, i + 1) ∨ X.smooth s (c, i) = (c, i - 1) := by
    rw [show X.smooth s (c, i) = X.code.smooth (fun _ => s ⟨c, hcl⟩) (c, i) from dif_pos hcl,
      PD.smooth]
    split_ifs <;> simp
  obtain ⟨h1, h2⟩ := Arrow.cuspWeight_eq_of_planar_side X.code X.orientation c i
  have hrot : X.code.rot (c, i) = (c, i + 1) := rfl
  have hne : ((c, i - 1) : X.code.Dart) ≠ (c, i + 1) := fun e => by
    have key : ∀ j : ZMod 4, j - 1 ≠ j + 1 := by decide
    exact key i (congrArg Prod.snd e)
  rcases hsm with e | e
  · rw [e] at h ⊢
    rw [h1 h, hrot]
    cases ho : X.orientation.out (c, i) <;> simp_all [CuspWord.sideValue]
  · rw [e] at h ⊢
    rw [h2 h, hrot]
    cases ho : X.orientation.out (c, i) <;> simp_all [CuspWord.sideValue]

/-- **The arrow number of a loop is half the absolute sum of its weights.** -/
theorem two_mul_arrowNumber_cuspSides (s : X.State) (d : X.code.Dart) :
    2 * arrowNumber (X.cuspSides s d) =
      (∑ z ∈ Arrow.cycleSet (X.loopStep s) d,
        Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) (X.code.edge z)).natAbs := by
  let w := Arrow.smoothWeight X.code X.orientation (X.smoothPerm s)
  let φ := X.loopStep s
  let g : X.code.Dart → ℤ := fun z => w (X.code.edge z)
  let p : X.code.Dart → Bool := fun z => !X.orientation.out (X.code.edge z)
  have hflip : ∀ z, p (φ z) = if g z = 0 then p z else !p z := fun z => by
    obtain ⟨-, h2, -⟩ := X.smoothWeight_spec s (X.code.edge z)
    have hp : p (φ z) = X.orientation.out (X.smooth s (X.code.edge z)) := by
      show (!X.orientation.out (X.code.edge (X.smooth s (X.code.edge z)))) = _
      rw [X.orientation.out_edge, Bool.not_not]
    rw [hp]
    by_cases h0 : g z = 0
    · rw [if_pos h0]
      have h3 : ¬ X.orientation.out (X.smooth s (X.code.edge z)) =
          X.orientation.out (X.code.edge z) := fun h => h2.2 h h0
      show _ = !X.orientation.out (X.code.edge z)
      cases hh : X.orientation.out (X.smooth s (X.code.edge z)) <;>
        cases hk : X.orientation.out (X.code.edge z) <;> simp_all
    · rw [if_neg h0, h2.1 h0]
      exact (Bool.not_not _).symm
  have hsteps : (univ.filter fun x => φ.SameCycle d x).card = Function.minimalPeriod φ d := by
    show (Arrow.cycleSet φ d).card = _
    rw [Arrow.cycleSet_eq_image_range, card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only [← Equiv.Perm.iterate_eq_pow] at h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h
  have hword : X.cuspSides s d =
      Arrow.cuspWord g p (List.iterate φ d (Function.minimalPeriod φ d)) := by
    have hsides : X.cuspSides s d = (((List.range (univ.filter fun x => φ.SameCycle d x).card).map
        fun k => X.code.edge (φ^[k] d)).filter fun e =>
          X.orientation.out (X.smooth s e) == X.orientation.out e).map
        fun e => X.smooth s e == X.code.rot e := rfl
    rw [hsides, hsteps, ← List.range_map_iterate, Arrow.cuspWord,
      show (fun k => X.code.edge (φ^[k] d)) = X.code.edge ∘ fun k => φ^[k] d from rfl,
      ← List.map_map]
    generalize (List.range _).map _ = L
    induction L with
    | nil => rfl
    | cons z L ih =>
      obtain ⟨-, h2, h3⟩ := X.smoothWeight_spec s (X.code.edge z)
      simp only [List.map_cons, List.filter_cons]
      by_cases hh : X.orientation.out (X.smooth s (X.code.edge z)) =
          X.orientation.out (X.code.edge z)
      · have hg : g z ≠ 0 := h2.2 hh
        simp only [hh, beq_self_eq_true, hg, ne_eq, not_false_eq_true, decide_true, if_true,
          List.map_cons, ih, List.cons.injEq, and_true]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact (h3 hh).symm
      · have hg : g z = 0 := by
          by_contra hg
          exact hh (h2.1 hg)
        simp only [beq_eq_false_iff_ne.2 hh, hg, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, if_false, ih]
  obtain ⟨hl, hr⟩ := reduceCusps_spec (X.cuspSides s d)
  rw [hword] at hl hr
  obtain ⟨h1, h2⟩ := Arrow.length_reduced_cuspWord hflip
    (fun z => (X.smoothWeight_spec s (X.code.edge z)).1) d hl hr
  rw [hword, arrowNumber, Nat.two_mul_div_two_of_even h2]
  exact h1

/-- **The loop sums of a state.**  They are twice the arrow numbers of the loops, taken once for
each of the two directions. -/
theorem loopSums_eq_arrowNumbers (s : X.State) :
    Arrow.loopSums X.code.edgePerm (X.smoothPerm s)
        (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s)) =
      (X.loopBases s).val.map (fun d => 2 * arrowNumber (X.cuspSides s d)) +
        (X.loopBases s).val.map fun d => 2 * arrowNumber (X.cuspSides s d) := by
  let δ := X.smoothPerm s
  let α := X.code.edgePerm
  let w := Arrow.smoothWeight X.code X.orientation δ
  have hspl := X.stateSplice s
  let v : Finset X.code.Dart → ℕ := fun S => (∑ z ∈ S, w (α z)).natAbs
  have hbase : ∀ d ∈ X.loopBases s, ∀ d' ∈ X.loopBases s, X.OnSameLoop s d d' → d = d' := by
    intro d hd d' hd' h
    have h' : X.OnSameLoop s d' d := by
      rcases h with h | h
      · exact Or.inl h.symm
      · refine Or.inr ?_
        have h3 : (δ * α).SameCycle (α d) (α (α d')) :=
          (Arrow.sameCycle_apply_iff X.code.edge_edge hspl.1 d (α d')).2 h
        rw [show α (α d') = d' from X.code.edge_edge d'] at h3
        exact h3.symm
    have h1 := (mem_filter.1 hd).2 d' h
    have h2 := (mem_filter.1 hd').2 d h'
    obtain ⟨c, i⟩ := d
    obtain ⟨c', i'⟩ := d'
    have hi : i.val < 4 := ZMod.val_lt i
    have hi' : i'.val < 4 := ZMod.val_lt i'
    replace h1 : 4 * c.val + i.val ≤ 4 * c'.val + i'.val := h1
    replace h2 : 4 * c'.val + i'.val ≤ 4 * c.val + i.val := h2
    exact Prod.ext (show c = c' from Fin.ext (by omega))
      (show i = i' from ZMod.val_injective 4 (by omega))
  have hA : Set.InjOn (Arrow.cycleSet (δ * α)) (X.loopBases s) := fun d hd d' hd' h =>
    hbase d hd d' hd' (Or.inl (Arrow.mem_cycleSet.1 (h ▸ Arrow.self_mem_cycleSet _ d' :)))
  have hB : Set.InjOn (fun d => Arrow.cycleSet (δ * α) (α d)) (X.loopBases s) := by
    intro d hd d' hd' h
    have h' : Arrow.cycleSet (δ * α) (α d) = Arrow.cycleSet (δ * α) (α d') := h
    have hm : α d' ∈ Arrow.cycleSet (δ * α) (α d) := h' ▸ Arrow.self_mem_cycleSet _ (α d')
    exact hbase d hd d' hd' (Or.inl ((Arrow.sameCycle_apply_iff X.code.edge_edge hspl.1 d d').1
      (Arrow.mem_cycleSet.1 hm)))
  have hdisj : Disjoint ((X.loopBases s).image (Arrow.cycleSet (δ * α)))
      ((X.loopBases s).image fun d => Arrow.cycleSet (δ * α) (α d)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hS
    obtain ⟨d', hd', he⟩ := mem_image.1 hS'
    have hsc : (δ * α).SameCycle d (α d') :=
      Arrow.mem_cycleSet.1 (he ▸ Arrow.self_mem_cycleSet _ (α d') :)
    cases hbase d hd d' hd' (Or.inr hsc)
    exact Arrow.not_sameCycle_apply X.code.edge_edge X.code.edge_ne hspl.1 hspl.apply_ne d hsc
  have htrans : ∀ a b c, X.OnSameLoop s a b → X.OnSameLoop s b c → X.OnSameLoop s a c := by
    intro a b c hab hbc
    have hflip : ∀ x y, (δ * α).SameCycle x (α y) → (δ * α).SameCycle (α x) y := fun x y h => by
      have h3 := (Arrow.sameCycle_apply_iff X.code.edge_edge hspl.1 x (α y)).2 h
      rwa [show α (α y) = y from X.code.edge_edge y] at h3
    rcases hab with h | h <;> rcases hbc with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')
    · exact Or.inr (h.trans ((Arrow.sameCycle_apply_iff X.code.edge_edge hspl.1 b c).2 h'))
    · exact Or.inl (h.trans (hflip b c h'))
  have hcover : univ.image (Arrow.cycleSet (δ * α)) = (X.loopBases s).image (Arrow.cycleSet (δ * α)) ∪
      (X.loopBases s).image fun d => Arrow.cycleSet (δ * α) (α d) := by
    refine Finset.Subset.antisymm (fun S hS => ?_) fun S hS => ?_
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hS
      obtain ⟨d, hd, hmin⟩ := (univ.filter fun y => X.OnSameLoop s x y).exists_min_image
        (fun y => 4 * y.1.val + y.2.val) ⟨x, mem_filter.2
          ⟨mem_univ _, Or.inl (Equiv.Perm.SameCycle.refl _ _)⟩⟩
      have hxd : X.OnSameLoop s x d := (mem_filter.1 hd).2
      have hb : d ∈ X.loopBases s := mem_filter.2 ⟨mem_univ _, fun y hy =>
        hmin y (mem_filter.2 ⟨mem_univ _, htrans x d y hxd hy⟩)⟩
      rcases hxd with h | h
      · exact mem_union_left _ (mem_image.2 ⟨d, hb,
          Arrow.cycleSet_eq_of_mem (Arrow.mem_cycleSet.2 h)⟩)
      · exact mem_union_right _ (mem_image.2 ⟨d, hb,
          Arrow.cycleSet_eq_of_mem (Arrow.mem_cycleSet.2 h)⟩)
    · rcases mem_union.1 hS with h | h <;> obtain ⟨d, -, rfl⟩ := mem_image.1 h <;>
        exact mem_image_of_mem _ (mem_univ _)
  have h1 : ∀ d, 2 * arrowNumber (X.cuspSides s d) = v (Arrow.cycleSet (δ * α) d) := fun d =>
    X.two_mul_arrowNumber_cuspSides s d
  have h2 : ∀ d, v (Arrow.cycleSet (δ * α) (α d)) = v (Arrow.cycleSet (δ * α) d) := fun d => by
    show Int.natAbs _ = Int.natAbs _
    rw [Arrow.sum_cycleSet_apply X.code.edge_edge hspl.1 hspl.weight_apply, Int.natAbs_neg]
  show (univ.image (Arrow.cycleSet (δ * α))).val.map v = _
  rw [hcover, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add,
    Finset.image_val_of_injOn hA, Finset.image_val_of_injOn hB, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h2, ← h1]

/-- Four times the arrow numbers of a state total the loop sums. -/
theorem four_mul_sum_arrowNumber (s : X.State) :
    4 * ∑ d ∈ X.loopBases s, arrowNumber (X.cuspSides s d) =
      (Arrow.loopSums X.code.edgePerm (X.smoothPerm s)
        (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s))).sum := by
  rw [X.loopSums_eq_arrowNumbers s, Multiset.sum_add, ← Finset.sum_eq_multiset_sum,
    ← Finset.mul_sum]
  ring

/-- A product over loops in which every value occurs twice is the product of the values once
each. -/
theorem loopProduct_add_self {R : Type*} [CommMonoid R] (f : ℕ → R) (m : Multiset ℕ) :
    Arrow.loopProduct f (m + m) = (m.map f).prod := by
  rw [Arrow.loopProduct, Multiset.toFinset_add, Finset.union_self, Finset.prod_multiset_map_count]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Multiset.count_add, ← two_mul, Nat.mul_div_cancel_left _ Nat.two_pos]

/-- **The term of a state as a product over loops.**  With `d` for each loop, the value of a state
is `d` to the number of curves without crossings times the product over the loop sums `n` of
`d * K_(n / 2)`. -/
theorem C_pow_numCircles_mul_stateValue (s : X.State) :
    MvPolynomial.C (delta ^ X.numCircles s) * X.stateValue s =
      MvPolynomial.C delta ^ X.code.loops *
        Arrow.loopProduct (fun n => MvPolynomial.C delta * loopValue (n / 2))
          (Arrow.loopSums X.code.edgePerm (X.smoothPerm s)
            (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s))) := by
  have hm := X.loopSums_eq_arrowNumbers s
  have hcyc : numCycles (X.smoothPerm s * X.code.edgePerm) / 2 = (X.loopBases s).card := by
    rw [← Arrow.card_cycleSums _ fun z =>
      Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) (X.code.edgePerm z),
      show Arrow.cycleSums _ _ = _ from hm, Multiset.card_add, Multiset.card_map, ← Finset.card_def]
    omega
  have hcirc : X.numCircles s = (X.loopBases s).card + X.code.loops := by
    rw [← hcyc]
    rfl
  rw [hm, loopProduct_add_self, Multiset.map_map, ← Finset.prod_eq_multiset_prod, hcirc, map_pow,
    pow_add, stateValue]
  simp only [Function.comp_apply, Nat.mul_div_cancel_left _ Nat.two_pos]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- The value `K_n` of a loop has `k`-degree at most `n`. -/
theorem weightedTotalDegree_loopValue_le (n : ℕ) :
    MvPolynomial.weightedTotalDegree (fun i : ℕ+ => (i : ℕ)) (loopValue n) ≤ n := by
  have key : ∀ k : ℕ+, MvPolynomial.weightedTotalDegree (fun i : ℕ+ => (i : ℕ))
      (MvPolynomial.X k : MvPolynomial ℕ+ ℤ[T;T⁻¹]) ≤ k := fun k => by
    refine Finset.sup_le fun e he => ?_
    rw [MvPolynomial.support_X, mem_singleton] at he
    subst he
    simp [Finsupp.weight_single]
  unfold loopValue
  split_ifs with h
  · exact key ⟨n, h⟩
  · rw [← MvPolynomial.C_1, Arrow.weightedTotalDegree_C]
    exact Nat.zero_le _

/-- **The `k`-degree from the loop sums.**  If in every state the loop sums total at most `4 b`,
the `k`-degree of the arrow polynomial is at most `b`. -/
theorem kDegree_arrowPolynomial_le {b : ℕ}
    (h : ∀ s : X.State, (Arrow.loopSums X.code.edgePerm (X.smoothPerm s)
      (Arrow.smoothWeight X.code X.orientation (X.smoothPerm s))).sum ≤ 4 * b) :
    kDegree X.arrowPolynomial ≤ b := by
  unfold kDegree arrowPolynomial arrowBracket
  refine (Arrow.weightedTotalDegree_mul_le _ _ _).trans ?_
  rw [Arrow.weightedTotalDegree_C, Nat.zero_add]
  refine Arrow.weightedTotalDegree_sum_le _ _ _ fun s _ => ?_
  refine (Arrow.weightedTotalDegree_mul_le _ _ _).trans ?_
  rw [Arrow.weightedTotalDegree_C, Nat.zero_add, stateValue]
  refine (Arrow.weightedTotalDegree_prod_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => weightedTotalDegree_loopValue_le _).trans ?_
  have h1 := (X.four_mul_sum_arrowNumber s).le.trans (h s)
  omega

/-- The `k`-degree of the arrow polynomial of a diagram is at most its number of virtual
crossings. -/
theorem kDegree_arrowPolynomial_le_numVirtual : kDegree X.arrowPolynomial ≤ X.numVirtual :=
  X.kDegree_arrowPolynomial_le fun s =>
    Arrow.loopSums_sum_le X.code.isPlanar X.orientation _ _ _ (X.stateSplice s)

end Virtual.OrientedDiagram
