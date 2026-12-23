/-
Homogeneous elements of the quantum group act on weight spaces; the negative part acts
faithfully on the highest weight vectors of the simple modules of large dominant weight.
-/
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.PBW.Stable

/-!
# Homogeneous elements and weight spaces

* `Uq.smul_mem_weightSpace_of_mem_gradedPart`: a homogeneous element of degree `μ` of the quantum
  group of the root lattice maps the weight space of weight `z` into that of weight `z + μ`.
* `Uq.eq_zero_of_smul_simpleVac_eq_zero`: a homogeneous element of the negative part of degree
  `-ν` that kills the highest weight vector of the simple module `L(n)` is zero, if `ν` has at
  most `n i` letters `i` for every `i`.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- A product of generators maps the weight space of weight `z` into the weight space of weight
`z` plus the sum of the degrees of the generators, in coordinates. -/
theorem Uq.prod_generator_smul_mem_weightSpace
    {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] {z : I → ℤ} {v : V}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight z))
    (l : List (I ⊕ I ⊕ (I →₀ ℤ))) :
    (l.map (Uq.generator k q (RootDatum.rootLattice C))).prod • v ∈
      weightSpace q (RootDatum.rootLattice C) V (C.weight (z + C.toWeight
        ⇑(l.map (Uq.symbolDegree (RootDatum.rootLattice C))).sum)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, one_smul, Finsupp.coe_zero,
      CartanDatum.toWeight_zero, add_zero]
    exact hv
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [mul_smul, Finsupp.coe_add, CartanDatum.toWeight_add, add_left_comm,
      CartanDatum.weight_add]
    rcases s with i | i | ν
    · have h := E_smul_mem_weightSpace ih i
      rw [LatticeDatum.rootLattice_pairing, add_comm] at h
      have hdeg : C.toWeight ⇑(Uq.symbolDegree (RootDatum.rootLattice C) (Sum.inl i)) =
          C.simpleRoot i := by
        change C.toWeight ⇑((RootDatum.rootLattice C).root i) = _
        rw [LatticeDatum.rootLattice_root, Finsupp.single_eq_pi_single, CartanDatum.toWeight_single]
      rw [hdeg]
      exact h
    · have h := F_smul_mem_weightSpace ih i
      rw [LatticeDatum.rootLattice_pairing, sub_eq_neg_add, ← CartanDatum.weight_neg] at h
      have hdeg : C.toWeight ⇑(Uq.symbolDegree (RootDatum.rootLattice C) (Sum.inr (Sum.inl i))) =
          -C.simpleRoot i := by
        change C.toWeight ⇑(-(RootDatum.rootLattice C).root i) = _
        rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, LatticeDatum.rootLattice_root,
          Finsupp.single_eq_pi_single, CartanDatum.toWeight_single]
      rw [hdeg]
      exact h
    · have h := K_smul_mem_weightSpace ih ν
      have hdeg : C.toWeight ⇑(Uq.symbolDegree (RootDatum.rootLattice C) (Sum.inr (Sum.inr ν))) =
          0 := by
        change C.toWeight ⇑(0 : I →₀ ℤ) = _
        rw [Finsupp.coe_zero, CartanDatum.toWeight_zero]
      rw [hdeg, CartanDatum.weight_zero, zero_add]
      exact h

/-- A homogeneous element of degree `μ` of the quantum group of the root lattice maps the weight
space of weight `z` into the weight space of weight `z + μ`, in coordinates. -/
theorem Uq.smul_mem_weightSpace_of_mem_gradedPart
    {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
    {μ : I →₀ ℤ} {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ) {z : I → ℤ} {v : V}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight z)) :
    u • v ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight (z + C.toWeight ⇑μ)) := by
  unfold Uq.gradedPart at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    exact Uq.prod_generator_smul_mem_weightSpace hv l
  | zero =>
    rw [zero_smul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_assoc]
    exact Submodule.smul_mem _ c hx

/-- In the simple module `L(n)` of a dominant highest weight with coordinates `n i`, let `ν` be
a weight with at most `n i` letters `i`, for every `i`.  An element of the negative part of the
quantum group that is homogeneous of degree `-ν` and kills the highest weight vector is zero. -/
theorem Uq.eq_zero_of_smul_simpleVac_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (n : I → ℕ) {ν : Multiset I}
    (hν : ∀ i, ν.count i ≤ n i) {X : Uq k q (RootDatum.rootLattice C)}
    (hX : X ∈ Uq.negPart k q (RootDatum.rootLattice C))
    (hXν : X ∈ Uq.gradedPart k q (RootDatum.rootLattice C)
      (-(ν.map (RootDatum.rootLattice C).root).sum))
    (h : X • simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ)) = 0) :
    X = 0 := by
  -- `X` is the value at the `F i` of a combination of words of weight `ν`
  have hmem : X ∈ (Words.wt k ν).map
      (Words.eval (Uq.F k q (RootDatum.rootLattice C))) := by
    refine (Submodule.span_le.mpr ?_) (Uq.mem_span_prod_F_of_mem_gradedPart hX hXν)
    rintro _ ⟨l, hl, rfl⟩
    have hlν : (l : Multiset I) = ν := by
      refine Uq.sum_map_root_injective (C := C) ?_
      change ((l : Multiset I).map (RootDatum.rootLattice C).root).sum = _
      rw [Multiset.map_coe, Multiset.sum_coe]
      exact hl
    refine ⟨Finsupp.single l 1, ?_, ?_⟩
    · rw [← hlν]
      exact Words.single_mem_wt l 1
    · rw [Words.eval_single, one_smul]
  obtain ⟨z, hz, rfl⟩ := hmem
  have hz' := Words.mem_serreSub_of_evalVec_simpleVac_eq_zero hC hq n hz hν
    (by rw [Uq.evalVec_apply]; exact h)
  exact (Words.eval_F_eq_zero_iff q (RootDatum.rootLattice C) z).mpr hz'

end QuantumGroup
