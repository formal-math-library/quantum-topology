import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedStability
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedConjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RMatrixFields
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormProducts

/-!
# The crossings on the completions of the even monomials

The adjoint actions of the factors of the quasi-R-matrix make the even monomials a crossing
family. The monomials of the mixed form are weight vectors and a crossing takes a pair of them to a
sum of weight elements of the square of the mixed form, so the braid generators preserve the
completion of the braided core that keeps track of the mixed form.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 7.10 and 8.7.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_isCrossingFamily`: the crossing family.
* `Canon.FormalQuantumGroup.IsStandardData.swap_conj_mem_evenMixedCompletion`,
  `conj_swap_mem_evenMixedCompletion`: the braid generators on the mixed completion.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open PowerSeries (X)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The monomials of the mixed form are weight vectors. -/
theorem isRootWeight_mixedMonomial (h : IsStandardData D d w) (J : MixedIndex w) :
    IsRootWeight D d (pbwWeight D (J.1, 0, J.2.2)) (rootLeg D.a d 0 (mixedMonomial D d w J)) := by
  have e₁ := isRootWeight_evenMonomial h (J.1, 0, 0)
  have e₂ := isRootWeight_evenMonomial h (0, 0, J.2.2)
  rw [evenMonomial_cartan_zero] at e₁ e₂
  rw [mixedMonomial, map_mul, map_mul, rootLeg_smul]
  rw [show pbwWeight D ((J.1, 0, J.2.2) : PBWIndex w) =
      pbwWeight D ((J.1, 0, 0) : PBWIndex w) + 0 + pbwWeight D ((0, 0, J.2.2) : PBWIndex w) by
    simp only [pbwWeight, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, zero_sub,
      add_zero, neg_add_eq_sub]]
  exact (e₁.mul (isRootWeight_rootLeg_K J.2.1)).mul (e₂.smul _)

/-- The transmuted tensors without tails of the monomials of the mixed form span its powers. -/
theorem mixedPower_eq_parameterSpan (n : ℕ) :
    mixedPower D d w n =
      parameterSpan (braidedBasis (mixedMonomial D d w) (0 : MixedIndex w → I →₀ ℤ) (n := n)) := by
  rw [mixedPower]
  congr 1
  funext J
  rw [braidedBasis, show ((0 : MixedIndex w → I →₀ ℤ) ∘ J) = 0 from rfl, transmutedTensor_zero]

/-- The parts of the positive half lie in the mixed lattice. -/
theorem positiveHalfPart_le_mixedLattice (μ : I →₀ ℤ) :
    positiveHalfPart D d w μ ≤ mixedLattice D d w :=
  Submodule.span_le.2 fun x hx ↦ by
    obtain ⟨n, rfl⟩ := hx
    exact positiveHalf_le_mixedLattice (Submodule.subset_span ⟨n.1, rfl⟩)

omit [Fintype I] [DecidableEq I] in
/-- A pair without tails is the product of its two placed members. -/
theorem legTensor_pair (x : Fin 2 → RootPower D.a d 1) :
    legTensor D.a d 2 x = rootPlace D.a d (singleLeg (0 : Fin 2)) (x 0) *
      rootPlace D.a d (singleLeg (1 : Fin 2)) (x 1) := by
  simp [legTensor_apply, List.ofFn_succ]

/-- A pair of elements of the mixed lattice is in the square of the mixed form. -/
theorem pair_mem_mixedPower {x y : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w)
    (hy : y ∈ mixedLattice D d w) :
    rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 x) *
      rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 y) ∈ mixedPower D d w 2 := by
  simpa [legTensor_pair] using
    legTensor_mem_mixedPower (x := ![x, y]) (Fin.forall_fin_two.2 ⟨hx, hy⟩)

variable (h : IsStandardData D d w)

include h in
/-- The quasi-R-matrix as a sum of pairs of monomials, with the scale at the second ones. -/
theorem IsStandardData.exists_quasiRMatrix_monomial_expansion :
    ∃ z : (Fin w.length → ℕ) → ℤ[T;T⁻¹], HasAdicSum (X : PowerSeries ℂ)
      (fun n ↦ rootLeg D.a d (0 : Fin 2) (formalParameterHom (z n) •
          (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r))) *
        rootLeg D.a d 1 (formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))) := by
  obtain ⟨z, -, hsum⟩ := exists_quasiRMatrix_integral_expansion (h := h)
  refine ⟨z, ?_⟩
  convert hsum using 2 with n
  rw [smul_mul_assoc, rootLeg_smul, rootLeg_smul, rootLeg_smul, smul_mul_smul_comm,
    smul_mul_assoc, map_mul formalParameterHom, map_mul (HAdic.squareParameter (k := ℂ))]

include h in
/-- The quasi-R-matrix is a sum of tensors of elements of the mixed lattice and of the parts of the
positive half: the scale of its first factors moves to the second ones. -/
theorem IsStandardData.exists_quasiRMatrix_mixed_expansion :
    ∃ u c : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, u n ∈ mixedLattice D d w ∧
        IsRootWeight D d (-∑ r, n r • D.wordRoot w r) (rootLeg D.a d (0 : Fin 1) (u n)) ∧
        c n ∈ positiveHalfPart D d w (∑ r, n r • D.wordRoot w r)) ∧
      HasAdicSum (X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (u n) * rootLeg D.a d 1 (c n))
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))) := by
  obtain ⟨z, hsum⟩ := h.exists_quasiRMatrix_monomial_expansion
  refine ⟨fun n ↦ formalParameterHom (z n) •
      (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)),
    fun n ↦ formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n,
    fun n ↦ ⟨?_, ?_, smul_pbwMonomial_mem_positiveHalfPart n⟩, ?_⟩
  · refine Submodule.smul_mem _ (⟨_, z n, rfl⟩ : ↥formalParameterHom.range) ?_
    exact h.mul_mem_mixedLattice (pbwMonomial_mem_mixedLattice n) (K_mem_mixedLattice _)
  · have e := isRootWeight_evenMonomial h ((n, 0, 0) : PBWIndex w)
    rw [evenMonomial_cartan_zero] at e
    rw [rootLeg_smul, map_mul]
    refine IsRootWeight.smul ?_ _
    simpa [pbwWeight] using e.mul (isRootWeight_rootLeg_K (-∑ r, n r • D.wordRoot w r))
  · exact hsum

include h in
/-- The crossing pushed down of a pair of mixed monomials is a sum of weight elements of the square
of the mixed form. -/
theorem IsStandardData.exists_crossingOver_mixed (M : Fin 2 → MixedIndex w) :
    ∃ t : (Fin w.length → ℕ) × (Fin w.length → ℕ) → RootPower D.a d 2,
      HasAdicSum (X : PowerSeries ℂ) t
          (crossingOver h (braidedBasis (mixedMonomial D d w) (0 : MixedIndex w → I →₀ ℤ) M)) ∧
        ∀ z, IsLegWeight D d (0 : Fin 2) (pbwWeight D ((M 1).1, 0, (M 1).2.2) +
            (∑ r, z.1 r • D.wordRoot w r + ∑ r, z.2 r • D.wordRoot w r)) (t z) ∧
          t z ∈ mixedPower D d w 2 := by
  obtain ⟨u, c, huc, -, hsum⟩ := exists_quasiRMatrix_inv_integral_expansion (h := h)
  obtain ⟨a, B, haB, hsum'⟩ := h.exists_quasiRMatrix_mixed_expansion
  have hp := h.hasAdicSum_crossingOver_pair (P := Fin w.length → ℕ)
    (μ := fun n ↦ ∑ r, n r • D.wordRoot w r) (u := u) (c := c) (a := a) (B := B)
    (γ := pbwWeight D ((M 0).1, 0, (M 0).2.2)) (δ := pbwWeight D ((M 1).1, 0, (M 1).2.2))
    (x := mixedMonomial D d w (M 0)) (y := mixedMonomial D d w (M 1)) (fun n ↦ (huc n).2.1)
    (fun n ↦ isRootWeight_of_mem_positiveHalfPart h (huc n).2.2) (fun n ↦ (haB n).2.1)
    (fun n ↦ isRootWeight_of_mem_positiveHalfPart h (haB n).2.2) hsum hsum'
    (isRootWeight_mixedMonomial h (M 0)) (isRootWeight_mixedMonomial h (M 1))
  rw [braidedBasis, show ((0 : MixedIndex w → I →₀ ℤ) ∘ M) = 0 from rfl, transmutedTensor_zero,
    legTensor_pair]
  refine ⟨_, hp.1, fun z ↦ ⟨hp.2 z, pair_mem_mixedPower
    (h.K_mul_mem_mixedLattice _ (h.mul_mem_mixedLattice (h.mul_mem_mixedLattice
      (positiveHalfPart_le_mixedLattice _ (huc z.1).2.2) (mixedMonomial_mem _))
      (positiveHalfPart_le_mixedLattice _ (haB z.2).2.2)))
    (h.mul_mem_mixedLattice (h.mul_mem_mixedLattice (h.mul_mem_mixedLattice (huc z.1).1
      (mixedMonomial_mem _)) (haB z.2).1) (K_mem_mixedLattice _))⟩⟩

include h in
/-- The crossing pushed up of a pair of mixed monomials is a sum of weight elements of the square
of the mixed form. -/
theorem IsStandardData.exists_crossingUnder_mixed (M : Fin 2 → MixedIndex w) :
    ∃ t : (Fin w.length → ℕ) × (Fin w.length → ℕ) → RootPower D.a d 2,
      HasAdicSum (X : PowerSeries ℂ) t
          (crossingUnder h (braidedBasis (mixedMonomial D d w) (0 : MixedIndex w → I →₀ ℤ) M)) ∧
        ∀ z, IsLegWeight D d (0 : Fin 2) (pbwWeight D ((M 1).1, 0, (M 1).2.2) -
            (∑ r, z.1 r • D.wordRoot w r + ∑ r, z.2 r • D.wordRoot w r)) (t z) ∧
          t z ∈ mixedPower D d w 2 := by
  obtain ⟨u, c, huc, -, hsum⟩ := exists_quasiRMatrix_inv_integral_expansion (h := h)
  obtain ⟨a, B, haB, hsum'⟩ := h.exists_quasiRMatrix_mixed_expansion
  have hp := h.hasAdicSum_crossingUnder_pair (P := Fin w.length → ℕ)
    (μ := fun n ↦ ∑ r, n r • D.wordRoot w r) (u := u) (c := c) (a := a) (B := B)
    (γ := pbwWeight D ((M 0).1, 0, (M 0).2.2)) (δ := pbwWeight D ((M 1).1, 0, (M 1).2.2))
    (x := mixedMonomial D d w (M 0)) (y := mixedMonomial D d w (M 1)) (fun n ↦ (huc n).2.1)
    (fun n ↦ (haB n).2.1) hsum hsum'
    (isRootWeight_mixedMonomial h (M 0)) (isRootWeight_mixedMonomial h (M 1))
  rw [braidedBasis, show ((0 : MixedIndex w → I →₀ ℤ) ∘ M) = 0 from rfl, transmutedTensor_zero,
    legTensor_pair]
  refine ⟨_, hp.1, fun z ↦ ⟨hp.2 z,
    pair_mem_mixedPower
      (h.mul_mem_mixedLattice (h.mul_mem_mixedLattice (haB z.1).1
        (h.mul_mem_mixedLattice (mixedMonomial_mem _) (K_mem_mixedLattice _))) (huc z.2).1)
      (h.mul_mem_mixedLattice (h.mul_mem_mixedLattice
        (positiveHalfPart_le_mixedLattice _ (haB z.1).2.2)
        (h.mul_mem_mixedLattice (K_mem_mixedLattice _) (mixedMonomial_mem _)))
        (positiveHalfPart_le_mixedLattice _ (huc z.2).2.2))⟩⟩

include h in
/-- The even monomials are a crossing family for the adjoint actions of the factors of the
quasi-R-matrix and of its inverse. -/
theorem IsStandardData.exists_isCrossingFamily :
    ∃ (L M : (Fin w.length → ℕ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1)
      (a b : (Fin w.length → ℕ) → RootPower D.a d 1),
      IsCrossingFamily h (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) (termIndex D w)
        (fun n ↦ ∑ r, n r • D.wordRoot w r) L M a b := by
  obtain ⟨A, b, hAb, -, hsum⟩ := h.exists_quasiRMatrix_inv_crossing_factors
  obtain ⟨a, B, haB, -, hsum'⟩ := h.exists_quasiRMatrix_crossing_factors
  have hwt := fun {γ} {x : RootPower D.a d 1} hx ↦
    isRootWeight_of_mem_weightSpan (γ := γ) (x := x) (isRootWeight_evenMonomial h) hx
  refine ⟨fun n ↦ rootExtend (h.adjoint (A n)), fun n ↦ rootExtend (h.adjoint (B n)),
    fun n ↦ rootLeg D.a d 0 (a n), fun n ↦ rootLeg D.a d 0 (b n), ?_⟩
  refine
    { weight := isRootWeight_evenMonomial h
      scale_mem := pbwScaleRoot_mem D
      mul_span := h.rootLeg_evenMonomial_mul_mem
      mul_lattice := h.smul_rootLeg_evenMonomial_mul_mem
      cartan_span := h.K_add_self_mem_weightSpan
      cartan_lattice := h.K_add_self_mem_weightLattice
      antipode_span := fun γ x hx ↦ rootAntipode_mul_K_mem_weightSpan h γ hx
      antipode_lattice := fun γ x hx ↦ rootAntipode_mul_K_mem_weightLattice h γ hx
      antipode_preimage := exists_rootAntipode_mul_K_eq h
      antipode_rMatrix := rootAntipodeBoth_rootRMatrix h
      commute_rMatrix := commute_rootRMatrix_K h
      finite := finite_termIndex_le
      finite_weight := h.finite_sum_smul_wordRoot_add
      first_span := fun n γ x hx ↦ by
        rw [← neg_add_eq_sub]
        exact h.rootExtend_adjoint_mem_weightSpan (hAb n).1 (hAb n).2.1 hx
      first_lattice := fun n γ x hx ↦ by
        rw [← neg_add_eq_sub]
        exact h.rootExtend_adjoint_mem_weightLattice (hAb n).1 (hAb n).2.1 hx
      first_factor_span := fun n ↦ (hAb n).2.2.1
      first_factor_lattice := fun n ↦ (hAb n).2.2.2
      second_span := fun n γ x hx ↦ by
        rw [add_comm]
        exact h.rootExtend_adjoint_mem_weightSpan (haB n).1 (haB n).2.1 hx
      second_lattice := fun n γ x hx ↦ by
        rw [add_comm]
        exact h.rootExtend_adjoint_mem_weightLattice (haB n).1 (haB n).2.1 hx
      second_factor_span := fun n ↦ (haB n).2.2.1
      second_factor_lattice := fun n ↦ (haB n).2.2.2
      hasAdicSum_first := fun γ x hx ↦ ?_
      hasAdicSum_second := fun γ x hx ↦ ?_ }
  · have := h.hasAdicSum_conj_first (P := Fin w.length → ℕ) (γ := γ)
      (μ := fun n ↦ ∑ r, n r • D.wordRoot w r) (u := A) (c := b) (x := x)
      (fun n ↦ (hAb n).2.1) hsum (hwt hx)
    simpa only [sandwichLeg_rootComul_rootLeg] using this
  · have := h.hasAdicSum_conj_second (P := Fin w.length → ℕ) (γ := γ)
      (μ := fun n ↦ ∑ r, n r • D.wordRoot w r)
      (a := fun n ↦ a n * K D.a d (-∑ r, n r • D.wordRoot w r)) (B := B) hsum' (hwt hx)
    simpa only [sandwichLeg_rootComul_rootLeg, mul_assoc, K_mul_K, neg_add_cancel, K_zero_eq_one,
      mul_one] using this

section Stability

variable {n : ℕ} {p q : Fin n}

include h in
/-- The generator pushed down preserves the completion of the braided core that keeps track of the
mixed form. -/
theorem IsStandardData.swap_conj_mem_evenMixedCompletion (hq : (q : ℕ) = p + 1)
    {x : RootPower D.a d n}
    (hx : x ∈ mixedCompletion (braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n)
      (mixedPower D d w n).toAddSubgroup) :
    rootPlace D.a d (Equiv.swap p q).toEmbedding ((legBead h p q : RootPower D.a d n) * x *
      (↑(legBead h p q)⁻¹ : RootPower D.a d n)) ∈
      mixedCompletion (braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n)
        (mixedPower D d w n).toAddSubgroup := by
  obtain ⟨L, M, a, b, hF⟩ := h.exists_isCrossingFamily
  rw [mixedPower_eq_parameterSpan] at hx ⊢
  refine hF.swap_conj_mem_mixedCompletion (linearIndependent_braidedBasis_evenMonomial h _) hq
    (κ := MixedIndex w) (m := mixedMonomial D d w)
    (Q := (Fin w.length → ℕ) × (Fin w.length → ℕ))
    (β' := fun K z ↦ pbwWeight D ((K 1).1, 0, (K 1).2.2) +
      (∑ r, z.1 r • D.wordRoot w r + ∑ r, z.2 r • D.wordRoot w r))
    (fun K g ↦ (hF.finite_weight (g - pbwWeight D ((K 1).1, 0, (K 1).2.2))).subset
      fun z hz ↦ ?_) (fun K ↦ ?_) hx
  · exact eq_sub_of_add_eq' hz
  rw [← mixedPower_eq_parameterSpan]
  exact h.exists_crossingOver_mixed K

include h in
/-- The generator pushed up preserves the completion of the braided core that keeps track of the
mixed form. -/
theorem IsStandardData.conj_swap_mem_evenMixedCompletion (hq : (q : ℕ) = p + 1)
    {x : RootPower D.a d n}
    (hx : x ∈ mixedCompletion (braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n)
      (mixedPower D d w n).toAddSubgroup) :
    (↑(legBead h p q)⁻¹ : RootPower D.a d n) * rootPlace D.a d (Equiv.swap p q).toEmbedding x *
      (legBead h p q : RootPower D.a d n) ∈
      mixedCompletion (braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n)
        (mixedPower D d w n).toAddSubgroup := by
  obtain ⟨L, M, a, b, hF⟩ := h.exists_isCrossingFamily
  rw [mixedPower_eq_parameterSpan] at hx ⊢
  refine hF.conj_swap_mem_mixedCompletion (linearIndependent_braidedBasis_evenMonomial h _) hq
    (κ := MixedIndex w) (m := mixedMonomial D d w)
    (Q := (Fin w.length → ℕ) × (Fin w.length → ℕ))
    (β' := fun K z ↦ pbwWeight D ((K 1).1, 0, (K 1).2.2) -
      (∑ r, z.1 r • D.wordRoot w r + ∑ r, z.2 r • D.wordRoot w r))
    (fun K g ↦ (hF.finite_weight (pbwWeight D ((K 1).1, 0, (K 1).2.2) - g)).subset
      fun z hz ↦ ?_)
    (fun K ↦ ?_) hx
  · exact eq_sub_iff_add_eq.2 (sub_eq_iff_eq_add'.1 hz).symm
  rw [← mixedPower_eq_parameterSpan]
  exact h.exists_crossingUnder_mixed K

end Stability

end Canon.FormalQuantumGroup

end
