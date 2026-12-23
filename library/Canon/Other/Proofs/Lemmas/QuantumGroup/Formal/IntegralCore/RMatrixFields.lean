import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedConjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RMatrixExpansions
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualStable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedForm

/-!
# The factors of the crossings on the even monomials

An element of the integral form of weight `β` moves by the adjoint action the parts of weight `γ` of
both lattices of the even monomials to those of weight `β + γ`. The quasi-R-matrix and its inverse
are sums of tensors of such an element with one of the opposite weight in the lattices, divisible
there by `(q; q)` of an index tending to infinity: for `Θ⁻¹` the second factor, and for `Θ` the
first, up to a `K` of its weight. A sum of two weights determines their exponent vectors up to
finitely many.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 5.18 and Lemmas 7.7–7.8.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.rootExtend_adjoint_mem_weightSpan`,
  `rootExtend_adjoint_mem_weightLattice`: the adjoint action.
* `Canon.FormalQuantumGroup.IsStandardData.exists_quasiRMatrix_inv_crossing_factors`,
  `exists_quasiRMatrix_crossing_factors`: the factors.
* `Canon.FormalQuantumGroup.IsStandardData.finite_sum_smul_wordRoot_add`: finitely many of a
  weight.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The adjoint action of an element of weight `β` adds `β` to the weights. -/
theorem IsRootWeight.rootExtend_adjoint (h : IsStandardData D d w) {β γ : I →₀ ℤ}
    {a : FormalQuantumGroup D.a d} {x : RootPower D.a d 1}
    (ha : IsRootWeight D d β (rootLeg D.a d 0 a)) (hx : IsRootWeight D d γ x) :
    IsRootWeight D d (β + γ) (rootExtend (h.adjoint a) x) := by
  rw [← sandwichLeg_rootComul_rootLeg]
  exact ha.adjoint hx h

namespace IsStandardData

variable (h : IsStandardData D d w)

omit [DecidableEq I] in
include h in
/-- The pairs of exponent vectors of a given total weight are finitely many. -/
theorem finite_sum_smul_wordRoot_add (g : I →₀ ℤ) :
    {x : (Fin w.length → ℕ) × (Fin w.length → ℕ) |
      ∑ r, x.1 r • D.wordRoot w r + ∑ r, x.2 r • D.wordRoot w r = g}.Finite := by
  classical
  have hnn := h.isLongestWord.1.wordRoot_nonneg h.isFiniteType
  have key : ∀ (n : Fin w.length → ℕ) (r : Fin w.length),
      (n r : ℤ) ≤ ∑ i, (∑ s, n s • D.wordRoot w s) i := fun n r ↦ by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (CartanDatum.wordRoot_ne_zero (D := D) w r)
    have hi' : 1 ≤ D.wordRoot w r i := lt_of_le_of_ne (hnn r i) (Ne.symm hi)
    have h0 : ∀ s j, 0 ≤ (n s : ℤ) * D.wordRoot w s j := fun s j ↦
      mul_nonneg (Nat.cast_nonneg _) (hnn s j)
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul]
    calc (n r : ℤ) ≤ (n r : ℤ) * D.wordRoot w r i :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hi'
      _ ≤ ∑ s, (n s : ℤ) * D.wordRoot w s i :=
          Finset.single_le_sum (fun s _ ↦ h0 s i) (Finset.mem_univ r)
      _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ s, (n s : ℤ) * D.wordRoot w s j)
          (fun j _ ↦ Finset.sum_nonneg fun s _ ↦ h0 s j) (Finset.mem_univ i)
  have hpos : ∀ n : Fin w.length → ℕ, 0 ≤ ∑ i, (∑ s, n s • D.wordRoot w s) i := fun n ↦ by
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hnn s i)
  set B := (∑ i, g i).toNat + 1
  refine ((Set.Finite.pi fun _ ↦ Set.finite_Iio B).prod
    (Set.Finite.pi fun _ ↦ Set.finite_Iio B)).subset
      fun x hx ↦ ⟨fun r _ ↦ ?_, fun r _ ↦ ?_⟩ <;>
  · have e : ∑ i, (∑ s, x.1 s • D.wordRoot w s) i + ∑ i, (∑ s, x.2 s • D.wordRoot w s) i =
        ∑ i, g i := by
      rw [← Finset.sum_add_distrib, ← (show _ = g from hx)]
      rfl
    have := key x.1 r
    have := key x.2 r
    have := hpos x.1
    have := hpos x.2
    simp only [Set.mem_Iio, B]
    omega

/-- The adjoint action of the integral form moves the parts of the integral lattice of the even
monomials by the weight. -/
theorem rootExtend_adjoint_mem_weightSpan {a : FormalQuantumGroup D.a d} {β γ : I →₀ ℤ}
    (ha : a ∈ integralForm D.a d) (hw : IsRootWeight D d β (rootLeg D.a d 0 a))
    {x : RootPower D.a d 1} (hx : x ∈ weightSpan (evenMonomial D d w) (pbwWeight D) γ) :
    rootExtend (h.adjoint a) x ∈ weightSpan (evenMonomial D d w) (pbwWeight D) (β + γ) := by
  refine map_mem_parameterSpan (rootExtend (h.adjoint a)) (fun ⟨J, hJ⟩ ↦ ?_) hx
  subst hJ
  refine mem_weightSpan_of_isRootWeight h.isFiniteType (linearIndependent_rootLeg_evenMonomial h)
    (isRootWeight_evenMonomial h) ?_ (hw.rootExtend_adjoint h (isRootWeight_evenMonomial h J))
  rw [rootExtend_rootLeg]
  exact rootLeg_mem_parameterSpan
    (h.adjoint_mem_integralSpan_evenMonomial ha (Submodule.subset_span ⟨J, rfl⟩))

/-- The adjoint action of the integral form moves the parts of the lattice of the even monomials
by the weight. -/
theorem rootExtend_adjoint_mem_weightLattice {a : FormalQuantumGroup D.a d} {β γ : I →₀ ℤ}
    (ha : a ∈ integralForm D.a d) (hw : IsRootWeight D d β (rootLeg D.a d 0 a))
    {x : RootPower D.a d 1}
    (hx : x ∈ weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) γ) :
    rootExtend (h.adjoint a) x ∈
      weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) (β + γ) := by
  refine (Submodule.span_le (p := (weightLattice (evenMonomial D d w) (pbwWeight D)
    (pbwScaleRoot D) (β + γ)).comap
      ((rootExtend (h.adjoint a)).restrictScalars rootCyclotomicRing))).2 ?_ hx
  rintro _ ⟨⟨J, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars, map_smul,
    rootExtend_rootLeg]
  refine mem_weightLattice_of_isRootWeight h.isFiniteType
    (linearIndependent_rootLeg_evenMonomial h) (isRootWeight_evenMonomial h) ?_ ?_
  · refine smul_rootLeg_mem_legLattice (linearIndependent_rootLeg_evenMonomial h)
      (pbwScaleRoot_sq D J)
      (h.adjoint_mem_integralSpan_evenMonomial ha (Submodule.subset_span ⟨J, rfl⟩)) ?_
    rw [← map_smul]
    exact h.adjoint_mem_evenDualLattice ha (scale_smul_evenMonomial_mem J)
  · rw [← rootExtend_rootLeg]
    exact (hw.rootExtend_adjoint h (isRootWeight_evenMonomial h J)).smul _

include h in
/-- The factors of `Θ⁻¹` at the exponent vectors `n` of weight `μ`: `A n` in the integral form of
weight `-μ` and `b n` of weight `μ` in the lattices, divisible by `(q; q)` of the index of `n`. -/
theorem exists_quasiRMatrix_inv_crossing_factors :
    ∃ A b : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, A n ∈ integralForm D.a d ∧
        IsRootWeight D d (-∑ r, n r • D.wordRoot w r) (rootLeg D.a d (0 : Fin 1) (A n)) ∧
        rootLeg D.a d (0 : Fin 1) (b n) ∈
          weightSpan (evenMonomial D d w) (pbwWeight D) (∑ r, n r • D.wordRoot w r) ∧
        ∃ y ∈ weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
            (∑ r, n r • D.wordRoot w r),
          rootLeg D.a d (0 : Fin 1) (b n) = rootPochhammer ℂ (termIndex D w n) • y) ∧
      IsAdicNull (PowerSeries.X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (A n) * rootLeg D.a d 1 (b n)) ∧
      HasAdicSum (PowerSeries.X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (A n) * rootLeg D.a d 1 (b n))
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
          (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))) := by
  obtain ⟨u, c, huc, hnull, hsum⟩ := h.exists_quasiRMatrix_inv_integral_expansion
  exact ⟨u, c, fun n ↦ ⟨h.mem_integralForm_of_mem_mixedLattice (huc n).1, (huc n).2.1,
    mem_weightSpan_of_isRootWeight h.isFiniteType (linearIndependent_rootLeg_evenMonomial h)
      (isRootWeight_evenMonomial h)
      (rootLeg_mem_parameterSpan (mem_integralSpan_of_mem_positiveHalfPart (huc n).2.2))
      (isRootWeight_of_mem_positiveHalfPart h (huc n).2.2),
    exists_rootLeg_eq_rootPochhammer_smul h n (huc n).2.2⟩, hnull, hsum⟩

include h in
/-- The factors of `Θ` at the exponent vectors `n` of weight `μ`: `B n` in the integral form of
weight `μ` and, times `K (-μ)`, `a n` of weight `-μ` in the lattices, divisible by `(q; q)` of the
index of `n`. -/
theorem exists_quasiRMatrix_crossing_factors :
    ∃ a B : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, B n ∈ integralForm D.a d ∧
        IsRootWeight D d (∑ r, n r • D.wordRoot w r) (rootLeg D.a d (0 : Fin 1) (B n)) ∧
        rootLeg D.a d (0 : Fin 1) (a n) ∈
          weightSpan (evenMonomial D d w) (pbwWeight D) (-∑ r, n r • D.wordRoot w r) ∧
        ∃ y ∈ weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
            (-∑ r, n r • D.wordRoot w r),
          rootLeg D.a d (0 : Fin 1) (a n) = rootPochhammer ℂ (termIndex D w n) • y) ∧
      IsAdicNull (PowerSeries.X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (a n * K D.a d (-∑ r, n r • D.wordRoot w r)) *
          rootLeg D.a d 1 (B n)) ∧
      HasAdicSum (PowerSeries.X : PowerSeries ℂ)
        (fun n ↦ rootLeg D.a d (0 : Fin 2) (a n * K D.a d (-∑ r, n r • D.wordRoot w r)) *
          rootLeg D.a d 1 (B n))
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))) := by
  obtain ⟨z, hnull, hsum⟩ := h.exists_quasiRMatrix_integral_expansion
  refine ⟨fun n ↦ formalParameterHom (z n * halfScale D n) • pbwMonomial D d w n 0 0,
    fun n ↦ pbwMonomial D d w 0 0 n, fun n ↦ ?_, hnull, hsum⟩
  set J : PBWIndex w := (n, 0, 0)
  have hJ : evenMonomial D d w J = pbwMonomial D d w n 0 0 := evenMonomial_cartan_zero D d w n 0
  have hwJ : pbwWeight D J = -∑ r, n r • D.wordRoot w r := by simp [J, pbwWeight]
  have hs : pbwScale D J = halfScale D n := by simp [J, pbwScale, halfScale, qPochhammer]
  have hB : IsRootWeight D d (∑ r, n r • D.wordRoot w r)
      (rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w 0 0 n)) := by
    have := isRootWeight_evenMonomial h ((0, 0, n) : PBWIndex w)
    rw [evenMonomial_cartan_zero] at this
    simpa [pbwWeight] using this
  have ha : rootLeg D.a d (0 : Fin 1) (formalParameterHom (z n * halfScale D n) •
      pbwMonomial D d w n 0 0) = parameterHom (z n) •
        rootLeg D.a d (0 : Fin 1) (formalParameterHom (pbwScale D J) • evenMonomial D d w J) := by
    rw [hs, hJ, map_mul, mul_smul, rootLeg_smul]
    rfl
  refine ⟨pbwMonomial_zero_mem_integralForm h.isFiniteType h.coe_scaling 0 n, hB, ?_, ?_⟩
  · rw [ha, rootLeg_smul, ← hwJ]
    refine (parameterSpan _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range) ?_
    exact (parameterSpan _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range)
      (Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩)
  · obtain ⟨c, hc, ec⟩ := exists_prod_qFactorialRoot_eq h (n := n) (l := n) rfl
    have h1 : ∀ e, qFactorialRoot e 0 = 1 := fun e ↦ Finset.prod_range_zero _
    obtain ⟨y, hy, ey⟩ := exists_rootLeg_scale_smul_evenMonomial_eq (D := D) (d := d) (J := J)
      ⟨c, hc, by simpa [J, pbwScaleRoot, h1] using ec⟩
    refine ⟨parameterHom (z n) • y, ?_, ?_⟩
    · rw [← hwJ]
      exact Submodule.smul_mem _ (⟨_, parameterHom_mem _⟩ : ↥rootCyclotomicRing) hy
    · rw [ha, ey, smul_comm]

end IsStandardData

end Canon.FormalQuantumGroup

end
