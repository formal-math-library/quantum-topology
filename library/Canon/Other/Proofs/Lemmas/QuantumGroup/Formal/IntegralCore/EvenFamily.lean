import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointLeg
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenAntipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualStable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorExponential

/-!
# The even monomials as a family for the braided core

The even monomials have weights, their lattices multiply and contain the even `K`, and the antipode
times a `K` of the weight preserves each part of both lattices and is onto: its square is a power
of `v`, as `S²` is the conjugation by `K (-2ρ)`. So the braided core is closed under products. The
R-matrix commutes with `K γ ⊗ K γ`. These are the hypotheses of the braided layer that do not
concern the expansions of the R-matrix.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.12, 7.1 and 7.4.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_braidedCore_evenMonomial`: products.
* `Canon.FormalQuantumGroup.IsStandardData.K_add_self_mem_weightSpan`,
  `K_add_self_mem_weightLattice`: the even `K`.
* `Canon.FormalQuantumGroup.rootAntipode_mul_K_mem_weightSpan`,
  `rootAntipode_mul_K_mem_weightLattice`, `exists_rootAntipode_mul_K_eq`: the antipode.
* `Canon.FormalQuantumGroup.commute_rootRMatrix_K`: the R-matrix and `K γ ⊗ K γ`.
-/

noncomputable section

open scoped LaurentPolynomial TensorProduct
open LaurentPolynomial (T)
open PowerSeries (C)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The antipode of a weight vector has the same weight. -/
theorem IsRootWeight.rootAntipode (h : IsStandardData D d w)
    {γ : I →₀ ℤ} {x : RootPower D.a d 1} (hx : IsRootWeight D d γ x) :
    IsRootWeight D d γ (FormalQuantumGroup.rootAntipode h x) := fun i ↦ by
  have e := congrArg (FormalQuantumGroup.rootAntipode h) (hx i)
  rw [map_sub, rootAntipode_mul, rootAntipode_mul, rootAntipode_rootLeg,
    show (h.antipode (H D.a d i)).unop = -H D.a d i from antipodeHom_H _ _ i, map_neg,
    LinearMap.map_smul_of_tower] at e
  rw [← e]
  simp only [neg_mul, mul_neg]
  abel

/-- The R-matrix commutes with `K γ ⊗ K γ`. -/
theorem commute_rootRMatrix_K (h : IsStandardData D d w)
    (γ : I →₀ ℤ) :
    Commute (rootRMatrix h : RootPower D.a d 2)
      (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ))) := by
  set R := rMatrixSeries D d w h
  set s := cartanSymbol d γ
  have hH : ∀ l, comul d (freeH l) = C (inLeg (0 : Fin 2) (freeH l)) +
      C (inLeg (1 : Fin 2) (freeH l)) := fun l ↦ by
    rw [show comul d (freeH l) = legSeries 0 (C (freeH l)) + legSeries 1 (C (freeH l)) by
      simp [comul, freeH], legSeries_C_apply, legSeries_C_apply]
  have e : comul d s = C (inLeg (0 : Fin 2) s + inLeg (1 : Fin 2) s) := by
    simp only [s, cartanSymbol, map_sum, map_smul, hH, smul_add, smul_constant,
      Finset.sum_add_distrib, map_add]
  have key : Commute (tensorMk D.a d R) (relConst d D.a (inLeg (0 : Fin 2) s + inLeg 1 s)) := by
    have h' := tensorMk_eq_tensorMk_iff.2
      (((isStandardRMatrix_rMatrixSeries h).isUniversalRMatrix h.isFiniteType).flip_comul_mul s)
    rw [map_mul, map_mul, e] at h'
    have hf : HAdic.flip (C (inLeg (0 : Fin 2) s + inLeg 1 s) :
        PowerSeries (⨂[ℂ] _ : Fin 2, Free I ℂ)) = C (inLeg (0 : Fin 2) s + inLeg 1 s) := by
      rw [map_add, map_add, ← legSeries_C_apply, ← legSeries_C_apply, HAdic.flip,
        HAdic.mapAlgHom_placeLegs_legSeries, HAdic.mapAlgHom_placeLegs_legSeries, add_comm]
      rfl
    rw [hf] at h'
    exact h'.symm
  have hK : rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) *
      rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) =
        rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
          (expSeries (k := ℂ) (inLeg (0 : Fin 2) s + inLeg 1 s))) := by
    rw [rootPlace_rootLeg, rootPlace_rootLeg, K_eq_mk, rootLeg_mk, rootLeg_mk, legSeries,
      legSeries, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, ← map_mul, ← map_mul,
      expSeries_add_of_commute (commute_inLeg _ _)]
    rfl
  have := semiconjBy_tensorMk_expSeries key
  simp only [SemiconjBy, ← map_mul, tensorMk_eq_tensorMk_iff] at this
  rw [Commute, SemiconjBy, hK, coe_rootRMatrix, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact rootMk_squareParameter_eq this

omit [DecidableEq I] in
/-- The lattice of the scaled family lies in that of the family. -/
theorem scaledSpan_le_integralSpan (e : PBWIndex w → FormalQuantumGroup D.a d) :
    scaledSpan D d e ≤ integralSpan D d e :=
  Submodule.span_le.2 fun _ ⟨J, hJ⟩ ↦ hJ ▸
    Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range) (Submodule.subset_span ⟨J, rfl⟩)

/-- The lattice of the even `K` lies in the even dual lattice. -/
theorem IsStandardData.evenCartanLattice_le_evenDualLattice (h : IsStandardData D d w) :
    evenCartanLattice D.a d ≤ evenDualLattice D d w := fun x hx ↦ by
  have := Submodule.mul_mem_mul (Submodule.mul_mem_mul (one_mem_evenNegativeHalf (D := D)
    (d := d) (w := w)) hx) (one_mem_positiveHalf (D := D) (d := d) (w := w))
  rwa [← h.evenDualLattice_eq_mul, one_mul, mul_one] at this

/-- The even `K` lie in the part of weight zero of the integral lattice. -/
theorem IsStandardData.K_add_self_mem_weightSpan (h : IsStandardData D d w) (γ : I →₀ ℤ) :
    rootLeg D.a d 0 (K D.a d (γ + γ)) ∈ weightSpan (evenMonomial D d w) (pbwWeight D) 0 :=
  mem_weightSpan_of_isRootWeight h.isFiniteType (linearIndependent_rootLeg_evenMonomial h)
    (isRootWeight_evenMonomial h) (rootLeg_mem_parameterSpan (scaledSpan_le_integralSpan _
      (h.evenCartanLattice_le_evenDualLattice (Submodule.subset_span ⟨γ, by simp [two_nsmul]⟩))))
    (isRootWeight_rootLeg_K _)

/-- The even `K` lie in the part of weight zero of the lattice. -/
theorem IsStandardData.K_add_self_mem_weightLattice (h : IsStandardData D d w) (γ : I →₀ ℤ) :
    rootLeg D.a d 0 (K D.a d (γ + γ)) ∈
      weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) 0 := by
  have hK : K D.a d (γ + γ) ∈ evenDualLattice D d w :=
    h.evenCartanLattice_le_evenDualLattice (Submodule.subset_span ⟨γ, by simp [two_nsmul]⟩)
  refine mem_weightLattice_of_isRootWeight h.isFiniteType
    (linearIndependent_rootLeg_evenMonomial h) (isRootWeight_evenMonomial h) ?_
    (isRootWeight_rootLeg_K _)
  have := smul_rootLeg_mem_legLattice (linearIndependent_rootLeg_evenMonomial h) (a := 1) (s := 1)
    (by simp) (scaledSpan_le_integralSpan _ hK) (by rw [map_one, one_smul]; exact hK)
  rwa [one_smul] at this

/-- The products of two elements of the even dual lattice lie in it. -/
theorem IsStandardData.evenDualLattice_mul_self_le (h : IsStandardData D d w) :
    evenDualLattice D d w * evenDualLattice D d w ≤ evenDualLattice D d w :=
  Submodule.mul_le.2 fun _ hx _ hy ↦ h.mul_mem_evenDualLattice hx hy

/-- The scaled product of two monomials is in the scaled span. -/
theorem IsStandardData.smul_evenMonomial_mul_mem_scaledSpan (h : IsStandardData D d w)
    (J L : PBWIndex w) :
    formalParameterHom (pbwScale D J * pbwScale D L) •
        (evenMonomial D d w J * evenMonomial D d w L) ∈ scaledSpan D d (evenMonomial D d w) := by
  rw [map_mul, ← smul_mul_smul_comm]
  exact h.mul_mem_evenDualLattice (scale_smul_evenMonomial_mem J) (scale_smul_evenMonomial_mem L)

variable (h : IsStandardData D d w)

include h in
/-- The product of two monomials is in the integral lattice of the sum of their weights. -/
theorem IsStandardData.rootLeg_evenMonomial_mul_mem (J L : PBWIndex w) :
    rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J * evenMonomial D d w L) ∈
      weightSpan (evenMonomial D d w) (pbwWeight D) (pbwWeight D J + pbwWeight D L) :=
  rootLeg_evenMonomial_mul_mem_weightSpan h (fun J L ↦ h.mul_mem_integralSpan_evenMonomial
    (Submodule.subset_span ⟨J, rfl⟩) (Submodule.subset_span ⟨L, rfl⟩)) J L

include h in
/-- The product of two monomials scaled by their square roots is in the lattice of the sum of
their weights. -/
theorem IsStandardData.smul_rootLeg_evenMonomial_mul_mem (J L : PBWIndex w) :
    (pbwScaleRoot D J * pbwScaleRoot D L) •
        rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J * evenMonomial D d w L) ∈
      weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (pbwWeight D J + pbwWeight D L) :=
  smul_rootLeg_evenMonomial_mul_mem_weightLattice h (fun J L ↦
    h.mul_mem_integralSpan_evenMonomial (Submodule.subset_span ⟨J, rfl⟩)
      (Submodule.subset_span ⟨L, rfl⟩)) h.smul_evenMonomial_mul_mem_scaledSpan J L

include h in
/-- The braided core of the even monomials is closed under products. -/
theorem IsStandardData.mul_mem_braidedCore_evenMonomial {n : ℕ} {x y : RootPower D.a d n}
    (hx : x ∈ braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n)
    (hy : y ∈ braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n) :
    x * y ∈ braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n :=
  mul_mem_braidedCore h.coe_scaling (isRootWeight_evenMonomial h) h.rootLeg_evenMonomial_mul_mem
    h.smul_rootLeg_evenMonomial_mul_mem hx hy

section Antipode

/-- `K γ` past the antipode of an element of weight `γ`. -/
theorem rootAntipode_mul_K {γ : I →₀ ℤ} {x : FormalQuantumGroup D.a d}
    (hx : IsRootWeight D d γ (rootLeg D.a d 0 x)) :
    rootAntipode h (rootLeg D.a d 0 x) * rootLeg D.a d 0 (K D.a d γ) =
      parameterHom (T (-D.form γ γ)) • rootLeg D.a d 0 (K D.a d γ *
        (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) x).unop) := by
  rw [map_mul, show rootLeg D.a d (0 : Fin 1)
      (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) x).unop =
        rootAntipode h (rootLeg D.a d 0 x) from (rootAntipode_rootLeg h x).symm,
    (hx.rootAntipode h).K_mul h.coe_scaling, ← parameterHom_T, smul_smul, ← map_mul,
    ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one, one_smul]

/-- The antipode times `K` of the weight preserves the parts of the integral lattice. -/
theorem rootAntipode_mul_K_mem_weightSpan (γ : I →₀ ℤ) {x : RootPower D.a d 1}
    (hx : x ∈ weightSpan (evenMonomial D d w) (pbwWeight D) γ) :
    rootAntipode h x * rootLeg D.a d 0 (K D.a d γ) ∈
      weightSpan (evenMonomial D d w) (pbwWeight D) γ := by
  refine map_mem_parameterSpan
    (LinearMap.mulRight (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d γ)) ∘ₗ rootAntipode h)
    (fun ⟨J, hJ⟩ ↦ ?_) hx
  subst hJ
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  refine mem_weightSpan_of_isRootWeight h.isFiniteType (linearIndependent_rootLeg_evenMonomial h)
    (isRootWeight_evenMonomial h) ?_ ?_
  · rw [rootAntipode_mul_K h (isRootWeight_evenMonomial h J)]
    exact (parameterSpan _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range)
      (rootLeg_mem_parameterSpan (h.K_mul_antipode_evenMonomial_mem J))
  · simpa using ((isRootWeight_evenMonomial h J).rootAntipode h).mul
      (isRootWeight_rootLeg_K (D := D) (d := d) (pbwWeight D J))

/-- The antipode times `K` of the weight preserves the parts of the lattice. -/
theorem rootAntipode_mul_K_mem_weightLattice (γ : I →₀ ℤ) {x : RootPower D.a d 1}
    (hx : x ∈ weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) γ) :
    rootAntipode h x * rootLeg D.a d 0 (K D.a d γ) ∈
      weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) γ := by
  refine (Submodule.span_le (p := (weightLattice (evenMonomial D d w) (pbwWeight D)
    (pbwScaleRoot D) γ).comap ((LinearMap.mulRight (PowerSeries ℂ)
      (rootLeg D.a d 0 (K D.a d γ)) ∘ₗ rootAntipode h).restrictScalars rootCyclotomicRing))).2
    ?_ hx
  rintro _ ⟨⟨J, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearMap.comp_apply, LinearMap.mulRight_apply, map_smul]
  refine mem_weightLattice_of_isRootWeight h.isFiniteType
    (linearIndependent_rootLeg_evenMonomial h) (isRootWeight_evenMonomial h) ?_ ?_
  · rw [rootAntipode_mul_K h (isRootWeight_evenMonomial h J), smul_comm]
    exact Submodule.smul_mem _ (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing)
      (smul_rootLeg_mem_legLattice (linearIndependent_rootLeg_evenMonomial h)
        (pbwScaleRoot_sq D J) (h.K_mul_antipode_evenMonomial_mem J)
        (h.smul_K_mul_antipode_evenMonomial_mem h.evenDualLattice_mul_self_le J))
  · refine IsRootWeight.smul ?_ _
    simpa using ((isRootWeight_evenMonomial h J).rootAntipode h).mul
      (isRootWeight_rootLeg_K (D := D) (d := d) (pbwWeight D J))

omit [DecidableEq I] in
/-- The balanced series give powers of `K`. -/
theorem mk_balancedSeries (e : ℤ) : FormalQuantumGroup.mk D.a d (balancedSeries D d w e) =
    K D.a d ((-e) • ∑ r : Fin w.length, D.wordRoot w r) := by
  rw [K, balancedSeries]
  refine congrArg (FormalQuantumGroup.mk D.a d) (congrArg (expSeries (k := ℂ)) ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Finset.mul_sum, neg_mul]

/-- The antipode times `K` of the weight is onto on the generators. -/
theorem exists_rootAntipode_mul_K_eq (J : PBWIndex w) :
    ∃ u ∈ weightSpan (evenMonomial D d w) (pbwWeight D) (pbwWeight D J),
      pbwScaleRoot D J • u ∈
          weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) (pbwWeight D J) ∧
        rootAntipode h u * rootLeg D.a d 0 (K D.a d (pbwWeight D J)) =
          rootLeg D.a d 0 (evenMonomial D d w J) := by
  set γ := pbwWeight D J
  set ρ := ∑ r : Fin w.length, D.wordRoot w r
  set x := rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)
  set c := parameterHom (T (-D.form (-γ - ρ) γ))
  have hx : x ∈ weightSpan (evenMonomial D d w) (pbwWeight D) γ :=
    Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩
  refine ⟨c • (rootAntipode h x * rootLeg D.a d 0 (K D.a d γ)),
    (parameterSpan _).smul_mem (⟨c, _, rfl⟩ : ↥parameterHom.range)
      (rootAntipode_mul_K_mem_weightSpan h γ hx), ?_, ?_⟩
  · rw [smul_comm]
    refine Submodule.smul_mem _ (⟨c, parameterHom_mem _⟩ : rootCyclotomicRing) ?_
    rw [← smul_mul_assoc, ← map_smul]
    exact rootAntipode_mul_K_mem_weightLattice h γ (Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩)
  · rw [map_smul, rootAntipode_mul, rootAntipode_K, rootAntipode_rootAntipode,
      mk_balancedSeries, mk_balancedSeries, smul_mul_assoc]
    rw [← mul_assoc (rootLeg D.a d 0 (K D.a d (-γ))), ← mul_assoc (rootLeg D.a d 0 (K D.a d (-γ))),
      ← map_mul (rootLeg D.a d 0) (K D.a d (-γ)), K_mul_K,
      mul_assoc _ (rootLeg D.a d 0 (K D.a d _)) (rootLeg D.a d 0 (K D.a d γ)),
      ← map_mul (rootLeg D.a d 0) _ (K D.a d γ),
      K_mul_K, show -γ + (-1 : ℤ) • ρ = -γ - ρ by rw [neg_one_smul]; abel,
      (isRootWeight_evenMonomial h J).K_mul h.coe_scaling, ← parameterHom_T, smul_mul_assoc,
      smul_smul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      map_one, one_smul, mul_assoc, ← map_mul, K_mul_K]
    simp only [neg_neg, one_smul]
    rw [show -γ - ρ + (ρ + γ) = 0 by abel, K_zero_eq_one, map_one, mul_one]

end Antipode

end Canon.FormalQuantumGroup

end
