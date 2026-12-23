/-
Invariance of the L²-signature under injective congruences and padding by zeros.
-/
import Canon.Lemmas.MeasureTheory.CompactMoments
import Canon.Lemmas.TopologicalFour.LTwoSignature.MatrixSignature

/-!
# Invariance of the L²-signature

The `L²`-signature of a hermitian matrix over `ℂ[Γ]` is unique and is unchanged by a congruence
`C A Cᴴ` with `C` injective on `ℓ²(Γ)ⁿ`; enlarging the matrix by zero rows and columns keeps it.
-/

open MeasureTheory Set GroupVonNeumann

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ] {n : ℕ} {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)}

/-- A matrix has at most one `L²`-signature. -/
theorem isL2Signature_unique {s t : ℝ} (hs : GroupRing.IsL2Signature A s)
    (ht : GroupRing.IsL2Signature A t) : s = t := by
  obtain ⟨-, μ, hμ, ⟨R, hR⟩, hμn, rfl⟩ := hs
  obtain ⟨-, ν, hν, ⟨S, hS⟩, hνn, rfl⟩ := ht
  rw [Measure.ext_of_moments hR hS fun m => by exact_mod_cast (hμn m).trans (hνn m).symm]

/-- The conjugate transpose of a congruence transform of a hermitian matrix is itself. -/
theorem congr_hermitian (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i))
    (C : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) :
    ∀ i j, (C * A * Matrix.of fun i j => GroupRing.adjointElement (C j i)) i j =
      GroupRing.adjointElement
        ((C * A * Matrix.of fun i j => GroupRing.adjointElement (C j i)) j i) := by
  set D : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => GroupRing.adjointElement (C j i)
  have hop : IsSelfAdjoint (regularOperator (C * A * D)) := by
    rw [regularOperator_mul, regularOperator_mul, ← star_regularOperator C D
      fun i j h => coeff_adjointElement _ _, ← mul_assoc]
    exact (isSelfAdjoint_regularOperator hA).conjugate' _
  intro i j
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun h => ?_)
  rw [coeff_adjointElement, ← regularOperator_apply_delta (C * A * D) 1 h i j, one_mul,
    ← inner_delta_left, ← ContinuousLinearMap.adjoint_inner_left, hop.adjoint_eq,
    ← inner_conj_symm, inner_delta_left, ← regularOperator_apply_delta (C * A * D) h h⁻¹ j i,
    mul_inv_cancel]

/-- A congruence by a matrix whose operator is injective keeps the `L²`-signature. -/
theorem isL2Signature_congr {s : ℝ} (h : GroupRing.IsL2Signature A s)
    (C : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    (hC : Function.Injective (regularOperator C)) :
    GroupRing.IsL2Signature
      (C * A * Matrix.of fun i j => GroupRing.adjointElement (C j i)) s := by
  obtain ⟨hA, μ, hμ, ⟨R, hR⟩, hm, rfl⟩ := h
  set D : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => GroupRing.adjointElement (C j i)
  have hA' := congr_hermitian hA C
  obtain ⟨μ', hμ', ⟨R', hR'⟩, hm'⟩ :=
    exists_moments_eq (isSelfAdjoint_regularOperator hA') fun i => delta ((1 : Γ), i)
  have hop : regularOperator (C * A * D) =
      star (regularOperator C) * regularOperator A * regularOperator C := by
    rw [regularOperator_mul, regularOperator_mul, star_regularOperator C D
      fun i j h => coeff_adjointElement _ _, mul_assoc]
  have hpos := real_Ioi_eq_of_congr_injective (e := fun i => delta ((1 : Γ), i))
    (isSelfAdjoint_regularOperator hA) (regularOperator_mem_centralizer A)
    (regularOperator_mem_centralizer C) hC sum_inner_delta_mul_comm hR hR'
    (fun m => (hm m).trans (sum_inner_pow_eq_powerTrace A m).symm) fun m => by rw [hm', hop]
  obtain ⟨hn, hRn⟩ := powerTrace_neg_of_moments hR hm
  obtain ⟨hn', hRn'⟩ := powerTrace_neg_of_moments (A := C * A * D) hR'
    fun m => (hm' m).trans (sum_inner_pow_eq_powerTrace _ m)
  have hneg := real_Ioi_eq_of_congr_injective (e := fun i => delta ((1 : Γ), i))
    (T := regularOperator (-A))
    (by rw [regularOperator_neg]; exact (isSelfAdjoint_regularOperator hA).neg)
    (regularOperator_mem_centralizer (-A)) (regularOperator_mem_centralizer C) hC
    sum_inner_delta_mul_comm hRn hRn'
    (fun m => (hn m).trans (sum_inner_pow_eq_powerTrace (-A) m).symm) fun m => by
      rw [hn', ← sum_inner_pow_eq_powerTrace, regularOperator_neg, regularOperator_neg, hop,
        mul_neg, neg_mul]
  simp only [map_measureReal_apply measurable_neg measurableSet_Ioi,
    show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp] at hneg
  refine ⟨hA', μ', hμ', ⟨R', hR'⟩, fun m => (hm' m).trans (sum_inner_pow_eq_powerTrace _ m), ?_⟩
  show μ.real (Ioi 0) - μ.real (Iio 0) = μ'.real (Ioi 0) - μ'.real (Iio 0)
  rw [hpos, hneg]

/-- The powers of a block diagonal matrix, reindexed. -/
theorem reindex_fromBlocks_pow {l q : ℕ} (e : Fin n ⊕ Fin l ≃ Fin q)
    (B : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ)) (m : ℕ) :
    (Matrix.fromBlocks A 0 0 B).reindex e e ^ m =
      (Matrix.fromBlocks (A ^ m) 0 0 (B ^ m)).reindex e e := by
  induction m with
  | zero => simp [Matrix.fromBlocks_one]
  | succ m ih =>
    rw [pow_succ, ih, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [pow_succ, Matrix.reindex_apply]

/-- The `L²`-signature is additive on block diagonal matrices. -/
theorem isL2Signature_fromBlocks {l q : ℕ} (e : Fin n ⊕ Fin l ≃ Fin q)
    {B : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ)} {s t : ℝ}
    (hs : GroupRing.IsL2Signature A s) (ht : GroupRing.IsL2Signature B t) :
    GroupRing.IsL2Signature ((Matrix.fromBlocks A 0 0 B).reindex e e) (s + t) := by
  obtain ⟨hA, μ, hμ, ⟨R, hR⟩, hm, rfl⟩ := hs
  obtain ⟨hB, ν, hν, ⟨S, hS⟩, hn, rfl⟩ := ht
  have hR' : μ (Icc (-(max R S)) (max R S))ᶜ = 0 := measure_mono_null (compl_subset_compl.2
    (Icc_subset_Icc (neg_le_neg (le_max_left R S)) (le_max_left R S))) hR
  have hS' : ν (Icc (-(max R S)) (max R S))ᶜ = 0 := measure_mono_null (compl_subset_compl.2
    (Icc_subset_Icc (neg_le_neg (le_max_right R S)) (le_max_right R S))) hS
  refine ⟨fun i j => ?_, μ + ν, inferInstance, ⟨max R S, by simp [hR', hS']⟩, fun m => ?_, ?_⟩
  · rcases e.surjective i with ⟨i' | i', rfl⟩ <;> rcases e.surjective j with ⟨j' | j', rfl⟩
    · simpa using hA i' j'
    · simp [GroupRing.adjointElement]
    · simp [GroupRing.adjointElement]
    · simpa using hB i' j'
  · have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
        ρ (Icc (-(max R S)) (max R S))ᶜ = 0 → Integrable (fun x : ℝ => x ^ m) ρ := fun ρ _ hρ => by
      rw [← Measure.restrict_eq_self_of_ae_mem (μ := ρ) (s := Icc (-(max R S)) (max R S))
        (mem_ae_iff.2 hρ)]
      exact (continuous_pow m).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add_measure (hint μ hR') (hint ν hS'), Complex.ofReal_add, hm, hn,
      GroupRing.powerTrace, GroupRing.powerTrace, GroupRing.powerTrace, reindex_fromBlocks_pow,
      MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finset.sum_apply',
      Finset.sum_apply', Finset.sum_apply', ← e.sum_comp, Fintype.sum_sum_type]
    simp
  · simp only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring

/-- The zero matrix has `L²`-signature zero. -/
theorem isL2Signature_zero (l : ℕ) :
    GroupRing.IsL2Signature (0 : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ)) 0 := by
  refine ⟨fun i j => by simp [GroupRing.adjointElement], (l : ENNReal) • Measure.dirac 0,
    ⟨by simp⟩, ⟨0, by simp⟩,
    fun m => ?_, by simp [Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Iio]⟩
  rw [integral_smul_measure, integral_dirac, GroupRing.powerTrace, MonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  rcases m with - | m <;> simp [MonoidAlgebra.one_def]

/-- Zero rows and columns do not change the `L²`-signature. -/
theorem isL2Signature_fromBlocks_zero {s : ℝ} (h : GroupRing.IsL2Signature A s) (l : ℕ) :
    GroupRing.IsL2Signature
      ((Matrix.fromBlocks A 0 0 (0 : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ))).reindex
        finSumFinEquiv finSumFinEquiv) s := by
  simpa using isL2Signature_fromBlocks finSumFinEquiv h (isL2Signature_zero l)

end TopologicalFour.LTwo

end
