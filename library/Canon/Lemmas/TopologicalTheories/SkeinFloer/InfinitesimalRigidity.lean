/-
Infinitesimal rigidity of irreducible representations in `SL₂(ℂ)`.
-/
import Canon.Lemmas.CharacterVariety.Reducibility

/-!
# Trace-preserving deformations of irreducible representations

Let `ρ` be a representation of a group in `SL₂(ℂ)` without common eigenvector. Its values span
the algebra of `2 × 2` matrices, so the trace form detects every matrix on them. Consequently a
first-order deformation of `ρ` that changes no trace is a first-order conjugation: the
derivative `D γ` is `A * ρ γ - ρ γ * A` for one traceless matrix `A`.

## Main results

* `FarTopology.SkeinFloer.eq_zero_of_forall_trace_mul_eq_zero`
* `FarTopology.SkeinFloer.span_range_eq_top`
* `FarTopology.SkeinFloer.exists_commutator_eq_of_forall_trace_eq_zero`
* `FarTopology.SkeinFloer.eq_one_or_eq_neg_one_of_conjRep_eq`
-/

open Matrix CharacterVariety

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G] {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}

/-- For a representation without common eigenvector, a matrix whose product with every value of
the representation has trace zero is zero. -/
theorem eq_zero_of_forall_trace_mul_eq_zero
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ g : G, (Y * (ρ g).1).trace = 0) : Y = 0 := by
  rw [← forall_trace_commutator_eq_two_iff] at hρ
  push Not at hρ
  obtain ⟨g, h, hgh⟩ := hρ
  obtain ⟨l, hl, hx⟩ := exists_add_inv_eq (ρ g).1.trace
  obtain ⟨v, hv, hA⟩ := exists_mulVec_eq_smul_of_add_inv_eq (ρ g) hl hx
  have hd : v 0 * ((ρ h).1 *ᵥ v) 1 - v 1 * ((ρ h).1 *ᵥ v) 0 ≠ 0 := by
    intro hd
    obtain ⟨ν, hν⟩ := exists_eq_smul_of_det_eq_zero hv hd
    apply hgh
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact trace_commutator_eq_two_of_mulVec_eq hv hA hν
  obtain ⟨R, hRg, hRh⟩ := exists_conj_eq_normalForm hv hA hd
  have hne := trace_commutator_sub_two_eq hl hx.symm (ρ h)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at hne
  have hne' : (l - l⁻¹) ^ 2 - ((ρ g * ρ h).1.trace - (ρ h).1.trace * l⁻¹) *
      (ρ h).1.trace * (l - l⁻¹) + ((ρ g * ρ h).1.trace - (ρ h).1.trace * l⁻¹) ^ 2 ≠ 0 := by
    rw [← map_mul, ← hne]
    exact sub_ne_zero.2 hgh
  -- the products of the conjugated matrix with the conjugated values have trace zero
  have key : ∀ k : G, ((R⁻¹).1 * Y * R.1 * (R⁻¹ * ρ k * R).1).trace = 0 := by
    intro k
    have h1 : (R⁻¹).1 * Y * R.1 * (R⁻¹ * ρ k * R).1 = (R⁻¹).1 * (Y * (ρ k).1) * R.1 := by
      calc (R⁻¹).1 * Y * R.1 * (R⁻¹ * ρ k * R).1
          = (R⁻¹).1 * Y * (R.1 * (R⁻¹).1) * (ρ k).1 * R.1 := by
            simp only [SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul,
      mul_inv_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact hY k
  have hzero : (R⁻¹).1 * Y * R.1 = 0 := by
    refine eq_zero_of_trace_mul_normalForm_eq_zero hne' ?_ ?_ ?_ ?_
    · simpa using key 1
    · rw [← hRg]
      exact key g
    · rw [← hRh]
      exact key h
    · rw [← hRg, ← hRh, ← SpecialLinearGroup.coe_mul,
        show R⁻¹ * ρ g * R * (R⁻¹ * ρ h * R) = R⁻¹ * ρ (g * h) * R by rw [map_mul]; group]
      exact key (g * h)
  calc Y = (R * R⁻¹).1 * Y * (R * R⁻¹).1 := by simp
    _ = R.1 * ((R⁻¹).1 * Y * R.1) * (R⁻¹).1 := by
        simp only [SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- The values of a representation without common eigenvector span all `2 × 2` matrices. -/
theorem span_range_eq_top
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) :
    Submodule.span ℂ (Set.range fun g => (ρ g).1) = ⊤ := by
  by_contra hS
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span ℂ (Set.range fun g => (ρ g).1) := by
    by_contra h
    push Not at h
    exact hS (Submodule.eq_top_iff'.2 h)
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  -- a functional on matrices is the trace of the product with a matrix
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => φ (Matrix.single j i 1)
  have hφY : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, φ M = (Y * M).trace := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    have h1 : ∀ i j, φ (Matrix.single i j (M i j)) = M i j * φ (Matrix.single i j 1) := by
      intro i j
      rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [map_add, h1, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Y,
      Matrix.of_apply]
    ring
  have hY : Y = 0 := by
    refine eq_zero_of_forall_trace_mul_eq_zero hρ fun g => ?_
    rw [← hφY]
    have hmem : φ (ρ g).1 ∈ (Submodule.span ℂ (Set.range fun g => (ρ g).1)).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, rfl⟩)
    rw [hφ] at hmem
    simpa using hmem
  exact hφx (by rw [hφY, hY, Matrix.zero_mul, Matrix.trace_zero])

/-- Two matrices with the same commutator with every value of a representation without common
eigenvector, both of trace zero, are equal. -/
theorem eq_of_forall_commutator_eq
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.trace = 0) (hB : B.trace = 0)
    (h : ∀ g, A * (ρ g).1 - (ρ g).1 * A = B * (ρ g).1 - (ρ g).1 * B) : A = B := by
  have hlin : LinearMap.mulLeft ℂ (A - B) = LinearMap.mulRight ℂ (A - B) := by
    refine LinearMap.ext_on (span_range_eq_top hρ) ?_
    rintro _ ⟨g, rfl⟩
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    linear_combination (norm := noncomm_ring) h g
  have h01 := DFunLike.congr_fun hlin (Matrix.single 0 1 1)
  have h10 := DFunLike.congr_fun hlin (Matrix.single 1 0 1)
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h01 h10
  have e1 : (A - B) 0 0 = (A - B) 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h01 0) 1
  have e2 : (A - B) 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h01 1) 1
  have e3 : (A - B) 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h10 0) 0
  simp only [Matrix.trace_fin_two] at hA hB
  simp only [Matrix.sub_apply] at e1 e2 e3
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · linear_combination (e1 + hA - hB) / 2
  · linear_combination e3
  · linear_combination e2
  · linear_combination (-e1 + hA - hB) / 2

/-- **A trace-preserving first-order deformation of an irreducible representation is a
conjugation.**  If `D` satisfies the product rule along a representation `ρ` without common
eigenvector and every `D γ` has trace zero, then there is a traceless matrix `A` with
`D γ = A * ρ γ - ρ γ * A` for all `γ`. -/
theorem exists_commutator_eq_of_forall_trace_eq_zero
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    {D : G → Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ∀ g h, D (g * h) = D g * (ρ h).1 + (ρ g).1 * D h) (htr : ∀ g, (D g).trace = 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.trace = 0 ∧
      ∀ g, D g = A * (ρ g).1 - (ρ g).1 * A := by
  let Φ : (G →₀ ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    Finsupp.linearCombination ℂ fun g => (ρ g).1
  let Ψ : (G →₀ ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Finsupp.linearCombination ℂ D
  have hΦ : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, span_range_eq_top hρ]
  have hker : Φ.ker ≤ Ψ.ker := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    refine eq_zero_of_forall_trace_mul_eq_zero hρ fun k => ?_
    have hterm : ∀ g, (c g • D g * (ρ k).1).trace + (c g • (ρ g).1 * D k).trace = 0 := by
      intro g
      rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.trace_add, ← smul_add, ← hD,
        Matrix.trace_smul, htr, smul_zero]
    simp only [Φ, Ψ, Finsupp.linearCombination_apply, Finsupp.sum] at hc ⊢
    rw [Matrix.sum_mul, Matrix.trace_sum,
      Finset.sum_congr rfl fun g _ => eq_neg_of_add_eq_zero_left (hterm g),
      Finset.sum_neg_distrib, ← Matrix.trace_sum, ← Matrix.sum_mul, hc, Matrix.zero_mul,
      Matrix.trace_zero, neg_zero]
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    (Φ.ker.liftQ Ψ hker).comp (Φ.quotKerEquivOfSurjective hΦ).symm.toLinearMap
  have hL : ∀ g, L (ρ g).1 = D g := by
    intro g
    have h1 : (ρ g).1 = Φ (Finsupp.single g 1) := by simp [Φ]
    rw [h1]
    simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.liftQ_apply]
    simp [Ψ]
  -- `L` is a derivation
  have hder : ∀ x y, L (x * y) = L x * y + x * L y := by
    have h1 : ∀ (g : G) y, L ((ρ g).1 * y) = L (ρ g).1 * y + (ρ g).1 * L y := by
      intro g
      have h2 : L.comp (LinearMap.mulLeft ℂ (ρ g).1) =
          LinearMap.mulLeft ℂ (L (ρ g).1) + (LinearMap.mulLeft ℂ (ρ g).1).comp L := by
        refine LinearMap.ext_on (span_range_eq_top hρ) ?_
        rintro _ ⟨h, rfl⟩
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.add_apply]
        rw [← SpecialLinearGroup.coe_mul, ← map_mul, hL, hL, hL, hD]
      exact fun y => DFunLike.congr_fun h2 y
    intro x y
    have h2 : L.comp (LinearMap.mulRight ℂ y) =
        (LinearMap.mulRight ℂ y).comp L + LinearMap.mulRight ℂ (L y) := by
      refine LinearMap.ext_on (span_range_eq_top hρ) ?_
      rintro _ ⟨g, rfl⟩
      exact h1 g y
    exact DFunLike.congr_fun h2 x
  -- a derivation of the matrix algebra is inner
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    L (Matrix.single 0 0 1) * Matrix.single 0 0 1 + L (Matrix.single 1 0 1) * Matrix.single 0 1 1
  have hA₀ : ∀ x, L x = A₀ * x - x * A₀ := by
    intro x
    have hxe : ∀ i : Fin 2, x * Matrix.single i 0 1 =
        x 0 i • Matrix.single 0 0 1 + x 1 i • Matrix.single 1 0 1 := by
      intro i
      ext a b
      fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hex : ∀ i : Fin 2, Matrix.single 0 i 1 * x =
        x i 0 • Matrix.single 0 0 1 + x i 1 • Matrix.single 0 1 (1 : ℂ) := by
      intro i
      ext a b
      fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hx : ∀ i : Fin 2, x * L (Matrix.single i 0 1) =
        x 0 i • L (Matrix.single 0 0 1) + x 1 i • L (Matrix.single 1 0 1) -
          L x * Matrix.single i 0 1 := by
      intro i
      rw [← map_smul, ← map_smul, ← map_add, ← hxe, hder]
      abel
    have hone : Matrix.single 0 0 (1 : ℂ) * Matrix.single 0 0 1 +
        Matrix.single 1 0 1 * Matrix.single 0 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    simp only [A₀, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hex]
    rw [← Matrix.mul_assoc x, ← Matrix.mul_assoc x, hx, hx]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
    conv_lhs => rw [← Matrix.mul_one (L x), ← hone]
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    abel
  refine ⟨A₀ - (A₀.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, fun g => ?_⟩
  · simp
  · rw [← hL, hA₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel

/-- The stabiliser of an irreducible representation under conjugation consists of the two
central matrices. -/
theorem eq_one_or_eq_neg_one_of_conjRep_eq
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    {P : SpecialLinearGroup (Fin 2) ℂ} (hP : conjRep P ρ = ρ) : P = 1 ∨ P = -1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := P.1 - (P.1.trace / 2) • 1
  have hA : A.trace = 0 := by
    simp [A]
  have hA0 : A = 0 := by
    refine eq_of_forall_commutator_eq hρ hA (Matrix.trace_zero _ _) fun g => ?_
    have hg : P * ρ g = ρ g * P := mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hP g)
    have hg' := congrArg Subtype.val hg
    simp only [SpecialLinearGroup.coe_mul] at hg'
    simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, sub_zero, hg']
    abel
  have hP1 : P.1 = (P.1.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.1 hA0
  have hdet := P.2
  rw [hP1] at hdet
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  rcases sq_eq_one_iff.1 hdet with h | h
  · exact Or.inl (Subtype.ext (by rw [hP1, h, one_smul, SpecialLinearGroup.coe_one]))
  · refine Or.inr (Subtype.ext ?_)
    rw [hP1, h, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one, neg_one_smul]

end FarTopology.SkeinFloer
