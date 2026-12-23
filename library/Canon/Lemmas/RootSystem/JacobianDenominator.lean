/-
The Weyl denominator as a Jacobian of invariant elements of the group ring of weights.
-/
import Canon.Lemmas.RootSystem.WeylDenominator
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Weyl denominator as a Jacobian

If `f i` are Weyl invariant elements `e^(ϖ i) (1 + lower terms)` of `ℤ[I → ℤ]`, the determinant of
the derivatives `e^μ ↦ μ j e^μ` of the `f i` is the alternant of `ρ`: it is skew and `ρ` is its only
strictly dominant exponent.

## Main statements

* `CartanDatum.rootPolynomialHom`: polynomials in the `e^(-α l)` inside the group ring.
* `CartanDatum.exists_rootPolynomial`: elements supported below a weight.
* `CartanDatum.IsFiniteType.weylAlternant_rho_eq_det`: the Jacobian form of the denominator.
-/

namespace QuantumGroup

namespace CartanDatum

open AddMonoidAlgebra

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The weight of a nonnegative element of the root lattice. -/
def natWeight (d : I →₀ ℕ) : I → ℤ :=
  C.toWeight fun l => (d l : ℤ)

/-- The weight of zero. -/
theorem natWeight_zero : C.natWeight 0 = 0 := by
  rw [natWeight, show (fun l => (((0 : I →₀ ℕ) l : ℕ) : ℤ)) = 0 from rfl, toWeight_zero]

/-- Polynomials in variables `y l` inside the group ring of weights, with `y l = e^(-α l)`. -/
noncomputable def rootPolynomialHom : MvPolynomial I ℤ →+* AddMonoidAlgebra ℤ (I → ℤ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun l => single (-C.simpleRoot l) 1

/-- The image of a monomial. -/
theorem rootPolynomialHom_monomial (d : I →₀ ℕ) (c : ℤ) :
    C.rootPolynomialHom (MvPolynomial.monomial d c) = single (-C.natWeight d) c := by
  classical
  rw [rootPolynomialHom, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [single_pow, one_pow]
  rw [prod_single, Finset.prod_const_one, Int.coe_castRingHom]
  simp only
  rw [AddMonoidAlgebra.intCast_def,
    single_mul_single, zero_add, mul_one, Int.cast_id]
  congr 1
  simp [natWeight, toWeight, Finset.sum_neg_distrib]

variable {C}

/-- The coefficients of a shifted image. -/
theorem IsFiniteType.coeff_single_mul_rootPolynomialHom (hC : C.IsFiniteType)
    (x : I → ℤ) (p : MvPolynomial I ℤ) :
    (∀ d, (single x 1 * C.rootPolynomialHom p).coeff (x - C.natWeight d) =
        MvPolynomial.coeff d p) ∧
      ∀ μ, (∀ d, μ ≠ x - C.natWeight d) →
        (single x 1 * C.rootPolynomialHom p).coeff μ = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨fun d => ?_, fun μ hμ => ?_⟩
    · rw [map_add, mul_add, coeff_add, Finsupp.add_apply, hp.1, hq.1, MvPolynomial.coeff_add]
    · rw [map_add, mul_add, coeff_add, Finsupp.add_apply, hp.2 μ hμ, hq.2 μ hμ, add_zero]
  | monomial e c =>
    rw [rootPolynomialHom_monomial, single_mul_single, one_mul, ← sub_eq_add_neg]
    refine ⟨fun d => ?_, fun μ hμ => ?_⟩
    · rw [coeff_single, Finsupp.single_apply, MvPolynomial.coeff_monomial]
      refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
      have h1 := hC.toWeight_injective (sub_right_injective h)
      ext l
      exact_mod_cast congrFun h1 l
    · rw [coeff_single, Finsupp.single_apply, if_neg fun h => hμ e h.symm]

/-- An element of the group ring supported below a weight is a shifted polynomial in the
`e^(-α l)`. -/
theorem exists_rootPolynomial {x : I → ℤ}
    {f : AddMonoidAlgebra ℤ (I → ℤ)} (hf : ∀ μ, f.coeff μ ≠ 0 → ∃ d, μ = x - C.natWeight d) :
    ∃ p : MvPolynomial I ℤ, f = single x 1 * C.rootPolynomialHom p := by
  classical
  choose d hd using fun μ : {μ // μ ∈ f.coeff.support} => hf μ.1 (Finsupp.mem_support_iff.1 μ.2)
  refine ⟨∑ μ, MvPolynomial.monomial (d μ) (f.coeff μ.1), ?_⟩
  rw [map_sum, Finset.mul_sum]
  apply coeff_injective
  ext ν
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp only [rootPolynomialHom_monomial, single_mul_single, one_mul, ← sub_eq_add_neg, ← hd,
    coeff_single, Finsupp.single_apply]
  by_cases hν : ν ∈ f.coeff.support
  · rw [Finset.sum_eq_single ⟨ν, hν⟩]
    · simp
    · intro b _ hb
      exact if_neg fun h => hb (Subtype.ext h)
    · simp
  · rw [Finsupp.notMem_support_iff.1 hν, Finset.sum_eq_zero]
    intro b _
    exact if_neg fun (h : b.1 = ν) => hν (h ▸ b.2)

variable [DecidableEq I]

/-- The derivative `e^μ ↦ μ j e^μ`. -/
noncomputable def scaleByCoordinate (j : I) (f : AddMonoidAlgebra ℤ (I → ℤ)) :
    AddMonoidAlgebra ℤ (I → ℤ) :=
  f.coeff.sum fun μ c => single μ (μ j * c)

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of the derivative. -/
theorem coeff_scaleByCoordinate (j : I) (f : AddMonoidAlgebra ℤ (I → ℤ)) (μ : I → ℤ) :
    (scaleByCoordinate j f).coeff μ = μ j * f.coeff μ := by
  classical
  rw [scaleByCoordinate, Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero]

/-- The Jacobian of invariant elements is skew under the simple reflections. -/
theorem mapDomain_det_scaleByCoordinate (f : I → AddMonoidAlgebra ℤ (I → ℤ))
    (hinv : ∀ i l μ, (f i).coeff (C.simpleReflection l μ) = (f i).coeff μ) (l : I) :
    mapDomain (C.simpleReflection l) (Matrix.det (Matrix.of fun i j => scaleByCoordinate j (f i))) =
      -Matrix.det (Matrix.of fun i j => scaleByCoordinate j (f i)) := by
  classical
  obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection l
  set M := Matrix.of fun i j => scaleByCoordinate j (f i) with hM
  set col : Matrix I Unit (AddMonoidAlgebra ℤ (I → ℤ)) :=
    Matrix.of fun m _ => if m = l then -1 else 0 with hcol
  set row : Matrix Unit I (AddMonoidAlgebra ℤ (I → ℤ)) :=
    Matrix.of fun _ j => (C.cartan j l : AddMonoidAlgebra ℤ (I → ℤ)) with hrow
  have hinvo := C.simpleReflection_involutive l
  have hmap : φ.mapMatrix M = M * (1 + col * row) := by
    refine Matrix.ext fun i j => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hφ, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_apply, ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply,
      Finset.sum_eq_single l (fun m _ hm => by simp [hcol, hm]) (by simp)]
    simp only [hM, hcol, hrow, Matrix.of_apply, if_true, mul_neg, mul_one, neg_mul]
    apply coeff_injective
    refine Finsupp.ext fun ν => ?_
    rw [coeff_add, Finsupp.add_apply, coeff_neg, Finsupp.neg_apply, mul_comm, ← zsmul_eq_mul,
      coeff_smul, Finsupp.smul_apply, coeff_scaleByCoordinate, coeff_scaleByCoordinate,
      smul_eq_mul]
    have h : (mapDomain (C.simpleReflection l) (scaleByCoordinate j (f i))).coeff ν =
        (scaleByCoordinate j (f i)).coeff (C.simpleReflection l ν) := by
      conv_lhs => rw [← hinvo ν]
      exact Finsupp.mapDomain_apply hinvo.injective _ _
    rw [h, coeff_scaleByCoordinate, hinv]
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdet : Matrix.det (1 + col * row) = -1 := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, Finset.sum_eq_single l (fun m _ hm => by simp [hcol, hm]) (by simp)]
    simp [hcol, hrow, C.cartan_diag]
    ring
  rw [← hφ, RingHom.map_det, hmap, Matrix.det_mul, hdet, mul_neg_one]

/-- **The Weyl denominator as a Jacobian.**  The determinant of the derivatives of invariant
elements `e^(ϖ i) p i` is the alternant of `ρ`; its factor `P.det` beside `e^ρ` is that of an
explicit matrix of polynomials in the `e^(-α l)`. -/
theorem IsFiniteType.weylAlternant_rho_eq_det (hC : C.IsFiniteType) (p : I → MvPolynomial I ℤ)
    (hp : ∀ i, MvPolynomial.coeff 0 (p i) = 1)
    (hinv : ∀ i l μ, (single (Pi.single i 1 : I → ℤ) 1 * C.rootPolynomialHom (p i)).coeff
        (C.simpleReflection l μ) =
      (single (Pi.single i 1 : I → ℤ) 1 * C.rootPolynomialHom (p i)).coeff μ) :
    ∃ P : Matrix I I (MvPolynomial I ℤ),
      (∀ i j d, MvPolynomial.coeff d (P i j) =
        ((if i = j then 1 else 0) - ∑ l, C.cartan j l * (d l : ℤ)) * MvPolynomial.coeff d (p i)) ∧
      C.weylAlternant C.rho = single C.rho 1 * C.rootPolynomialHom P.det ∧
      C.weylAlternant C.rho = Matrix.det (Matrix.of fun i j => scaleByCoordinate j
        (single (Pi.single i 1 : I → ℤ) 1 * C.rootPolynomialHom (p i))) := by
  set f := fun i => single (Pi.single i 1 : I → ℤ) 1 * C.rootPolynomialHom (p i) with hf
  set P : Matrix I I (MvPolynomial I ℤ) := Matrix.of fun i j => ∑ d ∈ (p i).support,
    MvPolynomial.monomial d
      (((if i = j then 1 else 0) - ∑ l, C.cartan j l * (d l : ℤ)) * MvPolynomial.coeff d (p i))
    with hP
  have hPc : ∀ i j d, MvPolynomial.coeff d (P i j) =
      ((if i = j then 1 else 0) - ∑ l, C.cartan j l * (d l : ℤ)) *
        MvPolynomial.coeff d (p i) := by
    intro i j d
    simp only [hP, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases h : d ∈ (p i).support
    · rw [if_pos h]
    · rw [if_neg h, MvPolynomial.notMem_support_iff.1 h, mul_zero]
  refine ⟨P, hPc, ?_⟩
  have hentry : ∀ i j, scaleByCoordinate j (f i) =
      single (Pi.single i 1 : I → ℤ) 1 * C.rootPolynomialHom (P i j) := by
    intro i j
    obtain ⟨hp1, hp2⟩ := hC.coeff_single_mul_rootPolynomialHom (Pi.single i 1) (p i)
    obtain ⟨hP1, hP2⟩ := hC.coeff_single_mul_rootPolynomialHom (Pi.single i 1) (P i j)
    apply coeff_injective
    refine Finsupp.ext fun μ => ?_
    rw [coeff_scaleByCoordinate]
    by_cases h : ∃ d, μ = Pi.single i 1 - C.natWeight d
    · obtain ⟨d, rfl⟩ := h
      rw [hP1, hPc]
      simp only [hf, hp1]
      congr 1
      rw [Pi.sub_apply, Pi.single_apply, natWeight, toWeight_apply]
      simp [mul_comm, eq_comm]
    · push Not at h
      rw [hP2 μ h]
      simp only [hf, hp2 μ h, mul_zero]
  set E := Matrix.det (Matrix.of fun i j => scaleByCoordinate j (f i))
  have hE : E = single C.rho 1 * C.rootPolynomialHom P.det := by
    have hmat : (Matrix.of fun i j => scaleByCoordinate j (f i)) =
        Matrix.diagonal (fun i => single (Pi.single i 1 : I → ℤ) (1 : ℤ)) *
          C.rootPolynomialHom.mapMatrix P := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.diagonal_mul, Matrix.of_apply, hentry]
      rfl
    simp only [E, hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    rw [prod_single, Finset.prod_const_one]
    congr 2
    funext i
    simp [rho, Finset.sum_apply]
  have hdet0 : MvPolynomial.coeff 0 P.det = 1 := by
    rw [← MvPolynomial.constantCoeff_eq, RingHom.map_det]
    rw [show MvPolynomial.constantCoeff.mapMatrix P = (1 : Matrix I I ℤ) from ?_, Matrix.det_one]
    refine Matrix.ext fun i j => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.constantCoeff_eq, hPc, hp,
      Matrix.one_apply]
    simp
  obtain ⟨hc1, hc2⟩ := hC.coeff_single_mul_rootPolynomialHom C.rho P.det
  have hskew : ∀ w : C.weylGroup, ∀ μ, E.coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) * E.coeff μ := fun w μ =>
    C.coeff_apply_of_skew (mapDomain_det_scaleByCoordinate f hinv) w.2 μ
  have h := hC.eq_sum_coeff_smul_weylAlternant hskew {C.rho}
    (fun ν hν i => by rw [Finset.mem_singleton.1 hν]; exact Int.one_pos) fun ν hν hνT => by
      rw [hE]
      refine hc2 ν fun d hd => hνT (Finset.mem_singleton.2 ?_)
      have hd0 : (fun l => (d l : ℤ)) = 0 := by
        by_contra hne
        refine absurd (hC _ hne) (not_lt.2 ?_)
        rw [rootNorm, form]
        refine Finset.sum_nonpos fun l _ => ?_
        have h1 := hν l
        rw [hd, Pi.sub_apply] at h1
        simp only [rho, natWeight] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
          (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega))
      rw [hd, natWeight, hd0, toWeight_zero, sub_zero]
  have hρ : E.coeff C.rho = 1 := by
    have h0 := hc1 0
    rw [natWeight_zero, sub_zero, hdet0] at h0
    rw [hE, h0]
  rw [Finset.sum_singleton, hρ, one_smul] at h
  exact ⟨by rw [← h, hE], h.symm⟩

end CartanDatum

end QuantumGroup
