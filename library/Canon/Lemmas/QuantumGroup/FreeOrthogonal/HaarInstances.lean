import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Haar
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq

/-!
# The GNS representations of `O⁺(F)` and of `SU_q(2)`

By universality the GNS matrix of the Temperley–Lieb expectation gives representations of
`A_o(F)` and of the algebra of `SU_q(2)`, the latter for `F = [[0, 1], [-1/q, 0]]`. Hence the
fundamental matrices of both quantum groups are models of the corresponding cup data.
-/

noncomputable section

namespace FreeOrth

open Matrix CompactMatrixQuantumGroup

variable {n : ℕ} {D : CupData n} {z : ℂ} {c : ℝ}

section Free

variable (F : GL (Fin n) ℂ)

/-- The fundamental matrix of `O⁺(F)` satisfies `u F = F ū`. -/
theorem freeOrthogonal_fund_mul_scalar :
    (freeOrthogonal F).fund * scalarMat (freeOrthogonal F).carrier (F : Matrix (Fin n) (Fin n) ℂ) =
      scalarMat (freeOrthogonal F).carrier (F : Matrix (Fin n) (Fin n) ℂ) *
        (freeOrthogonal F).fund.map star :=
  (FreeOrthogonal.fundMatrix_spec F).2

variable [NeZero n] {F}

/-- The GNS matrix defines a representation of `A_o(F)`. -/
theorem exists_gnsRep_freeOrthogonal (hc : c ≠ 0) (hz : z ≠ 0)
    (hF : (F : Matrix (Fin n) (Fin n) ℂ) * (F : Matrix (Fin n) (Fin n) ℂ).map star =
      (c : ℂ) • 1)
    (hD : D.mat = z • (F : Matrix (Fin n) (Fin n) ℂ)ᵀ) :
    ∃ π : (freeOrthogonal F).carrier →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D),
      ∀ a b, π ((freeOrthogonal F).fund a b) = gnsMat D a b := by
  have hb : ∀ r ∈ FreeOrthogonal.relations F,
      FreeStarAlgebra.eval (fun p : Fin n × Fin n => gnsMat D p.1 p.2) r = 0 :=
    (FreeOrthogonal.eval_relations_iff F _).2
      ⟨Unitary.mem_iff.2 ⟨conjTranspose_gnsMat_mul D, gnsMat_mul_conjTranspose D⟩,
        gnsMat_mul_scalar hc hz hF hD⟩
  exact ⟨UniversalCStarAlgebra.lift (FreeOrthogonal.isBoundedRelations F) _ hb,
    fun a b => UniversalCStarAlgebra.lift_gen _ _ hb (a, b)⟩

/-- The fundamental matrix of `O⁺(F)` is a model of the cup datum of `F`. -/
theorem isTLModel_freeOrthogonal (hc : c ≠ 0) (hz : z ≠ 0)
    (hF : (F : Matrix (Fin n) (Fin n) ℂ) * (F : Matrix (Fin n) (Fin n) ℂ).map star =
      (c : ℂ) • 1)
    (hD : D.mat = z • (F : Matrix (Fin n) (Fin n) ℂ)ᵀ) :
    IsTLModel D (freeOrthogonal F).fund := by
  obtain ⟨π, hπ⟩ := exists_gnsRep_freeOrthogonal hc hz hF hD
  exact isTLModel_of_gns hπ (freeOrthogonal F).fund_mem_unitary
    (cupVec_mem_intertwiners_of_relation (freeOrthogonal F).fund_mem_unitary
      (freeOrthogonal_fund_mul_scalar F) hD)

end Free

section SU2

variable {q : ℝ}

/-- The matrix `[[0, 1], [-1/q, 0]]` of `SU_q(2)`. -/
def suqMat (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -(q : ℂ)⁻¹, 0]

/-- The matrix of `SU_q(2)` is admissible with constant `-1/q`. -/
theorem suqMat_mul_map_star (q : ℝ) :
    suqMat q * (suqMat q).map star = ((-q⁻¹ : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suqMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of `SU_q(2)` is invertible. -/
theorem isUnit_suqMat (hq : q ≠ 0) : IsUnit (suqMat q) := by
  rw [Matrix.isUnit_iff_isUnit_det, suqMat, Matrix.det_fin_two_of]
  simp [hq]

/-- A matrix has the shape of `SU_q(2)` exactly when it commutes with conjugation by its matrix. -/
theorem mul_suqMat_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (hq : q ≠ 0) (U : Matrix (Fin 2) (Fin 2) B) :
    U * scalarMat B (suqMat q) = scalarMat B (suqMat q) * U.map star ↔
      SUq.twoByTwo q (U 0 0) (U 1 0) = U := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  simp only [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [suqMat, scalarMat_apply, SUq.twoByTwo, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, -Complex.coe_smul]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, -⟩
    refine ⟨?_, h2 ▸ (star_star _)⟩
    rw [← h1]
    simp [smul_smul, hq']
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [← h1, ← h2, star_smul, smul_smul, hq', Complex.conj_ofReal, -Complex.coe_smul]

/-- The fundamental matrix of `SU_q(2)` satisfies `u F = F ū`. -/
theorem SUq_fund_mul_scalar (hq : q ≠ 0) :
    (SUq q hq).fund * scalarMat (SUq q hq).carrier (suqMat q) =
      scalarMat (SUq q hq).carrier (suqMat q) * (SUq q hq).fund.map star :=
  (mul_suqMat_iff hq _).2 rfl

/-- The GNS matrix defines a representation of the algebra of `SU_q(2)`. -/
theorem exists_gnsRep_SUq {D : CupData 2} (hq : q ≠ 0) (hz : z ≠ 0)
    (hD : D.mat = z • (suqMat q)ᵀ) :
    ∃ π : (SUq q hq).carrier →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D),
      ∀ a b, π ((SUq q hq).fund a b) = gnsMat D a b := by
  have hshape := (mul_suqMat_iff hq _).1 (gnsMat_mul_scalar (D := D)
    (neg_ne_zero.2 (inv_ne_zero hq)) hz (suqMat_mul_map_star q) hD)
  have hb : ∀ r ∈ SUq.relations q,
      FreeStarAlgebra.eval ![gnsMat D 0 0, gnsMat D 1 0] r = 0 :=
    (SUq.eval_relations_iff q _).2 (by
      show SUq.twoByTwo q (gnsMat D 0 0) (gnsMat D 1 0) ∈ _
      rw [hshape]
      exact Unitary.mem_iff.2 ⟨conjTranspose_gnsMat_mul D, gnsMat_mul_conjTranspose D⟩)
  refine ⟨UniversalCStarAlgebra.lift (SUq.isBoundedRelations q) _ hb, fun a b => ?_⟩
  have h := (SUq.map_twoByTwo q (UniversalCStarAlgebra.lift (SUq.isBoundedRelations q) _ hb)
    (UniversalCStarAlgebra.gen (SUq.isBoundedRelations q) 0)
    (UniversalCStarAlgebra.gen (SUq.isBoundedRelations q) 1))
  rw [UniversalCStarAlgebra.lift_gen, UniversalCStarAlgebra.lift_gen] at h
  exact congrFun (congrFun (h.trans hshape) a) b

/-- The fundamental matrix of `SU_q(2)` is a model of the cup datum of its matrix. -/
theorem isTLModel_SUq {D : CupData 2} (hq : q ≠ 0) (hz : z ≠ 0)
    (hD : D.mat = z • (suqMat q)ᵀ) : IsTLModel D (SUq q hq).fund := by
  obtain ⟨π, hπ⟩ := exists_gnsRep_SUq hq hz hD
  exact isTLModel_of_gns hπ (SUq q hq).fund_mem_unitary
    (cupVec_mem_intertwiners_of_relation (SUq q hq).fund_mem_unitary (SUq_fund_mul_scalar hq) hD)

end SU2

end FreeOrth
