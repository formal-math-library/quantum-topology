import Canon.Lemmas.QuantumGroup.FreeOrthogonal.FusionCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.MonoidalEquivalence
import Canon.QuantumGroup.SUq

/-!
# The fundamental corepresentation of `SU_q(2)` is irreducible

A `*`-homomorphism that carries one fundamental matrix to another carries self-intertwiners of
the first fundamental corepresentation to those of the second.  For `F = !![0, 1; -q⁻¹, 0]` there
is one from `SU_q(2)` to `O⁺(F)`, whose fundamental corepresentation is irreducible.
-/

noncomputable section

open Matrix CompactMatrixQuantumGroup

namespace UnitaryCorep

/-- Irreducibility of the fundamental corepresentation passes back along a homomorphism that
matches the fundamental matrices. -/
theorem isIrreducible_fundamental_of_hom {n : ℕ} {G H : CompactMatrixQuantumGroup.{0} n}
    (φ : G.carrier →⋆ₐ[ℂ] H.carrier) (hφ : ∀ i j, φ (G.fund i j) = H.fund i j)
    (h : (fundamental H).IsIrreducible) : (fundamental G).IsIrreducible := by
  refine ⟨h.1, fun f => ?_⟩
  let T : Matrix (Fin n) (Fin n) ℂ := Hom.matrix f
  have hG : T.map (algebraMap ℂ G.carrier) * G.fund = G.fund * T.map (algebraMap ℂ G.carrier) :=
    Hom.comm f
  have hT : T.map (algebraMap ℂ H.carrier) * H.fund = H.fund * T.map (algebraMap ℂ H.carrier) := by
    refine Matrix.ext fun i j => ?_
    have := congrArg φ (congrFun (congrFun hG i) j)
    simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, hφ,
      AlgHomClass.commutes] using this
  obtain ⟨a, ha⟩ := h.2 (homMk (V := fundamental H) (W := fundamental H) T hT)
  have hm : T = a • 1 := congrArg Hom.matrix ha
  exact ⟨a, hom_ext hm⟩

/-- The fundamental corepresentation of `SU_q(2)` is irreducible. -/
theorem isIrreducible_fundamental_SUq (q : ℝ) (hq : q ≠ 0) :
    (fundamental (SUq q hq)).IsIrreducible := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  obtain ⟨F, hFm⟩ : ∃ F : GL (Fin 2) ℂ,
      (F : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -(q : ℂ)⁻¹, 0] :=
    ⟨⟨_, !![0, -(q : ℂ); 1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq'],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq']⟩,
      rfl⟩
  have hF : IsAdmissibleParameter F (-q⁻¹) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hFm, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  obtain ⟨hu, hrel⟩ := FreeOrthogonal.fundMatrix_spec F
  set w := FreeOrthogonal.fundMatrix F
  have h00 := congrFun (congrFun hrel 0) 0
  have h01 := congrFun (congrFun hrel 0) 1
  simp [FreeOrthogonal.scalar, hFm, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, -Complex.coe_smul] at h00 h01
  have hw : w = SUq.twoByTwo q (w 0 0) (w 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · change w 0 1 = -((q : ℂ) • star (w 1 0))
      rw [← h00, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hq', one_smul]
    · rfl
    · change w 1 1 = star (w 0 0)
      rw [h01, star_star]
  have hs : ∀ r ∈ SUq.relations q, FreeStarAlgebra.eval ![w 0 0, w 1 0] r = 0 :=
    (SUq.eval_relations_iff q ![w 0 0, w 1 0]).2 (hw ▸ hu)
  let φ := UniversalCStarAlgebra.lift (SUq.isBoundedRelations q) ![w 0 0, w 1 0] hs
  have hφ : ∀ i j, φ ((SUq q hq).fund i j) = (freeOrthogonal F).fund i j := fun i j => by
    have h := congrFun (congrFun (SUq.map_twoByTwo q φ
      (UniversalCStarAlgebra.gen (SUq.isBoundedRelations q) 0)
      (UniversalCStarAlgebra.gen (SUq.isBoundedRelations q) 1)) i) j
    have h0 : φ (UniversalCStarAlgebra.gen (SUq.isBoundedRelations q) 0) = w 0 0 :=
      UniversalCStarAlgebra.lift_gen _ _ hs 0
    have h1 : φ (UniversalCStarAlgebra.gen (SUq.isBoundedRelations q) 1) = w 1 0 :=
      UniversalCStarAlgebra.lift_gen _ _ hs 1
    rw [h0, h1, ← hw] at h
    exact h
  refine isIrreducible_fundamental_of_hom (G := SUq q hq) (H := freeOrthogonal F) φ hφ ?_
  have hc := FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit) hF
  obtain ⟨z, hz, hD⟩ := FreeOrth.CupData.exists_ofAdmissible_mat
    (F : Matrix (Fin 2) (Fin 2) ℂ) (-q⁻¹) hc hF
  obtain ⟨u, hirr, -, -, -, hone, -⟩ :=
    FreeOrth.exists_fusion_rules le_rfl (FreeOrth.isTLModel_freeOrthogonal hc hz hF hD)
      fun v => FreeOrth.isGenerated_wordPow_freeOrthogonal hc hz hF hD v.mat_mem_unitary v.comul_mat
  exact hone ▸ hirr 1

end UnitaryCorep
