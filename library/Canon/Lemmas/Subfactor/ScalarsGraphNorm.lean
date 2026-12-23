import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.PrincipalGraph.Norm

/-!
# The scalars in the `2 × 2` matrices: index and norm of the principal graph

The scalars have index `4` in the algebra of the `2 × 2` matrices, and every principal graph of
this inclusion, two vertices joined by two edges, has norm `2`.
-/

namespace Subfactor

open scoped ENNReal
open VonNeumannAlgebra

/-- The matrix units of an orthonormal basis, with the matrix coefficients as coordinate maps,
form a dual basis of the algebra of all operators over the scalars. -/
theorem isDualBasis_rankOne_allOperators {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ H) :
    IsDualBasis (scalarOperators H) (allOperators H)
      (fun k : Fin (d * d) => InnerProductSpace.rankOne ℂ (e (finProdFinEquiv.symm k).1)
        (e (finProdFinEquiv.symm k).2))
      (fun k x => inner ℂ (e (finProdFinEquiv.symm k).1) (x (e (finProdFinEquiv.symm k).2)) •
        (1 : H →L[ℂ] H)) := by
  refine ⟨fun k => mem_allOperators _, fun k x _ => mem_scalarOperators.2 ⟨_, rfl⟩,
    fun k x _ y _ => ?_, fun k a ha x _ => ?_, fun x _ => ?_⟩
  · simp only [add_apply, inner_add_right, add_smul]
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.1 ha
    simp only [smul_mul_assoc, one_mul, smul_apply, inner_smul_right, mul_smul]
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    ext v
    simp only [sum_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply]
    have h1 : ∀ i : Fin d, ∑ j : Fin d, inner ℂ (e i) (x (e j)) • inner ℂ (e j) v • e i =
        inner ℂ (e i) (x v) • e i := by
      intro i
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      have h2 : x v = ∑ j, inner ℂ (e j) v • x (e j) := by
        conv_lhs => rw [← e.sum_repr' v]
        rw [map_sum]
        simp_rw [map_smul]
      rw [h2, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    simp_rw [h1]
    exact e.sum_repr' (x v)

/-- The index of the scalars in the algebra of the `2 × 2` matrices is `4`. -/
theorem jonesIndex_scalarOperators_allOperators_fin_two :
    jonesIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) = 4 := by
  have hτ : (scalarOperators (EuclideanSpace ℂ (Fin 2))).IsTrace
      (normalizedTrace (EuclideanSpace ℂ (Fin 2))) :=
    isTrace_allOperators_normalizedTrace.of_le (le_allOperators _)
  have h := jonesIndex_eq_of_isDualBasis
    (le_allOperators (scalarOperators (EuclideanSpace ℂ (Fin 2)))) ⟨_, hτ⟩
    (isDualBasis_rankOne_allOperators (EuclideanSpace.basisFun (Fin 2) ℂ)) 4 fun τ hτ' => by
      have h1 : ∀ k : Fin (2 * 2), τ (inner ℂ
          (EuclideanSpace.basisFun (Fin 2) ℂ (finProdFinEquiv.symm k).1)
          (InnerProductSpace.rankOne ℂ
            (EuclideanSpace.basisFun (Fin 2) ℂ (finProdFinEquiv.symm k).1)
            (EuclideanSpace.basisFun (Fin 2) ℂ (finProdFinEquiv.symm k).2)
            (EuclideanSpace.basisFun (Fin 2) ℂ (finProdFinEquiv.symm k).2)) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = 1 := by
        intro k
        rw [hτ'.map_smul _ (one_mem _), hτ'.map_one, mul_one, InnerProductSpace.rankOne_apply,
          inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        simp
      simp_rw [h1]
      simp
  rw [h]
  norm_num

/-- Every principal graph of the scalars in the algebra of the `2 × 2` matrices has norm `2`:
it is isomorphic to two vertices joined by two edges. -/
theorem graphNorm_eq_two_of_isPrincipalGraph_scalarOperators {V : Type*} {Γ : PointedGraph V}
    (hΓ : IsPrincipalGraph (Subalgebra.comap
      (allOperators (EuclideanSpace ℂ (Fin 2))).toSubalgebra.val
      (scalarOperators (EuclideanSpace ℂ (Fin 2))).toSubalgebra) Γ) :
    Γ.graphNorm = 2 := by
  obtain ⟨-, X, hX, -⟩ := hΓ
  obtain ⟨-, X', hX', -⟩ :=
    isPrincipalGraph_scalarOperators_allOperators (EuclideanSpace.basisFun (Fin 2) ℂ)
  obtain ⟨e, -, he⟩ := hX'.exists_equiv hX
  set Γ' : PointedGraph (Fin 2) :=
    ⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card (Fin 2),
      fun v w => by simp only [eq_comm], 0⟩ with hΓ'
  have h2 : Γ'.graphNorm = 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v => (Γ'.adj w v : ℝ)) Γ'.graphNorm
      rfl (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [Γ'.adj_comm]) (fun _ => 1)
      (fun _ => one_pos) fun v => ?_
    fin_cases v <;> simp [hΓ', Fin.sum_univ_two]
  have hnorm : Γ.graphNorm = Γ'.graphNorm := by
    refine le_antisymm
      (FinsuppOpNorm.le_of_embedding (fun w v => (Γ.adj w v : ℝ)) Γ.graphNorm rfl
        (fun w v => (Γ'.adj w v : ℝ)) Γ'.graphNorm rfl e.symm.toEmbedding
        (fun _ _ => Nat.cast_nonneg _) fun v w => ?_)
      (FinsuppOpNorm.le_of_embedding (fun w v => (Γ'.adj w v : ℝ)) Γ'.graphNorm rfl
        (fun w v => (Γ.adj w v : ℝ)) Γ.graphNorm rfl e.toEmbedding
        (fun _ _ => Nat.cast_nonneg _) fun v w => ?_)
    · have := he (e.symm v) (e.symm w)
      simp only [Equiv.apply_symm_apply] at this
      exact Nat.cast_le.mpr this.le
    · exact Nat.cast_le.mpr (he v w).ge
  rw [hnorm, h2]

/-- For the scalars in the algebra of the `2 × 2` matrices there is a principal graph on a type
of the lowest universe, and the square of its norm is the index `4`. -/
theorem exists_isPrincipalGraph_scalarOperators_graphNorm_sq :
    ∃ (V : Type) (Γ : PointedGraph V),
      IsPrincipalGraph (Subalgebra.comap
        (allOperators (EuclideanSpace ℂ (Fin 2))).toSubalgebra.val
        (scalarOperators (EuclideanSpace ℂ (Fin 2))).toSubalgebra) Γ ∧
        Γ.graphNorm ^ 2 = jonesIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
          (allOperators (EuclideanSpace ℂ (Fin 2))) := by
  have h := isPrincipalGraph_scalarOperators_allOperators (EuclideanSpace.basisFun (Fin 2) ℂ)
  refine ⟨_, _, h, ?_⟩
  rw [graphNorm_eq_two_of_isPrincipalGraph_scalarOperators h,
    jonesIndex_scalarOperators_allOperators_fin_two]
  norm_num

end Subfactor
